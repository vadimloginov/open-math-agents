import OMAStatements.S_mo_65719
import Mathlib

-- Problem: mo-65719
-- Upstream: https://mathoverflow.net/questions/65719
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_65719

theorem OMA.solution : type_of% @OMA.S_mo_65719.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V _ _ H _ _ i c v laws R _ s starLaw f g h
    obtain ⟨L, D, B, I, J⟩ := laws
    dsimp only at L D B I J
    have cancel : ∀ {x y z} (a : H x y) (b : H y z), c (v a) (c a b) = b := by
      intro x y z a b
      rw [← B, I, L]
    have undo : ∀ {x y z} (a : H x y) (b : H x z), c a (c (v a) b) = b := by
      intro x y z a b
      rw [← B, J, L]
    have invEq : ∀ {x y} (a : H x y) (b : H y x), c a b = i x → v a = b := by
      intro x y a b hab
      rw [← cancel a b, hab, D]
    have vv : ∀ {x y} (a : H x y), v (v a) = a := fun a => invEq _ _ (I a)
    have vc : ∀ {x y z} (a : H x y) (b : H y z), v (c a b) = c (v b) (v a) := by
      intro x y z a b
      apply invEq
      rw [B, undo, J]
    let shift {x y z} (a : H x y) : H y z ≃ H x z :=
      ⟨fun b => c a b, fun b => c (v a) b, cancel a, undo a⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · funext x t a
      simp only [gconvMul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      conv_lhs =>
        arg 2
        ext z
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      apply Fintype.sum_equiv (shift (z := z) b).symm
      intro d
      change _ = f x y b * (g y z (c (v b) d) * h z t (c (v (c (v b) d)) (c (v b) a)))
      rw [vc, vv, B, undo]
    · funext x z a
      unfold gconvMul
      rw [Finset.sum_eq_single x]
      · have vi := invEq (i x) (i x) (L _)
        simp [gconvOne, ite_mul, vi, L]
      · intro y _ hy
        simp [gconvOne, Ne.symm hy]
      · simp
    · funext x z a
      unfold gconvMul
      rw [Finset.sum_eq_single z]
      · have eq : ∀ b : H x z, c (v b) a = i z ↔ b = a := by
          intro b
          constructor
          · intro hb
            simpa only [vv] using invEq (v b) a hb
          · rintro rfl
            exact I _
        simp [gconvOne, eq, mul_ite]
      · intro y _ hy
        simp [gconvOne, hy]
      · simp
    · funext x y a
      simp only [gconvStar, vv, starLaw.1]
    · funext x z a
      let S : R →+ R := AddMonoidHom.mk' s starLaw.2.1
      unfold gconvStar gconvMul
      change S _ = _
      simp only [map_sum]
      apply Finset.sum_congr rfl
      intro y _
      apply Fintype.sum_equiv (shift (z := y) a)
      intro b
      simp only [S, AddMonoidHom.mk'_apply, starLaw.2.2, shift, Equiv.coe_fn_mk, vc, B, vv, cancel]
  · intro n R _ st
    let e : (∀ _ _ : Fin n, Unit → R) ≃ Matrix (Fin n) (Fin n) R :=
      ⟨fun f => Matrix.of fun i j => f i j (), fun M i j _ => M i j,
       fun _ => rfl, fun _ => rfl⟩
    have ev (f : ∀ _ _ : Fin n, Unit → R) (i j : Fin n) : e f i j = f i j () := rfl
    refine ⟨e, ?_, ?_, fun _ _ _ => rfl⟩
    · intro f g
      ext i j
      simp [ev, Matrix.mul_apply, gconvMul]
    · ext i j
      by_cases hij : i = j <;> simp [ev, Matrix.one_apply, gconvOne, hij]
  · intro G _ _ _ R _ f g x
    simp [gconvMul, groupConvMul, gconvOne, groupConvOne]
  · intro R _ _
    constructor
    intro p
    let u : Matrix (Fin 2) (Fin 2) R := !![0, 1; 0, 0]
    let w : Matrix (Fin 2) (Fin 2) R := !![0, 0; 1, 0]
    have he : (u*w-w*u)*(u*w-w*u) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [u, w, Matrix.mul_apply, Fin.sum_univ_two]
    have hp := congrArg p he
    simp [mul_comm (p u) (p w)] at hp
  · intro R A X _ _ _
    exact ⟨⟨fun f x => (Pi.evalAlgHom R (fun _ : X => R) x).comp f,
      fun g => AlgHom.pi g, fun _ => rfl, fun _ => rfl⟩⟩
  · intro R G A _ _ _ _ _ _
    let d (x y : G) : R := if y = x then 1 else 0
    have dm (x y : G) : groupConvMul (d x) (d y) = d (x*y) := by
      funext z
      unfold groupConvMul
      rw [Finset.sum_eq_single x]
      · simp [d, inv_mul_eq_iff_eq_mul]
      · intro w _ hw
        simp [d, hw]
      · simp
    let F (p : {Φ // IsGroupConvAlgHom R G A Φ}) : G →* A :=
      { toFun := fun x => p.val (d x)
        map_one' := p.property.2.2.2
        map_mul' := fun x y => by
          rw [← dm, p.property.2.2.1]
          }
    let T (q : G →* Aˣ) (f : G → R) : A := ∑ x, f x • (q x : A)
    have ht (q : G →* Aˣ) : IsGroupConvAlgHom R G A (T q) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro f g
        simp [T, add_smul, Finset.sum_add_distrib]
      · intro r f
        simp [T, mul_smul, Finset.smul_sum]
      · intro f g
        simp only [T, groupConvMul, Finset.sum_smul, Finset.sum_mul, Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y _
        symm
        apply Fintype.sum_equiv (Equiv.mulLeft y)
        intro z
        rw [smul_mul_assoc, mul_smul_comm]
        simp [mul_smul]
      · simp [T, groupConvOne, ite_smul]
    refine ⟨⟨fun p => (F p).toHomUnits, fun q => ⟨T q, ht q⟩, ?_, ?_⟩⟩
    · intro p
      apply Subtype.ext
      funext f
      let P : (G → R) →+ A := AddMonoidHom.mk' p.val p.property.1
      have expand : (∑ x, fun y => f x * d x y) = f := by
        funext y
        simp [Finset.sum_apply, d, mul_ite]
      change (∑ x, f x • p.val (d x)) = P f
      conv_rhs => rw [← expand, map_sum]
      apply Finset.sum_congr rfl
      intro x _
      exact (p.property.2.1 (f x) (d x)).symm
    · intro q
      apply MonoidHom.ext
      intro x
      apply Units.ext
      change T q (d x) = (q x : A)
      simp [T, d, ite_smul]
