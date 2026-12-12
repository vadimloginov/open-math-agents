import OMAStatements.S_mo_311262
import Mathlib

-- Problem: mo-311262
-- Upstream: https://mathoverflow.net/questions/311262
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_311262
open OMA.S_mo_311262
open scoped TensorProduct
variable {k V R : Type} [Field k] [AddCommGroup V] [Module k V]
  [CommRing R] [Algebra k R]

lemma recover {σ τ : k →+* k} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    [RingHomSurjective σ] (F : V →ₛₗ[σ] V) (W : Submodule k V)
    (h : IsCompl (LinearMap.ker F) W) :
    ∃ G : V →ₛₗ[τ] W, ∀ v, G (F v) = W.projectionOnto _ h.symm v := by
  let f := F.domRestrict W
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    exact Subtype.ext (Submodule.disjoint_def.mp h.disjoint w.val
      (LinearMap.mem_ker.mpr hw : w.val ∈ LinearMap.ker F) w.property)
  let e := LinearEquiv.ofInjective f hi
  obtain ⟨U, hu⟩ := (LinearMap.range f).exists_isCompl
  refine ⟨e.symm.toLinearMap.comp ((LinearMap.range f).projectionOnto U hu), fun v => ?_⟩
  let w := W.projectionOnto _ h.symm v
  have he : F v = (e w).val := by
    have d : ((LinearMap.ker F).projectionOnto W h v).val + w.val = v :=
      Submodule.projection_add_projection_eq_self h v
    exact (congrArg F d).symm.trans (by
      rw [map_add, LinearMap.mem_ker.mp ((LinearMap.ker F).projectionOnto W h v).property,
        zero_add]
      rfl)
  rw [he, LinearMap.comp_apply, Submodule.projectionOnto_apply_left]
  exact e.symm_apply_apply w

variable (p : ℕ) [Fact p.Prime] [CharP k p] [CharP R p]
  (F : V →ₛₗ[frobenius k p] V)

def fr : R →ₛₗ[frobenius k p] R where
  toFun r := r ^ p
  map_add' _ _ := add_pow_char _ _ _
  map_smul' c r := by
    rw [Algebra.smul_def, mul_pow, ← map_pow, Algebra.smul_def, frobenius_def]

lemma alpha_bot : alphaP k R p = ⊥ ↔ Function.Injective (frobenius R p) :=
  LinearMap.ker_eq_bot (f := fr (k := k) (R := R) p)

lemma necessary (hb : Function.Bijective (baseChangeMap (R := R) p F)) :
    F = 0 ∨ alphaP k R p = ⊥ := by
  by_cases h : ∀ v, v ∈ LinearMap.ker F
  · exact Or.inl (LinearMap.ext fun v => LinearMap.mem_ker.mp (h v))
  push Not at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨g, hg, gv⟩ := LinearMap.exists_extend_of_notMem
    (0 : LinearMap.ker F →ₗ[k] k) hv 1
  right
  apply eq_bot_iff.mpr
  intro r hr
  change r ^ p = 0 at hr
  let L := (TensorProduct.lid k R).toLinearMap.comp
    (TensorProduct.map g (LinearMap.id : R →ₗ[k] R))
  let B := baseChangeMap (R := R) p F
  have hz (x : LinearMap.ker F ⊗[k] R) : L (B x).val = 0 := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul w s =>
      have hw : g w.val = 0 := LinearMap.congr_fun hg w
      change L (w.val ⊗ₜ[k] s) = 0
      simp [L, hw]
  obtain ⟨x, hx⟩ := hb.2 ⟨v ⊗ₜ[k] r, by
    apply LinearMap.mem_ker.mpr
    simp [frobTensor, hr]⟩
  change B x = _ at hx
  have he := hz x
  rw [hx] at he
  simpa [L, gv] using he

lemma split (hs : Function.Surjective (frobenius k p))
    (W : Submodule k V) (h : IsCompl (LinearMap.ker F) W) :
    ∃ e : ((LinearMap.ker F ⊗[k] R) × (W ⊗[k] alphaP k R p)) ≃ₗ[k]
        LinearMap.ker (frobTensor (R := R) p F),
      ∀ x, e (x, 0) = baseChangeMap (R := R) p F x := by
  let σ := frobenius k p
  let a := RingEquiv.ofBijective σ ⟨frobenius_inj k p, hs⟩
  let τ := a.symm.toRingHom
  let : RingHomInvPair (frobenius k p) τ :=
    ⟨RingHom.ext fun x => a.symm_apply_apply x, RingHom.ext fun x => a.apply_symm_apply x⟩
  let : RingHomInvPair τ (frobenius k p) :=
    ⟨RingHom.ext fun x => a.apply_symm_apply x, RingHom.ext fun x => a.symm_apply_apply x⟩
  let : RingHomSurjective (frobenius k p) := ⟨hs⟩
  let K := LinearMap.ker F
  let A := alphaP k R p
  let T := frobTensor (R := R) p F
  obtain ⟨D, hd⟩ := A.exists_isCompl
  obtain ⟨G, hg⟩ := recover (τ := τ) F W h
  obtain ⟨H, hh⟩ := recover (τ := τ) (fr (k := k) (R := R) p) D hd
  let P := TensorProduct.map (K.projectionOnto W h) (LinearMap.id : R →ₗ[k] R)
  let Q := TensorProduct.map (W.projectionOnto K h.symm) (A.projectionOnto D hd)
  let I := TensorProduct.map K.subtype (LinearMap.id : R →ₗ[k] R)
  let J := TensorProduct.map W.subtype A.subtype
  let B := baseChangeMap (R := R) p F
  have bi (x : K ⊗[k] R) : (B x).val = I x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul v r => rfl
  have hj (y : W ⊗[k] A) : J y ∈ LinearMap.ker T := by
    apply LinearMap.mem_ker.mpr
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul w r =>
      have hr : r.val ^ p = 0 := r.property
      change T (w.val ⊗ₜ[k] r.val) = 0
      simp [T, frobTensor, hr]
  let L := B.coprod (J.codRestrict (LinearMap.ker T) hj)
  have hl (x : K ⊗[k] R) (y : W ⊗[k] A) : (L (x,y)).val = I x + J y :=
    congrArg (· + J y) (bi x)
  have left : Function.LeftInverse (fun z => (P z.val, Q z.val)) L := by
    rintro ⟨x,y⟩
    dsimp only
    rw [hl, map_add, map_add]
    have ix : P (I x) = x ∧ Q (I x) = 0 := by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [hx, hy]
      | tmul v r => simp [P, Q, I, K, Submodule.projectionOnto_apply_right]
    have jy : P (J y) = 0 ∧ Q (J y) = y := by
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [hx, hy]
      | tmul v r => simp [P, Q, J, K, Submodule.projectionOnto_apply_right]
    simp [ix, jy]
  let M := TensorProduct.map W.subtype D.subtype
  let N := TensorProduct.map G H
  have dec (z : V ⊗[k] R) : I (P z) + J (Q z) + M (N (T z)) = z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add]
      exact (by abel : _ = (I (P x) + J (Q x) + M (N (T x))) +
        (I (P y) + J (Q y) + M (N (T y)))).trans (by rw [hx, hy])
    | tmul v r =>
      have ht : T (v ⊗ₜ[k] r) = F v ⊗ₜ[k] (fr (k := k) (R := R) p r) := rfl
      rw [ht]
      simp only [I, J, M, N, P, Q, TensorProduct.map_tmul, hg, hh,
        LinearMap.id_apply, Submodule.subtype_apply]
      rw [add_assoc, ← TensorProduct.tmul_add]
      have dr : (A.projectionOnto D hd r).val + (D.projectionOnto A hd.symm r).val = r :=
        Submodule.projection_add_projection_eq_self hd r
      have dv : (K.projectionOnto W h v).val + (W.projectionOnto K h.symm v).val = v :=
        Submodule.projection_add_projection_eq_self h v
      erw [dr, ← TensorProduct.add_tmul, dv]
  have sur : Function.Surjective L := by
    intro z
    refine ⟨(P z.val, Q z.val), Subtype.ext ?_⟩
    rw [hl]
    have hz : T z.val = 0 := z.property
    simpa only [hz, map_zero, add_zero] using dec z.val
  refine ⟨LinearEquiv.ofBijective L ⟨left.injective, sur⟩, fun x => ?_⟩
  change B x + (J.codRestrict (LinearMap.ker T) hj) 0 = B x
  rw [map_zero, add_zero]

lemma criterion (hs : Function.Surjective (frobenius k p)) :
    Function.Bijective (baseChangeMap (R := R) p F) ↔
      F = 0 ∨ alphaP k R p = ⊥ := by
  obtain ⟨W, h⟩ := (LinearMap.ker F).exists_isCompl
  obtain ⟨e, he⟩ := split (R := R) p F hs W h
  refine ⟨necessary p F, fun ho => ⟨?_, ?_⟩⟩
  · intro x y heq
    rw [← he, ← he] at heq
    exact congrArg Prod.fst (e.injective heq)
  · intro z
    obtain ⟨⟨x,y⟩, rfl⟩ := e.surjective z
    refine ⟨x, ?_⟩
    have hy : y = 0 := by
      induction y using TensorProduct.induction_on with
      | zero => rfl
      | add a b ha hb => rw [ha, hb, add_zero]
      | tmul w r =>
        rcases ho with hf | ha
        · have hw : w = 0 := Subtype.ext (Submodule.disjoint_def.mp h.disjoint w.val
            (by simp [hf]) w.property)
          rw [hw, TensorProduct.zero_tmul]
        · have hr : r = 0 := Subtype.ext (show r.val ∈ (⊥ : Submodule k R) from
            ha ▸ r.property)
          rw [hr, TensorProduct.tmul_zero]
    rw [hy, he]

end OMA.Aux_mo_311262

open OMA.Aux_mo_311262 OMA.S_mo_311262

theorem OMA.solution : type_of% @OMA.S_mo_311262.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k R V _ _ _ _ _ p _ _ _ F hs
    constructor
    · obtain ⟨W, hw⟩ := (LinearMap.ker F).exists_isCompl
      obtain ⟨e, he⟩ := split (R := R) p F hs W hw
      intro x y h
      rw [← he, ← he] at h
      exact congrArg Prod.fst (e.injective h)
    · intro W hw
      obtain ⟨e, _⟩ := split (R := R) p F hs W hw
      exact ⟨e.symm⟩
  · intro k R V _ _ _ _ _ p _ _ _ F hs
    exact criterion p F hs
  · intro k R V _ _ _ _ _ p _ _ _ F hs
    rw [criterion p F hs, alpha_bot]
    unfold Function.Bijective
    tauto
  · intro k _ p hp _
    constructor
    · refine ⟨Polynomial k, inferInstance, inferInstance, inferInstance,
        (alpha_bot p).mpr (frobenius_inj _ p), ?_⟩
      intro hs
      obtain ⟨f, hf⟩ := hs Polynomial.X
      change f ^ p = Polynomial.X at hf
      have hd := congrArg Polynomial.natDegree hf
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X] at hd
      exact hp.out.ne_one (Nat.eq_one_of_mul_eq_one_right hd)
    · have : CharP (DualNumber k) p := charP_of_injective_algebraMap (algebraMap k _).injective p
      have ha : alphaP k (DualNumber k) p ≠ ⊥ := by
        intro h
        have hm : (DualNumber.eps : DualNumber k) ∈ alphaP k (DualNumber k) p :=
          pow_eq_zero_of_le hp.out.two_le DualNumber.eps_pow_two
        rw [h, Submodule.mem_bot] at hm
        have he := congrArg TrivSqZeroExt.snd hm
        exact one_ne_zero (show (1 : k) = 0 from he)
      refine ⟨DualNumber k, inferInstance, inferInstance, inferInstance, ha, ?_⟩
      intro hb
      have hf := (necessary p _ hb).resolve_right ha
      have he := LinearMap.congr_fun hf 1
      change frobenius k p 1 = 0 at he
      exact one_ne_zero ((map_one (frobenius k p)).symm.trans he)
