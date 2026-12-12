import OMAStatements.S_mo_269826
import Mathlib

-- Problem: mo-269826
-- Upstream: https://mathoverflow.net/questions/269826
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_269826

namespace OMA.Aux_mo_269826

universe u
variable {k G G' : Type u} [Field k] [Group G] [Group G'] {r r' l : ℕ}

lemma root (hk : OMA.S_mo_269826.IsAlgClosed k) (n : ℕ) (hn : 0 < n)
    (a : k) : ∃ x : k, x ^ n = a := by
  let j := Fin.last n
  have hj : j ≠ 0 := by simp [j, Fin.ext_iff, hn.ne']
  obtain ⟨x,h⟩ := hk n hn (fun i => (if i = j then 1 else 0) - (if i = 0 then a else 0))
    (by change (if j = j then (1 : k) else 0) - (if j = 0 then a else 0) ≠ 0
        simp [hj])
  simp [sub_mul, Finset.sum_sub_distrib, ite_mul, j] at h
  exact ⟨x, sub_eq_zero.mp h⟩

lemma inf (hk : OMA.S_mo_269826.IsAlgClosed k) : Infinite k := by
  classical
  by_contra! h
  let := Fintype.ofFinite k
  let n := Fintype.card k
  have hn : 1 < n := Fintype.one_lt_card
  let j := Fin.last n
  let b : Fin (n+1) := ⟨1, by omega⟩
  have hj : j ≠ 0 := by simp [j, Fin.ext_iff]; omega
  have hb : j ≠ b := by simp [j, b, Fin.ext_iff]; omega
  obtain ⟨x,hx⟩ := hk n (by omega) (fun i =>
    (if i = j then 1 else 0) - (if i = b then 1 else 0) - (if i = 0 then 1 else 0))
    (by change (if j = j then (1 : k) else 0) - (if j = b then 1 else 0) -
          (if j = 0 then 1 else 0) ≠ 0
        simp [hj,hb])
  simp [sub_mul, Finset.sum_sub_distrib, ite_mul, j, b, n, FiniteField.pow_card] at hx

lemma tor (hk : OMA.S_mo_269826.IsAlgClosed k) (D : ReductiveGroupData k G r l)
    (a : Fin l → kˣ) : ∃ t, ∀ i, evalChar (D.alpha i) t = a i := by
  let : DivisibleBy (Additive kˣ) ℕ := divisibleByOfSMulRightSurj _ _ (by
    intro n hn y
    obtain ⟨x,hx⟩ := root hk n (Nat.pos_of_ne_zero hn) y.toMul.val
    have h : x ≠ 0 := by
      intro e
      rw [e, zero_pow hn] at hx
      exact y.toMul.ne_zero hx.symm
    refine ⟨Additive.ofMul (Units.mk0 x h), Additive.toMul.injective ?_⟩
    apply Units.ext
    rw [toMul_nsmul, Units.val_pow_eq_pow_val]
    exact hx)
  let := AddGroup.divisibleByIntOfDivisibleByNat (Additive kˣ)
  let := (Module.Baer.of_divisible (Additive kˣ)).injective
  let B := Pi.basisFun ℤ (Fin l)
  let F := B.constr ℤ D.alpha
  have hi : Function.Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro c hc
    funext i
    apply D.alpha_linIndep c _ i
    intro s
    simpa [F, B, Module.Basis.constr_apply_fintype, Finset.sum_apply] using congrFun hc s
  let E (m : ℕ) : ULift.{u} (Fin m → ℤ) ≃ₗ[ℤ] (Fin m → ℤ) := ULift.moduleEquiv
  let P := B.constr ℤ (fun i => Additive.ofMul (a i))
  obtain ⟨H,hH⟩ := Module.Injective.out
    ((E r).symm.toLinearMap.comp (F.comp (E l).toLinearMap))
    ((E r).symm.injective.comp (hi.comp (E l).injective)) (P.comp (E l).toLinearMap)
  let L := H.comp (E r).symm.toLinearMap
  have hL (i) : L (D.alpha i) = Additive.ofMul (a i) := by
    simpa [L, F, P] using hH ((E l).symm (B i))
  let C := Pi.basisFun ℤ (Fin r)
  refine ⟨fun s => (L (C s)).toMul, fun i => ?_⟩
  have h := congrArg Additive.toMul ((congrArg L (C.sum_repr (D.alpha i))).trans (hL i))
  simp only [map_sum, map_smul, toMul_sum, toMul_zsmul] at h
  simpa [C, evalChar] using h

variable {D : ReductiveGroupData k G r l} {D' : ReductiveGroupData k G' r' l}
  {f g : G →* G'}

lemma scale (hk : OMA.S_mo_269826.IsAlgClosed k) (p : CentralIsogeny D D' f) :
    ∃ a : Fin l → kˣ, ∀ i (x : k), f (D.xPos i x) = D'.xPos i ((a i).val * x) := by
  choose b hb using fun i => p.maps_xPos i 1
  have hz (i) : f (D.xPos i 0) = D'.xPos i 0 := by
    have z {H : Type u} [Group H] {m : ℕ} (A : ReductiveGroupData k H m l) :
        A.xPos i 0 = 1 := by
      exact mul_left_cancel (a := A.xPos i 0) (by rw [← A.xPos_add, add_zero, mul_one])
    rw [z D, z D', map_one]
  have hn (i) : b i ≠ 0 := by
    intro e
    exact one_ne_zero (p.inj_xPos i 1 0 (by rw [hb, e, hz]))
  refine ⟨fun i => Units.mk0 (b i) (hn i), fun i x => ?_⟩
  change f _ = D'.xPos i (b i * x)
  by_cases h : x = 0
  · rw [h, mul_zero, hz]
  obtain ⟨t,ht⟩ := tor hk D (fun _ => Units.mk0 x h)
  have e := congrArg f (D.torus_conj_xPos i t 1)
  rw [map_mul, map_mul, map_inv, p.map_torus, hb, D'.torus_conj_xPos, p.root_compat,
    ht, Units.val_mk0, mul_one, mul_comm x] at e
  exact e.symm

lemma good {x y : k} (h : x ≠ -1 / y) : 1 + x * y ≠ 0 := by
  by_cases hy : y = 0
  · simp [hy]
  intro e
  apply h
  apply (eq_div_iff hy).mpr
  linear_combination e

lemma agree (hk : OMA.S_mo_269826.IsAlgClosed k)
    (ht : ∀ t, f (D.torus t) = g (D.torus t))
    (mt : ∀ t, ∃ s, f (D.torus t) = D'.torus s)
    (a : Fin l → kˣ)
    (pf : ∀ i x, f (D.xPos i x) = D'.xPos i ((a i).val * x))
    (pg : ∀ i x, g (D.xPos i x) = D'.xPos i ((a i).val * x))
    (nf : ∀ i x, ∃ y, f (D.xNeg i x) = D'.xNeg i y)
    (ng : ∀ i x, ∃ y, g (D.xNeg i x) = D'.xNeg i y) :
    (∀ i v, f (D.xNeg i v) = g (D.xNeg i v)) ∧ ∀ x, g x = f x := by
  classical
  have neg (i) (v : k) : f (D.xNeg i v) = g (D.xNeg i v) := by
    let := inf hk
    obtain ⟨b,hb⟩ := nf i v
    obtain ⟨c,hc⟩ := ng i v
    let d := (a i).val
    obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset ({0,-1/v,-1/(d*b),-1/(d*c)} : Finset k)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have h := good hx.2.1
    have h₁ : 1 + d*x*b ≠ 0 := by rw [mul_comm d, mul_assoc]; exact good hx.2.2.1
    have h₂ : 1 + d*x*c ≠ 0 := by rw [mul_comm d, mul_assoc]; exact good hx.2.2.2
    have comp (q : G →* G') (y : k) (hy : q (D.xNeg i v) = D'.xNeg i y)
        (hp : ∀ z, q (D.xPos i z) = D'.xPos i (d*z))
        (hm : ∀ t, ∃ s, q (D.torus t) = D'.torus s)
        (hn : ∀ z, ∃ w, q (D.xNeg i z) = D'.xNeg i w)
        (he : 1 + d*x*y ≠ 0) :
        d*x*(1+d*x*y)⁻¹ = d*(x*(1+x*v)⁻¹) := by
      have e := congrArg q (D.sl2_gauss i x v h)
      simp only [map_mul, hy, hp, D'.sl2_gauss i (d*x) y he] at e
      choose s hs using hm
      choose w hw using hn
      rw [hs, hw] at e
      exact D'.bigCell_pos_inj i _ _ _ _ _ _ e
    have e := (comp f b hb (pf i) mt (nf i) h₁).trans
      (comp g c hc (pg i) (fun t => ht t ▸ mt t) (ng i) h₂).symm
    have hdx : d*x ≠ 0 := mul_ne_zero (a i).ne_zero hx.1
    have eq := mul_left_cancel₀ hdx (add_left_cancel (inv_injective (mul_left_cancel₀ hdx e)))
    rw [hb, hc, eq]
  refine ⟨neg, fun x => ?_⟩
  induction D.generated x with
  | of h =>
    rcases h with ⟨t,rfl⟩ | ⟨i,u,rfl⟩ | ⟨i,v,rfl⟩
    · exact (ht t).symm
    · rw [pf,pg]
    · exact (neg i v).symm
  | one => simp
  | mul _ _ ih ik => rw [map_mul, map_mul, ih, ik]
  | inv _ ih => rw [map_inv, map_inv, ih]

end OMA.Aux_mo_269826

open OMA.Aux_mo_269826

theorem OMA.solution : type_of% @OMA.S_mo_269826.main := by
  intro k _ hk G G' _ _ r r' l D D' f g p q ht
  obtain ⟨a,pa⟩ := scale hk p
  obtain ⟨b,pb⟩ := scale hk q
  have mt (s) : ∃ w, f (D.torus s) = D'.torus w := ⟨_, p.map_torus s⟩
  constructor
  · obtain ⟨t,h⟩ := tor hk D (fun i => b i / a i)
    let F := f.comp (MulAut.conj (D.torus t)).toMonoidHom
    have ft (s) : F (D.torus s) = f (D.torus s) := by
      change f (D.torus t * D.torus s * (D.torus t)⁻¹) = _
      rw [← D.torus_mul, show (fun j => t j * s j) = (fun j => s j * t j) from
        funext fun j => mul_comm _ _, D.torus_mul, mul_inv_cancel_right]
    have fp (i) (x : k) : F (D.xPos i x) = D'.xPos i ((b i).val * x) := by
      change f (D.torus t * D.xPos i x * (D.torus t)⁻¹) = _
      rw [D.torus_conj_xPos, pa, h, ← mul_assoc, ← Units.val_mul, mul_div_cancel]
    have fn' (i) (x : k) : ∃ y, F (D.xNeg i x) = D'.xNeg i y := by
      change ∃ y, f (D.torus t * D.xNeg i x * (D.torus t)⁻¹) = _
      rw [D.torus_conj_xNeg]
      exact p.maps_xNeg i _
    exact ⟨t, (agree hk (fun s => (ft s).trans (ht s))
      (fun s => ⟨_, (ft s).trans (p.map_torus s)⟩) b fp pb fn' q.maps_xNeg).2⟩
  · intro hp
    exact agree hk ht mt a pa (fun i x => (hp i x).symm.trans (pa i x))
      p.maps_xNeg q.maps_xNeg
