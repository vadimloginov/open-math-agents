import OMAStatements.S_mo_207744
import Mathlib

-- Problem: mo-207744
-- Upstream: https://mathoverflow.net/questions/207744
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_207744
open OMA.S_mo_207744 Polynomial
noncomputable section
variable {k A : Type} [Field k] [CommRing A]

def F (_f : k →+* A) (a : A) : Submodule A (A[X] × A[X]) where
  carrier := {p | p.2.eval 0 = a * p.1.eval 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change x.2.eval 0 = _ at hx
    change y.2.eval 0 = _ at hy
    simp [hx, hy, mul_add]
  smul_mem' := by
    intro b x hx
    change x.2.eval 0 = _ at hx
    simp [smul_eq_C_mul, hx, mul_left_comm]

variable {f : k →+* A} {a : A}
lemma cond (x : F f a) : x.val.2.eval 0 = a * x.val.1.eval 0 := x.property
lemma node (r : nodalSubring k) : r.val.1.eval 0 = r.val.2.eval 0 := r.property

instance act : SMul (nodalSubring k) (F f a) where
  smul r x := ⟨(r.val.1.map f * x.val.1, r.val.2.map f * x.val.2), by
    change eval 0 (_ * _) = a * eval 0 (_ * _)
    rw [eval_mul, eval_mul, eval_zero_map, eval_zero_map, node, cond, mul_left_comm]⟩

lemma pair_ext {x y : F f a} (h : x.val.1 = y.val.1) (g : x.val.2 = y.val.2) : x = y :=
  Subtype.ext (Prod.ext h g)

instance modR : Module (nodalSubring k) (F f a) where
  one_smul x := by
    apply pair_ext <;> change Polynomial.map f 1 * _ = _ <;> simp
  mul_smul r s x := by
    apply pair_ext <;> change Polynomial.map f (_ * _) * _ = Polynomial.map f _ * (Polynomial.map f _ * _) <;>
      rw [Polynomial.map_mul, mul_assoc]
  smul_zero r := by
    apply pair_ext <;> change _ * (0 : A[X]) = 0 <;> rw [mul_zero]
  smul_add r x y := by
    apply pair_ext <;> exact mul_add _ _ _
  add_smul r s x := by
    apply pair_ext <;> change Polynomial.map f (_ + _) * _ = Polynomial.map f _ * _ + Polynomial.map f _ * _ <;>
      rw [Polynomial.map_add, add_mul]
  zero_smul x := by
    apply pair_ext <;> change Polynomial.map f 0 * _ = 0 <;> simp

instance commAct : SMulCommClass A (nodalSubring k) (F f a) where
  smul_comm b r x := by
    apply pair_ext <;> change b • (_ * _) = _ * (b • _) <;> rw [smul_eq_C_mul, smul_eq_C_mul, mul_left_comm]

abbrev T (k : Type) [Field k] := F (C : k →+* k[X]) X
abbrev B (c : k) := F (RingHom.id k) c

def spec (c : k) : T k →ₗ[nodalSubring k] B c where
  toFun x := ⟨(x.val.1.map (evalRingHom c), x.val.2.map (evalRingHom c)), by
    change eval 0 (Polynomial.map _ _) = c * eval 0 (Polynomial.map _ _)
    rw [eval_zero_map, eval_zero_map, cond, map_mul]
    simp⟩
  map_add' x y := by apply pair_ext <;> exact Polynomial.map_add _
  map_smul' r x := by
    have e : (evalRingHom c).comp C = RingHom.id k := by ext; simp
    apply pair_ext <;>
      change Polynomial.map (evalRingHom c) (Polynomial.map C _ * _) =
        Polynomial.map (RingHom.id k) _ * Polynomial.map _ _ <;>
      rw [Polynomial.map_mul, Polynomial.map_map, e] <;> rfl

lemma onto (c : k) : Function.Surjective (spec c) := by
  intro x
  have e : (evalRingHom c).comp C = RingHom.id k := by ext; simp
  refine ⟨⟨(x.val.1.map C, x.val.2.map C + C ((X - C c) * C (x.val.1.eval 0))), ?_⟩, ?_⟩
  · change eval 0 (_ + _) = X * eval 0 (Polynomial.map _ _)
    rw [eval_add, eval_C, eval_zero_map, eval_zero_map, cond, map_mul]
    ring
  · apply pair_ext
    · change Polynomial.map (evalRingHom c) (Polynomial.map C _) = _
      rw [Polynomial.map_map, e, Polynomial.map_id]
    · change Polynomial.map (evalRingHom c) (Polynomial.map C _ + C _) = _
      rw [Polynomial.map_add, Polynomial.map_map, e, Polynomial.map_id, map_C]
      simp

lemma divide (c : k) (p : k[X][X]) (h : p.map (evalRingHom c) = 0) :
    C (X - C c) ∣ p := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [dvd_iff_isRoot]
  have hi := congrArg (fun q : k[X] => q.coeff i) h
  rw [coeff_map, coeff_zero] at hi
  exact hi

lemma kernel (c : k) (m : T k) :
    spec c m = 0 ↔ ∃ n : T k, (X - C c) • n = m := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := divide c m.val.1 (congrArg (fun x : B c => x.val.1) h)
    obtain ⟨q,hq⟩ := divide c m.val.2 (congrArg (fun x : B c => x.val.2) h)
    refine ⟨⟨(p,q), ?_⟩, ?_⟩
    · have hm := cond m
      rw [hp, hq, eval_mul, eval_mul, eval_C, mul_left_comm X] at hm
      exact mul_left_cancel₀ (X_sub_C_ne_zero c) hm
    · apply pair_ext
      · exact (smul_eq_C_mul _).trans hp.symm
      · exact (smul_eq_C_mul _).trans hq.symm
  · rintro ⟨n,rfl⟩
    apply pair_ext <;> change Polynomial.map (evalRingHom c) ((X - C c) • _) = 0 <;>
      rw [smul_eq_C_mul, Polynomial.map_mul, map_C] <;> simp

lemma ideal_ext {x y : nodeMaximalIdeal k} (h : x.val.val.1 = y.val.val.1)
    (g : x.val.val.2 = y.val.val.2) : x = y := Subtype.ext (Subtype.ext (Prod.ext h g))

def special : B (0 : k) →ₗ[nodalSubring k] nodeMaximalIdeal k where
  toFun x := ⟨⟨(X * x.val.1, x.val.2), by
    change eval 0 (X * x.val.1) = x.val.2.eval 0
    rw [cond]; simp⟩, by
    change eval 0 (X * x.val.1) = 0
    simp⟩
  map_add' x y := ideal_ext (mul_add _ _ _) rfl
  map_smul' r x := by
    apply ideal_ext
    · change X * (Polynomial.map (RingHom.id k) r.val.1 * x.val.1) = r.val.1 * (X * x.val.1)
      rw [Polynomial.map_id, mul_left_comm]
    · change Polynomial.map (RingHom.id k) r.val.2 * x.val.2 = r.val.2 * x.val.2
      rw [Polynomial.map_id]

lemma special_bij : Function.Bijective (special (k := k)) := by
  constructor
  · intro x y h
    exact pair_ext (mul_left_cancel₀ X_ne_zero
      (congrArg (fun z : nodeMaximalIdeal k => z.val.val.1) h))
      (congrArg (fun z : nodeMaximalIdeal k => z.val.val.2) h)
  · intro y
    have hy : y.val.val.1.eval 0 = 0 := y.property
    have hd : X ∣ y.val.val.1 := by rw [X_dvd_iff, coeff_zero_eq_eval_zero]; exact hy
    obtain ⟨p,hp⟩ := hd
    refine ⟨⟨(p,y.val.val.2), ?_⟩, ideal_ext hp.symm rfl⟩
    change y.val.val.2.eval 0 = 0 * p.eval 0
    rw [← node, hy, zero_mul]

def ordinary (c : k) : nodalSubring k →ₗ[nodalSubring k] B c where
  toFun r := ⟨(r.val.1, C c * r.val.2), by
    change eval 0 (C c * r.val.2) = c * r.val.1.eval 0
    rw [eval_mul, eval_C, node]⟩
  map_add' x y := pair_ext rfl (mul_add _ _ _)
  map_smul' r x := by
    apply pair_ext
    · change r.val.1 * x.val.1 = Polynomial.map (RingHom.id k) r.val.1 * x.val.1
      rw [Polynomial.map_id]
    · change C c * (r.val.2 * x.val.2) = Polynomial.map (RingHom.id k) r.val.2 * (C c * x.val.2)
      rw [Polynomial.map_id, mul_left_comm]

lemma ordinary_bij (c : k) (hc : c ≠ 0) : Function.Bijective (ordinary c) := by
  constructor
  · intro x y h
    exact Subtype.ext (Prod.ext (congrArg (fun z : B c => z.val.1) h)
      (mul_left_cancel₀ (C_ne_zero.mpr hc) (congrArg (fun z : B c => z.val.2) h)))
  · intro y
    refine ⟨⟨(y.val.1, C c⁻¹ * y.val.2), ?_⟩, pair_ext rfl ?_⟩
    · change y.val.1.eval 0 = eval 0 (C c⁻¹ * y.val.2)
      rw [eval_mul, eval_C, cond, inv_mul_cancel_left₀ hc]
    · change C c * (C c⁻¹ * y.val.2) = y.val.2
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]

lemma noncyclic : ¬ ∃ m : nodeMaximalIdeal k, ∀ u : nodeMaximalIdeal k,
    ∃ r : nodalSubring k, r • m = u := by
  rintro ⟨m,hm⟩
  obtain ⟨r,hr⟩ := hm ⟨⟨(X,0), by change eval 0 X = eval (0 : k) 0; simp⟩,
    by change eval (0 : k) X = 0; simp⟩
  obtain ⟨s,hs⟩ := hm ⟨⟨(0,X), by change eval 0 0 = eval (0 : k) X; simp⟩,
    by change eval (0 : k) 0 = 0; simp⟩
  have h₁ : r.val.1 * m.val.val.1 = X := congrArg (fun z : nodeMaximalIdeal k => z.val.val.1) hr
  have h₂ : r.val.2 * m.val.val.2 = 0 := congrArg (fun z : nodeMaximalIdeal k => z.val.val.2) hr
  have h₃ : s.val.2 * m.val.val.2 = X := congrArg (fun z : nodeMaximalIdeal k => z.val.val.2) hs
  have hz := (mul_eq_zero.mp h₂).resolve_right (by intro h; rw [h, mul_zero] at h₃; exact X_ne_zero h₃.symm)
  have hd : X ∣ r.val.1 := by rw [X_dvd_iff, coeff_zero_eq_eval_zero, node, hz, eval_zero]
  obtain ⟨p,hp⟩ := hd
  rw [hp, mul_assoc] at h₁
  have he := mul_left_cancel₀ X_ne_zero (h₁.trans (mul_one X).symm)
  have h := congrArg (eval 0) he
  have hm0 : m.val.val.1.eval 0 = 0 := m.property
  simp [hm0] at h

variable {r : ℕ}
lemma start (D : Matrix (Fin r) (Fin r) k) :
    (-D).charmatrix.map (eval 0) = D := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.charmatrix, Matrix.scalar_apply, h]

lemma good (D : Matrix (Fin r) (Fin r) k) (t : k)
    (ht : t ∉ D.charpoly.roots) :
    IsUnit (D.charmatrix.map (eval t)).det := by
  change IsUnit ((evalRingHom t).mapMatrix D.charmatrix).det
  rw [← RingHom.map_det, isUnit_iff_ne_zero]
  exact fun h => ht ((mem_roots D.charpoly_monic.ne_zero).mpr h)

lemma bound (D : Matrix (Fin r) (Fin r) k) [DecidableEq k] :
    D.charpoly.roots.toFinset.card ≤ r := by
  apply le_trans (Multiset.toFinset_card_le _)
  simpa [Matrix.charpoly_natDegree_eq_dim] using card_roots' D.charpoly

end
end OMA.Aux_mo_207744

open OMA.Aux_mo_207744 OMA.S_mo_207744 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_207744.main := by
  constructor
  · intro k _
    refine ⟨noncyclic, T k, inferInstance, inferInstance, inferInstance, inferInstance,
      (fun c : k => ↥(B c)), fun _ => inferInstance, fun _ => inferInstance, (spec (k := k)), ?_⟩
    refine ⟨inferInstance, onto, kernel, ?_, ?_⟩
    · exact ⟨LinearEquiv.ofBijective (special (k := k)) special_bij⟩
    · exact fun c hc => ⟨LinearEquiv.ofBijective (ordinary c) (ordinary_bij c hc)⟩
  · intro k _ _ r D E
    classical
    let S := (-D).charpoly.roots.toFinset ∪ (-E).charpoly.roots.toFinset
    have hg : ∀ t : k, t ∉ S → IsLocallyFreeGlueing
        ((-D).charmatrix.map (eval t)) ((-E).charmatrix.map (eval t)) := by
      intro t ht
      simp only [S, Finset.mem_union, Multiset.mem_toFinset, not_or] at ht
      exact ⟨good _ _ ht.1, good _ _ ht.2⟩
    obtain ⟨t,ht⟩ := S.exists_notMem
    refine ⟨_, _, S, start D, start E, ?_, hg, t, hg t ht⟩
    rw [two_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (bound (-D)) (bound (-E)))
