import OMAStatements.S_mo_234054
import Mathlib

-- Problem: mo-234054
-- Upstream: https://mathoverflow.net/questions/234054
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_234054
open OMA.S_mo_234054 MvPolynomial SimpleGraph

lemma total (A : StableMap 2 2) : ∑ i, A.deg i = 1 := by
  have := A.total
  omega

lemma size (A : StableMap 2 2) : A.n = 1 := by
  classical
  have h : ∑ _i : Fin A.n, 3 ≤ ∑ i, (A.G.degree i + 3 * A.deg i) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : A.deg i = 0
    · have hs := A.stable i hi
      rw [Set.ncard, Set.encard, ENat.card_eq_coe_fintype_card, ENat.toNat_natCast, card_neighborSet_eq_degree] at hs
      simpa [hi] using hs
    · omega
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, total, A.G.sum_degrees_eq_twice_card_edges,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  have ht := A.tree.card_edgeFinset
  rw [Fintype.card_fin] at ht
  omega

lemma degreeOne (A : StableMap 2 2) (i : Fin A.n) : HasDegree (A.f i) 1 := by
  let : Subsingleton (Fin A.n) := Fintype.card_le_one_iff_subsingleton.mp (by simp [size A])
  have h := total A
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj =>
    (hj (Subsingleton.elim j i)).elim)] at h
  exact h ▸ A.morphism i

noncomputable def base : StableMap 2 2 where
  n := 1
  G := ⊥
  tree := IsTree.mk (Connected.mk (preconnected_bot_iff_subsingleton.mpr inferInstance)) isAcyclic_bot
  node := fun _ _ => none
  distinct := fun _ _ _ _ _ _ => Subsingleton.elim _ _
  f := fun _ => id
  deg := fun _ => 1
  morphism := by
    intro _
    refine ⟨X 0, X 1, isHomogeneous_X _ _, isHomogeneous_X _ _, ?_⟩
    intro x y h
    simpa using And.intro h (rfl : proj x y = proj x y)
  glue := fun _ _ h => False.elim h
  stable := by simp
  total := by simp

lemma linear {p : MvPolynomial (Fin 2) ℂ} (hp : p.IsHomogeneous 1)
    (x y z w a b : ℂ) :
    eval ![a*x-b*z, a*y-b*w] p = a * eval ![x,y] p - b * eval ![z,w] p := by
  rw [← p.support_sum_monomial_coeff, map_sum, map_sum, map_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  have h := hp.degree_eq_sum_deg_support hs
  have hs' := Finsupp.sum_fintype s (fun _ n => n) (by simp)
  change (∑ i ∈ s.support, s i) = _ at hs'
  rw [hs', Fin.sum_univ_two] at h
  have prodEval (v : Fin 2 → ℂ) := Finsupp.prod_fintype s (fun i n => v i ^ n) (by simp)
  simp only [eval_monomial, prodEval, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases (show s 0 = 0 ∧ s 1 = 1 ∨ s 0 = 1 ∧ s 1 = 0 by omega) with ⟨h0,h1⟩ | ⟨h0,h1⟩ <;>
    rw [h0,h1] <;> ring

lemma rep (u : Line) : ∃ x y, (x ≠ 0 ∨ y ≠ 0) ∧ u = proj x y := by
  cases u with
  | none => exact ⟨1,0,by simp [proj]⟩
  | some x => exact ⟨x,1,by simp [proj]⟩

lemma cross {x y z w : ℂ} (h : x ≠ 0 ∨ y ≠ 0) (k : z ≠ 0 ∨ w ≠ 0) :
    proj x y = proj z w ↔ x*w = z*y := by
  by_cases hy : y = 0 <;> by_cases hw : w = 0 <;>
    simp_all [proj, div_eq_div_iff, mul_eq_zero]

lemma inj {f : Line → Line} (hf : HasDegree f 1) : Function.Injective f := by
  obtain ⟨p,q,hp,hq,H⟩ := hf
  intro u v huv
  obtain ⟨x,y,h,rfl⟩ := rep u
  obtain ⟨z,w,k,rfl⟩ := rep v
  obtain ⟨h₁,e₁⟩ := H x y h
  obtain ⟨h₂,e₂⟩ := H z w k
  rw [e₁,e₂, cross h₁ h₂] at huv
  apply (cross h k).mpr
  have aux (a b : ℂ) (ha : a ≠ 0)
      (ep : a * eval ![x,y] p = b * eval ![z,w] p)
      (eq : a * eval ![x,y] q = b * eval ![z,w] q) : x*w = z*y := by
    have hh : ¬ (a*x-b*z ≠ 0 ∨ a*y-b*w ≠ 0) := by
      intro hn
      have hh := (H _ _ hn).1
      simp [linear hp, linear hq, ep, eq] at hh
    push Not at hh
    apply mul_left_cancel₀ ha
    linear_combination w * hh.1 - z * hh.2
  rcases h₂ with hp' | hq'
  · exact aux _ (eval ![x,y] p) hp' (mul_comm _ _) huv.symm
  · exact aux _ (eval ![x,y] q) hq' (by rw [mul_comm, huv, mul_comm]) (mul_comm _ _)

lemma canonical (A : StableMap 2 2) : Quot.mk Isomorphic A = Quot.mk Isomorphic base := by
  let : Subsingleton (Fin A.n) := Fintype.card_le_one_iff_subsingleton.mp (by simp [size A])
  let e : Fin A.n ≃ Fin base.n := finCongr (size A)
  have noEdge (i j : Fin A.n) (h : A.G.Adj i j) : False := h.ne (Subsingleton.elim i j)
  apply Quot.sound
  refine ⟨⟨e, ?_⟩, A.f, degreeOne A, fun i j h => (noEdge i j h).elim, fun _ _ => rfl⟩
  intro i j
  exact ⟨fun h => False.elim h, fun h => (noEdge i j h).elim⟩

end OMA.Aux_mo_234054

open OMA.S_mo_234054 OMA.Aux_mo_234054 in
theorem OMA.solution : type_of% @OMA.S_mo_234054.main := by
  let : Nonempty (Moduli 2 2) := ⟨Quot.mk Isomorphic base⟩
  let : Subsingleton (Moduli 2 2) := by
    constructor
    intro x y
    induction x using Quot.inductionOn with
    | _ A =>
      induction y using Quot.inductionOn with
      | _ B => exact (canonical A).trans (canonical B).symm
  refine ⟨2,2,by decide,by decide,inferInstance,inferInstance,?_⟩
  intro t
  refine ⟨Set.univ, ?_, fun A _ => size A, Set.univ, isOpen_univ, by simp, ?_⟩
  · obtain ⟨x⟩ := (inferInstance : Nonempty (Moduli 2 2))
    have hx : x ∈ ⋃₀ irreducibleComponents (Moduli 2 2) := by simp [sUnion_irreducibleComponents]
    obtain ⟨C,hC,hx⟩ := Set.mem_sUnion.mp hx
    have he : C = Set.univ := Set.eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx
    exact he ▸ hC
  · intro A _ i
    exact ⟨∅, Set.finite_empty, (inj (degreeOne A i)).injOn⟩
