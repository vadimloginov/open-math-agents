import OMAStatements.S_mo_404900
import Mathlib
-- ID: mo-404900
-- UTC: 2026-12-25T11:19:43Z
-- SHA: facbe56ae02ec930ed5d8d69bca31876a8567c16
-- Model: GPT-6

open DirectSum

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_404900.main := by
  classical
  intro R _ _ 𝒜 _ S homog ρ mem fix add lin
  -- It suffices to check an additive property on all multiples of the generators.
  have span_aux {A : Type} [CommRing A] (s : Set A) (Q : A → Prop)
      (hz : Q 0) (ha : ∀ a b, Q a → Q b → Q (a + b))
      (hm : ∀ a ∈ s, ∀ b, Q (b * a)) {x : A} (hx : x ∈ Ideal.span s) : Q x := by
    have h : ∀ b, Q (b * x) := by
      induction hx using Submodule.span_induction with
      | mem a h => exact hm a h
      | zero => simpa using hz
      | add a b _ _ h₁ h₂ =>
        intro c
        rw [mul_add]
        exact ha _ _ (h₁ c) (h₂ c)
      | smul a x _ ih =>
        intro b
        rw [smul_eq_mul, ← mul_assoc]
        exact ih _
    simpa using h 1
  -- Extend an ideal to R, choose finitely many original generators and retract.
  have noeth : IsNoetherianRing S := by
    apply (isNoetherianRing_iff_ideal_fg S).mpr
    intro I
    let j : S → R := Subtype.val
    obtain ⟨G,hG,eG⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := R)
      (j '' (I : Set S))).mp (IsNoetherian.noetherian _)
    obtain ⟨t,ht,ft,et⟩ := G.finite_toSet.exists_subset_finite_image_eq hG
    refine Submodule.fg_def.mpr ⟨t,ft,le_antisymm (Ideal.span_le.mpr ht) ?_⟩
    intro x hx
    have h : j x ∈ Ideal.span (j '' t) := by
      change Ideal.span (j '' (I : Set S)) = Ideal.span (G : Set R) at eG
      rw [et, ← eG]
      exact Ideal.subset_span (Set.mem_image_of_mem j hx)
    let r : R → S := fun y => ⟨ρ y, mem y⟩
    have he : r (j x) = x := Subtype.ext (fix x x.property)
    rw [← he]
    refine span_aux _ (fun y => r y ∈ Ideal.span t) ?_ ?_ ?_ h
    · have h0 : r 0 = 0 := Subtype.ext (fix 0 S.zero_mem)
      rw [h0]
      exact Submodule.zero_mem _
    · intro a b ha hb
      have e : r (a + b) = r a + r b := Subtype.ext (add a b)
      rw [e]
      exact Submodule.add_mem _ ha hb
    · rintro _ ⟨a,ha,rfl⟩ b
      have e : r (b * j a) = r b * a := by
        rw [mul_comm b, mul_comm (r b)]
        exact Subtype.ext (lin a a.property b)
      rw [e]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ha)
  refine ⟨noeth, ?_⟩
  let U : Set S := {x | ∃ d, 0 < d ∧ (x : R) ∈ 𝒜 d}
  obtain ⟨G,hG,eG⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := S) U).mp
    (IsNoetherian.noetherian _)
  let F : Finset R := G.image Subtype.val
  have good : ∀ f ∈ F, f ∈ S ∧ ∃ d, 0 < d ∧ f ∈ 𝒜 d := by
    intro f hf
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hf
    exact ⟨x.property, hG hx⟩
  refine ⟨F,good,le_antisymm (Subring.closure_le.mpr ?_) ?_⟩
  · rintro x (h|h)
    · exact h.1
    · exact (good x h).1
  let T := Subring.closure ({x : R | x ∈ S ∧ x ∈ 𝒜 0} ∪ (F : Set R))
  have gen (n : ℕ) (x : S) (hx : (x : R) ∈ 𝒜 n) : (x : R) ∈ T := by
    induction n using Nat.strong_induction_on generalizing x with
    | h n ih =>
      by_cases hn : n = 0
      · subst n
        exact Subring.subset_closure (Or.inl ⟨x.property,hx⟩)
      have h : x ∈ Ideal.span (G : Set S) := by
        change Ideal.span U = Ideal.span (G : Set S) at eG
        rw [← eG]
        exact Ideal.subset_span (show x ∈ U from ⟨n,Nat.pos_of_ne_zero hn,hx⟩)
      suffices hh : (decompose 𝒜 (x : R) n : R) ∈ T by
        rwa [decompose_of_mem_same 𝒜 hx] at hh
      refine span_aux _ (fun y : S => (decompose 𝒜 (y : R) n : R) ∈ T) ?_ ?_ ?_ h
      · simp
      · intro a b ha hb
        simp only [Subring.coe_add, decompose_add, DirectSum.add_apply, AddSubgroup.coe_add]
        exact T.add_mem ha hb
      · intro a ha b
        obtain ⟨d,hd,had⟩ := hG ha
        change (decompose 𝒜 ((b : R) * (a : R)) n : R) ∈ T
        by_cases le : d ≤ n
        · rw [coe_decompose_mul_of_right_mem_of_le 𝒜 had le]
          refine T.mul_mem (ih (n-d) (by omega)
            ⟨_,homog b b.property (n-d)⟩ (decompose 𝒜 (b : R) (n-d)).property) ?_
          exact Subring.subset_closure (Or.inr (Finset.mem_image.mpr ⟨a,ha,rfl⟩))
        · rw [coe_decompose_mul_of_right_mem_of_not_le 𝒜 had le]
          exact T.zero_mem
  intro x hx
  rw [← sum_support_decompose 𝒜 x]
  exact T.sum_mem fun n _ => gen n ⟨_,homog x hx n⟩ (decompose 𝒜 x n).property
