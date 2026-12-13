import OMAStatements.S_mo_409818
import Mathlib

-- Problem: mo-409818
-- Upstream: https://mathoverflow.net/questions/409818
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_409818
open OMA.S_mo_409818

noncomputable abbrev asField (k : FieldData) : Field k.Carrier := by
  classical
  letI : Add k.Carrier := ⟨k.add⟩
  letI : Mul k.Carrier := ⟨k.mul⟩
  letI : Neg k.Carrier := ⟨k.neg⟩
  letI : Zero k.Carrier := ⟨k.zero⟩
  letI : One k.Carrier := ⟨k.one⟩
  letI : Inv k.Carrier := ⟨fun x => if x = k.zero then k.zero else k.inv x⟩
  exact Field.ofMinimalAxioms _ k.add_assoc k.zero_add k.neg_add k.mul_assoc
    k.mul_comm k.one_mul (by
      intro a ha
      change k.mul a (if a = k.zero then k.zero else k.inv a) = k.one
      change a ≠ k.zero at ha
      rw [if_neg ha, k.mul_inv a ha]) (if_pos rfl) k.left_distrib
    ⟨_, _, k.one_ne_zero⟩

lemma filt {K : Type} (l : List K) (p : K → Bool) :
    (l.filter p).length = (l.map fun x => if p x then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h, ih, Nat.add_comm]

variable {K : Type} [Field K] [DecidableEq K] (s : Finset K) (hs : ∀ x, x ∈ s)
include hs

lemma splitSum (f : K → ℕ) (b : ℕ) (h : ∀ x, x ≠ 0 → f x = b) :
    ∑ x ∈ s, f x = f 0 + (s.card - 1) * b := by
  rw [← Finset.add_sum_erase s f (hs 0)]
  congr 1
  rw [Finset.sum_congr (s₂ := s.erase 0) (g := fun _ => b) rfl
    (fun x hx => h x (Finset.mem_erase.mp hx).1)]
  simp [Finset.card_erase_of_mem (hs 0)]

lemma triple (a b c : K) :
    (∑ d ∈ s, ∑ e ∈ s, ∑ f ∈ s,
      if a*f + -(b*e) + c*d = 0 then 1 else 0 : ℕ) =
    if a = 0 ∧ b = 0 ∧ c = 0 then s.card^3 else s.card^2 := by
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      by_cases hc : c = 0
      · simp [hc]; ring
      · simp [hc, mul_eq_zero, hs 0, pow_two]
    · have h (e d : K) : -(b*e) + c*d = 0 ↔ e = c*d/b := by
        rw [eq_div_iff hb, mul_comm e]
        constructor <;> intro he <;> linear_combination -he
      simp [hb, h, hs, pow_two]
  · have h (f e d : K) : a*f + -(b*e) + c*d = 0 ↔ f = (b*e-c*d)/a := by
      rw [eq_div_iff ha, mul_comm f]
      constructor <;> intro he <;> linear_combination he
    simp [ha, h, hs, pow_two]

lemma count :
    (∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, ∑ e ∈ s, ∑ f ∈ s,
      if a*f + -(b*e) + c*d = 0 then 1 else 0 : ℕ) =
    s.card^3 + (s.card^3 - 1)*s.card^2 := by
  simp_rw [triple s hs]
  rw [splitSum s hs _ (s.card * (s.card * s.card^2)) (by intro x hx; simp [hx])]
  rw [splitSum s hs _ (s.card * s.card^2) (by intro x hx; simp [hx])]
  rw [splitSum s hs _ (s.card^2) (by intro x hx; simp [hx])]
  simp only [and_self, if_true]
  have hp := Finset.card_pos.mpr ⟨_, hs 0⟩
  have h3 : 1 ≤ s.card^3 := one_le_pow₀ hp
  zify [hp, h3]
  ring

omit hs in
lemma fanBound (fan : SmoothCompleteFan4) :
    2 * fan.cones2.length ≤ fan.f1 * (fan.f1 - 1) := by
  let t := fan.cones2.toFinset
  have lt (p) (hp : p ∈ t) : p.1.val < p.2.val :=
    fan.cones2_strict p (List.mem_toFinset.mp hp)
  have hd : Disjoint t (t.image Prod.swap) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp h
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
    exact (lt q hq).not_ge (lt _ hp).le
  have hsub : t ∪ t.image Prod.swap ⊆ (Finset.univ : Finset (Fin fan.f1)).offDiag := by
    intro p hp
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and]
    rcases Finset.mem_union.mp hp with h|h
    · exact ne_of_lt (show p.1 < p.2 from lt p h)
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
      exact ne_of_gt (show q.1 < q.2 from lt q hq)
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ Prod.swap_injective,
    Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
    show t.card = fan.cones2.length from List.toFinset_card_of_nodup fan.cones2_nodup] at h
  rwa [two_mul, Nat.mul_sub_one]

end OMA.Aux_mo_409818

open OMA.S_mo_409818 OMA.Aux_mo_409818

theorem OMA.solution : type_of% @OMA.S_mo_409818.main := by
  classical
  refine ⟨?_, ?_, ?_, fanBound, ?_⟩
  · intro k s v
    let _ := asField k
    change s*v.x0*(s*v.x5) + -(s*v.x1*(s*v.x4)) + s*v.x2*(s*v.x3) =
      s*s*(v.x0*v.x5 + -(v.x1*v.x4) + v.x2*v.x3)
    ring
  · intro k v
    let _ := asField k
    cases v with
    | mk a b c d e f =>
      change Vec6.mk (k := k) f (-e) d c (-b) a = Vec6.mk 0 0 0 0 0 0 ↔
        Vec6.mk (k := k) a b c d e f = Vec6.mk 0 0 0 0 0 0
      simp only [Vec6.mk.injEq, neg_eq_zero]
      tauto
  · intro F
    let _ := asField F.field
    have hs (x) : x ∈ F.elems.toFinset := List.mem_toFinset.mpr (F.elems_complete x)
    have hc := List.toFinset_card_of_nodup F.elems_nodup
    have hp : 2 ≤ F.elems.length := by
      rw [← hc]
      exact Finset.one_lt_card.mpr ⟨_, hs _, _, hs _, F.field.one_ne_zero⟩
    refine ⟨hp, ?_⟩
    have h := count F.elems.toFinset hs
    rw [hc] at h
    have he : pluckerAffineCount F =
        F.elems.length ^ 3 + (F.elems.length ^ 3 - 1) * F.elems.length ^ 2 := by
      unfold pluckerAffineCount
      simp only [List.length_flatMap, filt, F.beq_iff, ← List.sum_toFinset _ F.elems_nodup]
      exact h
    rw [he]
    refine ⟨rfl, ?_⟩
    unfold pluckerProjPoly
    have h1 : 1 ≤ F.elems.length := by omega
    have h3 : 1 ≤ F.elems.length^3 := one_le_pow₀ h1
    have ht : 1 ≤ F.elems.length^3 + (F.elems.length^3 - 1)*F.elems.length^2 := by omega
    zify [h1,h3,ht]
    ring
  · intro fan h
    norm_num [toricPointCount, pluckerProjPoly] at h
    have hb := fanBound fan
    have hf : fan.f1 = 5 := by omega
    conv_rhs at hb => rw [hf]
    omega
