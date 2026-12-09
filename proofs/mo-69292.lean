import OMAStatements.S_mo_69292
import Mathlib

-- Problem: mo-69292
-- Upstream: https://mathoverflow.net/questions/69292
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux69292

lemma pair_add {ι M N : Type} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) {i j k : ι} (h : P.coroot k = P.coroot i + P.coroot j) (l : ι) :
    P.pairing l k = P.pairing l i + P.pairing l j := by
  simp only [← RootPairing.root_coroot_eq_pairing, h, map_add]

lemma pair_neg {ι M N : Type} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) {x y : ι} (h : P.root x = -P.root y) (l : ι) :
    P.pairing l x = -P.pairing l y := by
  have h2 : P.coroot x = -P.coroot y :=
    P.coroot_eq_neg_iff.mpr (P.root_eq_neg_iff.mp h)
  simp only [← RootPairing.root_coroot_eq_pairing, h2, map_neg]

lemma key {ι M N : Type} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N)
    (hs : ∀ i j : ι, P.root j ≠ P.root i → P.root j ≠ -P.root i → |P.pairing i j| ≤ 1)
    (i j k : ι) (h : P.coroot k = P.coroot i + P.coroot j) :
    P.root k = P.root i + P.root j := by
  have hadd := pair_add P h
  have hii := P.pairing_same i
  have hjj := P.pairing_same j
  have hkk := P.pairing_same k
  have e1 := hadd i
  have e2 := hadd j
  have e3 := hadd k
  have inj := P.root.injective
  by_cases c1 : P.root k = P.root i
  · have := inj c1; subst this; omega
  by_cases c2 : P.root k = P.root j
  · have := inj c2; subst this; omega
  by_cases c3 : P.root j = P.root i
  · have := inj c3; subst this
    by_cases c4 : P.root k = -P.root j
    · have := pair_neg P c4 j; omega
    · have := hs j k c1 c4; rw [abs_le] at this; omega
  by_cases c4 : P.root j = -P.root i
  · have := pair_neg P c4 k; omega
  have c3' : P.root i ≠ P.root j := fun h => c3 h.symm
  have c4' : P.root i ≠ -P.root j := fun h => c4 (by rw [h, neg_neg])
  have ha := hs i j c3 c4
  have hb := hs j i c3' c4'
  rw [abs_le] at ha hb
  by_cases c5 : P.root k = -P.root i
  · have := pair_neg P c5 i; omega
  by_cases c6 : P.root k = -P.root j
  · have := pair_neg P c6 j; omega
  have hc := hs i k c1 c5
  have hd := hs j k c2 c6
  rw [abs_le] at hc hd
  have a1 : P.pairing i j = -1 := by omega
  have b1 : P.pairing j i = -1 := by omega
  have hm : P.reflectionPerm i j = k := by
    apply P.coroot.injective
    rw [P.coroot_reflectionPerm, P.coreflection_apply_coroot, a1, h]
    simp [add_comm]
  rw [← hm, P.root_reflectionPerm, P.reflection_apply_root, b1]
  simp [add_comm]

end OMA.Aux69292

theorem OMA.solution : type_of% @OMA.S_mo_69292.main := by
  intro ι M N _ _ _ P hs g hg i j k hi hj h
  rw [OMA.Aux69292.key P hs i j k h, hg, hi, hj, mul_one]
