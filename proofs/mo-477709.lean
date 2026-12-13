import OMAStatements.S_mo_477709
import Mathlib

-- Problem: mo-477709
-- Upstream: https://mathoverflow.net/questions/477709
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_477709
namespace OMA.Aux_mo_477709
variable {r : Nat}

lemma sf (f : Fin r → Int) : sumFin r f = ∑ i, f i := by
  induction r with
  | zero => simp [sumFin]
  | succ r ih => rw [sumFin, ih, Fin.sum_univ_castSucc]; rfl

lemma sn (f : Fin r → Nat) : sumFinNat r f = ∑ i, f i := by
  induction r with
  | zero => simp [sumFinNat]
  | succ r ih => rw [sumFinNat, ih, Fin.sum_univ_castSucc]; rfl

lemma count (S : ExtIdx r) (n : Nat) :
    koszulCount r S n = ∑ i, if i.val < n ∧ S i = true then 1 else 0 := by
  induction r with
  | zero => simp [koszulCount]
  | succ r ih =>
    rw [koszulCount, ih, Fin.sum_univ_castSucc]
    simp [Fin.last]

lemma signChange (S : ExtIdx r) (i j : Fin r) (b : Bool) (h : S i ≠ b) :
    koszulSign j (setExt i b S) =
      if i < j then -koszulSign j S else koszulSign j S := by
  have E : (∑ k : Fin r, (if k.val < j.val ∧ setExt i b S k = true then 1 else 0)) +
      (if i < j ∧ S i = true then 1 else 0) =
      (∑ k : Fin r, if k.val < j.val ∧ S k = true then 1 else 0) +
      (if i < j ∧ b = true then 1 else 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ (fun k : Fin r => if k.val < j.val ∧ S k = true then 1 else 0) (Finset.mem_univ i)]
    have eq : ∀ k ∈ Finset.univ.erase i, setExt i b S k = S k := by
      intro k hk
      simp [setExt, (Finset.mem_erase.mp hk).1]
    have ee := Finset.sum_congr (s₁ := Finset.univ.erase i) rfl (fun k hk => congrArg (fun x : Bool => if k.val < j.val ∧ x = true then (1 : Nat) else 0) (eq k hk))
    rw [ee]
    simp only [setExt, ↓reduceIte, Fin.lt_def]
    ring
  unfold koszulSign
  rw [count, count]
  cases b <;> simp_all only [Bool.not_eq_true, Bool.not_eq_false, Bool.false_eq_true,
    and_true, and_false, ↓reduceIte] <;> split_ifs at * <;> omega

def term (c : BKChain r) (a : PolyIdx r) (S : ExtIdx r) (i : Fin r) : Int :=
  if S i = false ∧ 0 < a i then koszulSign i S * c (decPoly i a) (setExt i true S) else 0

lemma diff (c : BKChain r) (a : PolyIdx r) (S : ExtIdx r) :
    borelDiff c a S = ∑ i, term c a S i := by
  simp [borelDiff, sf, term, Nat.succ_le_iff]

lemma square (c : BKChain r) : borelDiff (borelDiff c) = bkZero := by
  funext a S
  let F := fun i j : Fin r => term (fun x T => term c x T j) a S i
  have E : borelDiff (borelDiff c) a S = ∑ i, ∑ j, F i j := by
    rw [diff]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : S i = false ∧ 0 < a i <;> simp [F, term, h, diff, Finset.mul_sum]
  have anti (i j : Fin r) : F i j = -F j i := by
    by_cases hij : i = j
    · subst j
      simp [F, term, setExt]
    have A : decPoly j (decPoly i a) = decPoly i (decPoly j a) := by
      funext k
      simp [decPoly]
      split_ifs <;> grind
    have B : setExt j true (setExt i true S) = setExt i true (setExt j true S) := by
      funext k
      simp [setExt]
      grind
    dsimp only [F, term]
    rw [A, B]
    have hi : setExt j true S i = S i := by simp [setExt, hij]
    have hj : setExt i true S j = S j := by simp [setExt, Ne.symm hij]
    rw [hi, hj, show decPoly i a j = a j by simp [decPoly, Ne.symm hij],
      show decPoly j a i = a i by simp [decPoly, hij]]
    by_cases u : S i = false ∧ 0 < a i
    · by_cases v : S j = false ∧ 0 < a j
      · rw [if_pos u, if_pos v, if_pos v, if_pos u,
          signChange S i j true (by simp [u.1]), signChange S j i true (by simp [v.1])]
        rcases lt_or_gt_of_ne hij with h | h <;> simp [h, not_lt.mpr h.le] <;> ring
      · simp [v]
    · simp [u]
  have H : (∑ i, ∑ j, F i j) = -(∑ i, ∑ j, F i j) := by
    conv => lhs; rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => anti i j
  rw [E]
  unfold bkZero
  omega

lemma spec (a : PolyIdx r) (S : ExtIdx r) (m : Nat) (hm : m ≤ r) :
    match firstActiveAux a S m hm with
    | none => ∀ j : Fin r, j.val < m → a j = 0 ∧ S j = false
    | some i => i.val < m ∧ (0 < a i ∨ S i = true) ∧
        ∀ j < i, a j = 0 ∧ S j = false := by
  induction m with
  | zero => simp [firstActiveAux]
  | succ m ih =>
    specialize ih (by omega)
    rw [firstActiveAux]
    cases h : firstActiveAux a S m (by omega) <;> rw [h] at ih
    · simp only
      by_cases t : (decide (a ⟨m, hm⟩ > 0) || S ⟨m, hm⟩) = true
      · rw [if_pos t]
        exact ⟨Nat.lt_succ_self _, by simpa using t, ih⟩
      · rw [if_neg t]
        intro j hj
        by_cases e : j.val = m
        · have : j = ⟨m, hm⟩ := Fin.ext e
          subst j
          simp_all
        · exact ih j (by omega)
    · exact ⟨by exact Nat.lt_succ_of_lt ih.1, ih.2⟩

lemma preserve (a : PolyIdx r) (S : ExtIdx r) (j : Fin r) (hj : 0 < a j) :
    firstActive r (decPoly j a) (setExt j true S) = firstActive r a S := by
  unfold firstActive
  suffices ∀ m (h : m ≤ r), firstActiveAux (decPoly j a) (setExt j true S) m h =
      firstActiveAux a S m h from this r (le_refl r)
  intro m h
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [firstActiveAux, firstActiveAux, ih]
    by_cases e : (⟨m,h⟩ : Fin r) = j
    · simp [e, setExt, hj]
    · simp [decPoly, setExt, e]

lemma firstSign (S : ExtIdx r) (i : Fin r) (h : ∀ j < i, S j = false) :
    koszulSign i S = 1 := by
  have E : koszulCount r S i.val = 0 := by
    rw [count]
    apply Finset.sum_eq_zero
    intro j _
    by_cases e : j < i
    · simp [h j e]
    · simp [show ¬ j.val < i.val from e]
  simp [koszulSign, E]

lemma contract (c : BKChain r) (a : PolyIdx r) (S : ExtIdx r) (i : Fin r)
    (hi : firstActive r a S = some i) (act : 0 < a i ∨ S i = true)
    (low : ∀ j < i, a j = 0 ∧ S j = false) :
    bkAdd (borelDiff (borelHomotopy c)) (borelHomotopy (borelDiff c)) a S = c a S := by
  have sg := firstSign S i fun j h => (low j h).2
  unfold bkAdd
  rw [diff]
  conv => lhs; rhs; unfold borelHomotopy; rw [hi]
  cases si : S i with
  | false =>
    simp only [si, Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [Finset.sum_eq_single i]
    · have ha : 0 < a i := act.resolve_right (by simp [si])
      have A : incPoly i (decPoly i a) = a := by
        funext k
        by_cases e : k = i <;> simp [incPoly, decPoly, e, Nat.sub_add_cancel ha]
      have B : setExt i false (setExt i true S) = S := by
        funext k
        by_cases e : k = i <;> simp [setExt, e, si]
      rw [term, if_pos ⟨si, ha⟩, sg, one_mul, borelHomotopy, preserve a S i ha, hi]
      simp only [show setExt i true S i = true by simp [setExt], ↓reduceIte, A, B]
    · intro j _ hj
      unfold term
      split
      · rename_i h
        rw [borelHomotopy, preserve a S j h.2, hi]
        simp [setExt, Ne.symm hj, si]
      · rfl
    · simp
  | true =>
    simp only [si, ↓reduceIte, diff, ← Finset.sum_add_distrib]
    rw [Finset.sum_eq_single i]
    · have A : decPoly i (incPoly i a) = a := by
        funext k
        by_cases e : k = i <;> simp [incPoly, decPoly, e]
      have B : setExt i true (setExt i false S) = S := by
        funext k
        by_cases e : k = i <;> simp [setExt, e, si]
      simp only [term, si, Bool.true_eq_false, false_and, ↓reduceIte, zero_add,
        show setExt i false S i = false by simp [setExt],
        show 0 < incPoly i a i by simp [incPoly], and_self,
        signChange S i i false (by simp [si]), lt_irrefl, sg, A, B, one_mul]
    · intro j _ hj
      unfold term
      rw [show setExt i false S j = S j by simp [setExt, hj],
          show incPoly i a j = a j by simp [incPoly, hj]]
      by_cases h : S j = false ∧ 0 < a j
      · have ij : i < j := lt_of_not_ge fun e =>
          (Nat.ne_of_gt h.2) (low j (lt_of_le_of_ne e hj)).1
        have A : incPoly i (decPoly j a) = decPoly j (incPoly i a) := by
          funext k
          unfold incPoly decPoly
          split_ifs <;> grind
        have B : setExt i false (setExt j true S) = setExt j true (setExt i false S) := by
          funext k
          unfold setExt
          split_ifs <;> grind
        rw [if_pos h, if_pos h, borelHomotopy, preserve a S j h.2, hi,
          signChange S i j false (by simp [si]), if_pos ij]
        simp only [show setExt j true S i = true by simp [setExt, Ne.symm hj, si],
          ↓reduceIte, A, B, neg_mul, add_neg_cancel]
      · simp [h]
    · simp

lemma hom (c : BKChain r) (a : PolyIdx r) (S : ExtIdx r) :
    (isZeroBasis a S → bkAdd (borelDiff (borelHomotopy c)) (borelHomotopy (borelDiff c)) a S = 0) ∧
    (¬ isZeroBasis a S → bkAdd (borelDiff (borelHomotopy c)) (borelHomotopy (borelDiff c)) a S = c a S) := by
  have H := spec a S r le_rfl
  change (match firstActive r a S with
    | none => ∀ j : Fin r, j.val < r → a j = 0 ∧ S j = false
    | some i => i.val < r ∧ (0 < a i ∨ S i = true) ∧
        ∀ j < i, a j = 0 ∧ S j = false) at H
  cases h : firstActive r a S <;> rw [h] at H
  · have z : isZeroBasis a S := ⟨fun j => (H j j.isLt).1, fun j => (H j j.isLt).2⟩
    simp [z, bkAdd, borelDiff, sf, borelHomotopy, h, z.1]
  · rename_i i
    refine ⟨fun z => ?_, fun _ => contract c a S i h H.2.1 H.2.2⟩
    have := H.2.1
    simp [z.1, z.2] at this

lemma sr (w : Nat) (f : Nat → Int) : sumNatRange w f = ∑ i ∈ Finset.range (w+1), f i := by
  induction w with
  | zero => simp [sumNatRange]
  | succ w ih => rw [sumNatRange, ih, Finset.sum_range_succ _ (w+1)]

lemma shift (P E : Nat → Int) (w d : Nat) :
    (∑ i ∈ Finset.range (w+1), P i * (if w-i ≥ d then E (w-i-d) else 0)) =
    ∑ i ∈ Finset.range (w+1), (if i ≥ d then P (i-d) else 0) * E (w-i) := by
  by_cases h : d ≤ w
  · conv => lhs; rw [show w+1 = w+1-d+d by omega, Finset.sum_range_add]
    conv => rhs; rw [show w+1 = d+(w+1-d) by omega, Finset.sum_range_add]
    have z (f : Nat → Int) (hf : ∀ i < d, f i = 0) :
        ∑ i ∈ Finset.range d, f i = 0 :=
      Finset.sum_eq_zero fun i hi => hf i (Finset.mem_range.mp hi)
    rw [z _ (by intro i hi; simp [show ¬w-(w+1-d+i) ≥ d by omega]),
        z _ (by intro i hi; simp [show ¬i ≥ d by omega]), add_zero, zero_add]
    apply Finset.sum_congr rfl
    intro i hi
    replace hi := Finset.mem_range.mp hi
    simp [show w-i ≥ d by omega, show w-i-d = w-(d+i) by omega]
  · apply Finset.sum_congr rfl
    intro i hi
    replace hi := Finset.mem_range.mp hi
    simp [show ¬w-i ≥ d by omega, show ¬i ≥ d by omega]

lemma step (d : Nat) (P : Nat → Nat) (i : Nat) :
    polyBettiStep d P i = P i + if i ≥ d+1 then polyBettiStep d P (i-(d+1)) else 0 := by
  cases i with
  | zero => simp [polyBettiStep]
  | succ i =>
    rw [polyBettiStep]
    split <;> simp

lemma convEq (deg : Fin r → Nat) (w : Nat) :
    borelConv r deg w = if w = 0 then 1 else 0 := by
  induction r with
  | zero =>
    rw [borelConv, sr, Finset.sum_eq_single 0]
    · simp [polyBetti, extEulerCoeff]
    · intro i _ hi
      simp [polyBetti, hi]
    · simp
  | succ r ih =>
    let g := fun i : Fin r => deg i.castSucc
    let d := deg (Fin.last r)
    let P := fun i => (polyBettiStep d (polyBetti r g) i : Int)
    let E := extEulerCoeff r g
    rw [← ih g, borelConv, borelConv, sr, sr]
    change (∑ i ∈ Finset.range (w+1), P i * (E (w-i) -
      if w-i ≥ d+1 then E (w-i-(d+1)) else 0)) = _
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [shift P E, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← sub_mul]
    have eq : P i = (polyBetti r g i : Int) + if i ≥ d+1 then P (i-(d+1)) else 0 := by
      unfold P
      rw [step d _ i, Nat.cast_add]
      split <;> simp
    rw [eq, add_sub_cancel_right]

lemma extendSum {R : Nat} (hr : r ≤ R) (f : Fin r → Nat) (g : Fin R → Nat)
    (eq : ∀ i : Fin r, g (Fin.castLE hr i) = f i)
    (z : ∀ j : Fin R, r ≤ j.val → g j = 0) : ∑ j, g j = ∑ i, f i := by
  induction R, hr using Nat.le_induction with
  | base =>
    have : g = f := funext fun i => eq i
    rw [this]
  | succ R h ih =>
    rw [Fin.sum_univ_castSucc, z _ (by simpa using h), add_zero]
    exact ih _ (fun i => eq i) (fun j hj => z j.castSucc hj)

lemma stable {R N : Nat} (hr : r ≤ R) (g : Fin r → Nat) (G : Fin R → Nat)
    (eq : ∀ i : Fin r, G (Fin.castLE hr i) = g i)
    (big : ∀ j : Fin R, r ≤ j.val → G j > N) :
    (∀ q, extBetti r g q ≤ extBetti R G q) ∧
    (∀ q, q ≤ N → extBetti R G q = extBetti r g q) ∧
    (∀ p, polyBetti r g p ≤ polyBetti R G p) ∧
    (∀ p, p ≤ N+1 → polyBetti R G p = polyBetti r g p) := by
  induction R, hr using Nat.le_induction with
  | base =>
    have : G = g := funext fun i => eq i
    simp [this]
  | succ R h ih =>
    specialize ih (fun i => G i.castSucc) (fun i => eq i) (fun j hj => big j.castSucc hj)
    have b := big ⟨R, Nat.lt_succ_self _⟩ h
    refine ⟨fun q => ?_, fun q hq => ?_, fun p => ?_, fun p hp => ?_⟩
    · rw [extBetti]
      exact le_trans (ih.1 q) (Nat.le_add_right _ _)
    · rw [extBetti, if_neg (by omega), add_zero]
      exact ih.2.1 q hq
    · rw [polyBetti, step]
      exact le_trans (ih.2.2.1 p) (Nat.le_add_right _ _)
    · rw [polyBetti, step, if_neg (by omega), add_zero]
      exact ih.2.2.2 p hp

end OMA.Aux_mo_477709
open OMA.Aux_mo_477709

theorem OMA.solution : type_of% @OMA.S_mo_477709.main := by
  refine ⟨fun _ c => square c, fun _ c a S => hom c a S, ?_, fun _ g w => convEq g w,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro r c hc a S h
    have H := (hom c a S).2 h
    rw [bkAdd, hc] at H
    have z : borelHomotopy (bkZero (r := r)) a S = 0 := by
      unfold borelHomotopy
      split <;> simp [bkZero]
    simpa [z] using H
  · intro r R N hr g G eq big
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, stable hr g G eq big⟩
    · intro S T h
      funext i
      simpa [inclExt] using congrFun h (Fin.castLE hr i)
    · intro S
      rw [extDeg, extDeg, sn, sn]
      apply extendSum hr
      · intro i
        simp [inclExt, Fin.castLE, eq]
      · intro j hj
        simp [inclExt, Nat.not_lt.mpr hj]
    · intro T ht
      rw [extDeg, sn] at ht
      refine ⟨fun i => T (Fin.castLE hr i), ?_⟩
      funext j
      unfold inclExt
      split
      · rfl
      · rename_i h
        have b := big j (le_of_not_gt h)
        have u := le_trans (Finset.single_le_sum (f := fun i => if T i then G i else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) ht
        cases e : T j <;> simp [e] at *
        omega
    · intro a b h
      funext i
      simpa [inclPoly] using congrFun h (Fin.castLE hr i)
    · intro a
      rw [polyDeg, polyDeg, sn, sn]
      apply extendSum hr
      · intro i
        simp [inclPoly, Fin.castLE, eq]
      · intro j hj
        simp [inclPoly, Nat.not_lt.mpr hj]
    · intro a ha
      rw [polyDeg, sn] at ha
      refine ⟨fun i => a (Fin.castLE hr i), ?_⟩
      funext j
      unfold inclPoly
      split
      · rfl
      · rename_i h
        have b := big j (le_of_not_gt h)
        have u := le_trans (Finset.single_le_sum (f := fun i => a i * (G i + 1))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) ha
        by_contra v
        have := Nat.mul_le_mul_right (G j + 1) (show 1 ≤ a j by omega)
        omega
  · intro r R N hr hn
    have h := stable (N := N) hr (unitaryDeg r) (unitaryDeg R) (fun _ => rfl)
      (by intros; unfold unitaryDeg; omega)
    exact ⟨h.2.1, h.2.2.2⟩
  · intro r R N hr hn
    have h := stable (N := N) hr (symplecticDeg r) (symplecticDeg R) (fun _ => rfl)
      (by intros; unfold symplecticDeg; omega)
    exact ⟨h.2.1, h.2.2.2⟩
  · intro r R N hr m M eq big
    have h := stable (N := N) hr (emDeg r m) (emDeg R M)
      (by intro i; simp [emDeg, Fin.castLE, eq]) big
    exact ⟨h.2.1, h.2.2.2⟩
  · norm_num [extBetti, polyBetti, unitaryDeg, symplecticDeg, polyBettiStep]
