import OMAStatements.S_mo_301160
import Mathlib

-- Problem: mo-301160
-- Upstream: https://mathoverflow.net/questions/301160
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_301160
open OMA.S_mo_301160

variable {k a b c d e g : ℕ}

lemma az (M : Mat a b) : act M 0 = 0 := by
  ext
  simp [act]

lemma asub (M : Mat a b) (x y : Vec a) :
    act M (x - y) = act M x - act M y := by
  ext
  simp [act, mul_sub, Finset.sum_sub_distrib]

lemma ssub (M : Mat a c) (N : Mat b c) (R : Mat b d) (x y : PairV a b) :
    step M N R (x - y) = step M N R x - step M N R y := by
  apply Prod.ext <;> simp [step, asub]; abel

lemma low (I : Layers k a b) (i : ℕ) (x : PairV a b) :
    Below I i (sliceAt I i x) := by
  constructor <;> intro j hj <;> simp [sliceAt, ne_of_lt hj]

lemma advance (I : Layers k a b) (i : ℕ) (x : PairV a b) (hx : Below I i x) :
    Below I (i+1) (x - sliceAt I i x) := by
  constructor
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|h
    · simp [sliceAt, hx.1 j h]
    · simp [sliceAt, h]
  · intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|h
    · simp [sliceAt, hx.2 j h]
    · simp [sliceAt, h]

lemma same (I : Layers k a b) (i : ℕ) (x y : PairV a b)
    (h : Below I (i+1) (x-y)) : sliceAt I i x = sliceAt I i y := by
  apply Prod.ext
  · funext j
    by_cases hj : (I.first j).val = i
    · have t : x.1 j - y.1 j = 0 := h.1 j (by omega)
      simp [sliceAt, hj, sub_eq_zero.mp t]
    · simp [sliceAt, hj]
  · funext j
    by_cases hj : (I.second j).val = i
    · have t : x.2 j - y.2 j = 0 := h.2 j (by omega)
      simp [sliceAt, hj, sub_eq_zero.mp t]
    · simp [sliceAt, hj]

lemma globalExact {I : Layers k a b} {J : Layers k c d} {K : Layers k e g}
    {f : PairV a b → PairV c d} {h : PairV c d → PairV e g}
    (loc : LocalData I J K f h)
    (fs : ∀ x y, f (x-y) = f x - f y)
    (hs : ∀ x y, h (x-y) = h x - h y)
    (sq : ∀ x, h (f x) = 0) (y : PairV c d) (hy : h y = 0) :
    ∃ x, f x = y := by
  have aux : ∀ i ≤ k, ∃ x, Below J i (y - f x) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨0, by simp [Below]⟩
    | succ i ih =>
      intro hi
      obtain ⟨x,hx⟩ := ih (by omega)
      let z := y - f x
      have hz : h z = 0 := by simp [z, hs, hy, sq]
      have ht := loc.2.1 _ _ (advance J i z hx)
      rw [hs] at ht
      have he := (same K i _ _ ht).symm
      rw [hz] at he
      have zero : sliceAt K i 0 = 0 := by ext <;> simp [sliceAt]
      obtain ⟨w,hw⟩ := loc.2.2 i hi z (he.trans zero)
      let v := sliceAt I i w
      have hv := advance J i (f v) (loc.1 i _ (low I i w))
      change sliceAt J i (f v) = sliceAt J i z at hw
      rw [hw] at hv
      refine ⟨x - (0 - v), ?_⟩
      simp only [fs]
      have hz' := advance J i z hx
      have fz : f 0 = 0 := by have t := fs 0 0; rw [sub_self, sub_self] at t; exact t
      rw [fz, show y - (f x - (0 - f v)) = (z - sliceAt J i z) - (f v - sliceAt J i z) by unfold z; abel]
      constructor
      · intro j hj
        exact (congrArg₂ (· - ·) (hz'.1 j hj) (hv.1 j hj)).trans (sub_zero _)
      · intro j hj
        exact (congrArg₂ (· - ·) (hz'.2 j hj) (hv.2 j hj)).trans (sub_zero _)
  obtain ⟨x,hx⟩ := aux k le_rfl
  refine ⟨x, Eq.symm (sub_eq_zero.mp ?_)⟩
  exact Prod.ext (funext fun j => hx.1 j (J.first j).isLt)
    (funext fun j => hx.2 j (J.second j).isLt)

variable {U V T S : Block}

lemma uniqueLift (A : ChainMatrix U V) (o : LocalOrientation A)
    (u v : Vec U.size) (hu : Cycle U u) (hv : Cycle U v)
    (he : Equivalent V (act A.now u) (act A.now v)) : Equivalent U u v := by
  obtain ⟨b,hb⟩ := he
  unfold OMA.S_mo_301160.Cycle at hu hv
  obtain ⟨x,hx⟩ := globalExact o.first (ssub _ _ _) (ssub _ _ _)
    (by intro x; simp [step, asub, A.left, o.before_sq, U.sq])
    (b,u-v) (by simp [step, asub, hu, hv, hb])
  exact ⟨x.2, (sub_eq_iff_eq_add'.mp (show u - v = act U.incoming x.2 from
    (congrArg Prod.snd hx).symm))⟩

lemma existsLift (A : ChainMatrix U V) (o : LocalOrientation A)
    (c : Vec V.size) (hc : Cycle V c) :
    ∃ u, Cycle U u ∧ Equivalent V (act A.now u) c := by
  unfold OMA.S_mo_301160.Cycle at hc
  obtain ⟨x,hx⟩ := globalExact o.second (ssub _ _ _) (ssub _ _ _)
    (by intro x; simp [step, asub, A.right, V.sq, o.after_sq])
    (c,0) (by simp [step, az, hc])
  exact ⟨x.2, congrArg Prod.snd hx, x.1,
    sub_eq_iff_eq_add.mp (show act A.now x.2 - act V.incoming x.1 = c from
      congrArg Prod.fst hx)⟩

lemma sound (A : Mat U.size V.size) (c : Vec V.size) (k : ℕ) (u : Vec U.size)
    (h : search U V A c k = some u) : Cycle U u ∧ Equivalent V (act A u) c := by
  induction k with
  | zero => simp [search] at h
  | succ k ih =>
    rw [search] at h
    cases ht : search U V A c k with
    | some v =>
      rw [ht] at h
      exact ih (ht.trans h)
    | none =>
      rw [ht] at h
      change trial U V A c k = some u at h
      unfold trial at h
      split at h
      · contradiction
      · rename_i v b _
        split at h
        · rename_i hgood
          cases h
          exact ⟨hgood.1,b,hgood.2⟩
        · contradiction

lemma eventual (A : Mat U.size V.size) (c : Vec V.size) (u : Vec U.size)
    (hu : Cycle U u) (he : Equivalent V (act A u) c) :
    ∃ k, ∀ j ≥ k, ∃ v, search U V A c j = some v := by
  obtain ⟨b,hb⟩ := he
  let n := Encodable.encode (u,b)
  have ht : trial U V A c n = some u := by
    unfold OMA.S_mo_301160.Cycle at hu
    simp [trial, n, Encodable.encodek, hu, hb]
  refine ⟨n+1, ?_⟩
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    rw [search, ht]
    cases search U V A c n <;> simp
  | succ j _ ih =>
    obtain ⟨v,hv⟩ := ih
    exact ⟨v, by rw [search, hv]; rfl⟩

lemma mapCycle (A : ChainMatrix U V) {u : Vec U.size} (hu : Cycle U u) :
    Cycle V (act A.now u) := by
  unfold OMA.S_mo_301160.Cycle at *
  rw [A.right, hu, az]

lemma mapEq (A : ChainMatrix U V) {u v : Vec U.size} (he : Equivalent U u v) :
    Equivalent V (act A.now u) (act A.now v) := by
  obtain ⟨b,hb⟩ := he
  refine ⟨act A.prev b, ?_⟩
  rw [← A.left, ← sub_eq_iff_eq_add', ← asub, hb, add_sub_cancel_left]

end OMA.Aux_mo_301160

open OMA.S_mo_301160 OMA.Aux_mo_301160

theorem OMA.solution : type_of% @OMA.S_mo_301160.main := by
  intro U V T S A P D o c hc
  refine ⟨?_, ?_, uniqueLift A o⟩
  · obtain ⟨u,hu,he⟩ := existsLift A o c hc
    obtain ⟨k,hk⟩ := eventual A.now c u hu he
    refine ⟨k, fun j hj => ?_⟩
    obtain ⟨v,hv⟩ := hk j hj
    exact ⟨_, by unfold run; rw [hv]; rfl⟩
  · intro k d hd
    obtain ⟨u,hs,rfl⟩ := Option.map_eq_some_iff.mp hd
    obtain ⟨hu,he⟩ := sound A.now c k u hs
    refine ⟨mapCycle D (mapCycle P hu), ⟨u,hu,he,rfl⟩, ?_⟩
    intro c' v hc' hv he'
    apply mapEq D
    apply mapEq P
    apply uniqueLift A o u v hu hv
    obtain ⟨b,hb⟩ := he
    obtain ⟨b',hb'⟩ := hc'
    obtain ⟨a,ha⟩ := he'
    refine ⟨b-b'-a, ?_⟩
    rw [hb, ha, hb', asub, asub]
    abel
