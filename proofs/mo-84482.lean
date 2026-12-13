import OMAStatements.S_mo_84482
import Mathlib

-- Problem: mo-84482
-- Upstream: https://mathoverflow.net/questions/84482
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_84482
open OMA.S_mo_84482

lemma lower (l : List Nat) : 1 ≤ extBetti l 0 ∧ ∀ d ∈ l, 1 ≤ extBetti l d := by
  induction l with
  | nil => simp [extBetti]
  | cons a l ih =>
    constructor
    · rw [extBetti]
      exact le_add_right ih.1
    intro d hd
    rw [extBetti]
    rcases List.mem_cons.mp hd with rfl | h
    · simp only [le_refl, if_true, Nat.sub_self]
      exact le_add_left ih.1
    exact le_add_right (ih.2 d h)

lemma rank (n : Nat) (l : List Nat) (hn : n ≥ 1)
    (ho : ∀ d ∈ l, d % 2 = 1) (h : ∀ k, extBetti l k = sphereBetti n k) :
    n % 2 = 1 ∧ l.length = 1 ∧ l = [n] := by
  have he : ∀ d ∈ l, d = n := by
    intro d hd
    have hp := (lower l).2 d hd
    rw [h, sphereBetti] at hp
    have := ho d hd
    split_ifs at hp <;> omega
  specialize h n
  simp [sphereBetti, show n ≠ 0 by omega] at h
  cases l with
  | nil => simp [extBetti, show n ≠ 0 by omega] at h
  | cons a l =>
    obtain rfl := he a (by simp)
    refine ⟨ho a (by simp), ?_⟩
    cases l with
    | nil => exact ⟨rfl, rfl⟩
    | cons b l =>
      have hp := (lower (b :: l)).2 a (by rw [← he b (by simp)]; simp)
      have hz := (lower (b :: l)).1
      rw [extBetti, if_pos le_rfl, Nat.sub_self] at h
      omega

lemma rootsPair (l : List Rat) (h : IsReducedRootSystem1D l)
    (a b : Rat) (ha : a ∈ l) (hb : b ∈ l) : b = a ∨ b = -a := by
  obtain ⟨m, hm⟩ := h.2.2.2.1 a ha b hb
  obtain ⟨n, hn⟩ := h.2.2.2.1 b hb a ha
  have hp : m * n = 4 := by
    have hx : (m : Rat) * n = 4 := by
      apply mul_right_cancel₀ (h.2.1 a ha)
      linear_combination - (n : Rat) * hm - 2 * hn
    exact_mod_cast hx
  have bound : |m| ≤ 4 := by
    have hl : 1 ≤ |n| := by
      have : n ≠ 0 := by intro e; simp [e] at hp
      exact Int.add_one_le_of_lt (abs_pos.mpr this)
    calc
      _ ≤ |m| * |n| := le_mul_of_one_le_right (abs_nonneg _) hl
      _ = 4 := by rw [← abs_mul, hp]; decide
  have h₁ := h.2.2.2.2 a ha
  have h₂ := h.2.2.2.2 b hb
  have h₃ := h.2.2.2.2 (-a) (h.2.2.1 a ha)
  have h₄ := h.2.2.2.2 (-b) (h.2.2.1 b hb)
  obtain ⟨lo, hi⟩ := abs_le.mp bound
  interval_cases m <;> norm_num at hm hp <;> first
    | omega
    | left; linarith
    | right; linarith
    | (exfalso; apply h₁; rw [show 2 * a = b by linarith]; exact hb)
    | (exfalso; apply h₂; rw [show 2 * b = a by linarith]; exact ha)
    | (exfalso; apply h₃; rw [show 2 * -a = b by linarith]; exact hb)
    | (exfalso; apply h₄; rw [show 2 * -b = a by linarith]; exact ha)

lemma roots (l : List Rat) (h : IsReducedRootSystem1D l) :
    l.length = 0 ∨ l.length = 2 := by
  cases l with
  | nil => exact .inl rfl
  | cons a l =>
    right
    have ha : a ∈ a :: l := by simp
    have ne : a ≠ -a := fun e => h.2.1 a ha (by linarith)
    have he : (a :: l).toFinset = {a, -a} := by
      ext b
      simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨rootsPair _ h a b ha, by rintro (rfl | rfl); exact ha; exact h.2.2.1 a ha⟩
    rw [← List.toFinset_card_of_nodup h.1, he, Finset.card_pair ne]

lemma mul (x y : Quat) (hx : onS3 x) (hy : onS3 y) : onS3 (qMul x y) := by
  change qNormSq _ = 1
  calc
    _ = qNormSq x * qNormSq y := by unfold qNormSq qMul; dsimp; ring
    _ = 1 := by rw [show qNormSq x = 1 from hx, show qNormSq y = 1 from hy, one_mul]

lemma conj (x : Quat) (hx : onS3 x) : onS3 (qConj x) := by
  simpa [onS3, qNormSq, qConj] using hx

lemma assoc (x y z : Quat) : qMul (qMul x y) z = qMul x (qMul y z) := by
  simp only [qMul, Quat.mk.injEq]
  constructor <;> first | ring1 | (repeat' apply And.intro) <;> ring

lemma one (x : Quat) : qMul qOne x = x ∧ qMul x qOne = x := by
  simp [qMul, qOne]

lemma inv (x : Quat) (hx : onS3 x) :
    qMul x (qConj x) = qOne ∧ qMul (qConj x) x = qOne := by
  unfold onS3 qNormSq at hx
  simp [qMul, qConj, qOne]
  repeat' apply And.intro
  all_goals linarith

lemma ti : inMaxTorus qI := by norm_num [inMaxTorus, onS3, qNormSq, qI]
lemma uj : onS3 qJ := by norm_num [onS3, qNormSq, qJ]

lemma adUnit {u t : Quat} (hu : onS3 u) (ht : onS3 t) : onS3 (qAd u t) :=
  mul _ _ (mul _ _ hu ht) (conj _ hu)

lemma coord (u : Quat) : (qAd u qI).a = 0 := by
  simp [qAd, qMul, qI, qConj]
  ring

lemma formula (u t : Quat) (hu : onS3 u) (ht : inMaxTorus t) :
    qAd u t = ⟨t.a, t.b * (hopfMap u).1, t.b * (hopfMap u).2.1,
      t.b * (hopfMap u).2.2⟩ := by
  unfold onS3 qNormSq at hu
  simp [hopfMap, qAd, qMul, qConj, qI, ht.2.1, ht.2.2]
  repeat' apply And.intro
  · linear_combination t.a * hu
  all_goals ring

lemma fiber (u v : Quat) (hu : onS3 u) (hv : onS3 v) :
    hopfMap u = hopfMap v ↔ inMaxTorus (qMul (qConj u) v) := by
  have he : hopfMap u = hopfMap v ↔ qAd u qI = qAd v qI := by
    have hz := coord u
    have hw := coord v
    unfold hopfMap
    generalize qAd u qI = x at *
    generalize qAd v qI = y at *
    cases x; cases y
    simp_all only [Prod.mk.injEq, Quat.mk.injEq, true_and]
  rw [he]
  let w := qMul (qConj u) v
  have eq : qAd u qI = qAd v qI ↔ qMul qI w = qMul w qI := by
    constructor
    · intro e
      have hh := congrArg (fun z => qMul (qConj u) (qMul z v)) e
      dsimp only [qAd] at hh
      simp only [← assoc, (inv u hu).2, (one _).1] at hh
      rw [assoc _ (qConj v) v, (inv v hv).2, (one _).2] at hh
      rw [assoc qI] at hh
      exact hh
    · intro e
      have hh := congrArg (fun z => qMul u (qMul z (qConj v))) e
      dsimp only [w] at hh
      simp only [assoc, (inv v hv).1, (one _).2] at hh
      rw [← assoc u (qConj u), (inv u hu).1, (one _).1] at hh
      simpa only [qAd, assoc] using hh
  rw [eq]
  change _ ↔ inMaxTorus w
  have hw : onS3 w := mul _ _ (conj _ hu) hv
  simp [inMaxTorus, hw, qMul, qI]
  constructor
  · rintro ⟨h, k⟩
    constructor <;> linarith
  · rintro ⟨h, k⟩
    simp [h, k]

lemma image (u : Quat) (hu : onS3 u) : onS2 (hopfMap u) := by
  have h := adUnit hu ti.1
  unfold onS3 qNormSq at h
  simpa [coord, onS2, hopfMap] using h

lemma transfer (u v : Quat) (hu : onS3 u) (hv : onS3 v)
    (e : hopfMap u = hopfMap v ∨ hopfMap u = s2Neg (hopfMap v))
    (t : Quat) (ht : inMaxTorus t) : ∃ s, inMaxTorus s ∧ qAd u t = qAd v s := by
  rw [formula u t hu ht]
  rcases e with e | e
  · exact ⟨t, ht, by rw [formula v t hv ht, e]⟩
  have hc : inMaxTorus (qConj t) :=
    ⟨conj _ ht.1, by simp [qConj, ht.2.1], by simp [qConj, ht.2.2]⟩
  exact ⟨_, hc, by rw [formula v _ hv hc, e]; simp [qConj, s2Neg]⟩

lemma signs (u v : Quat) (hv : onS3 v) (t : Quat) (ht : inMaxTorus t)
    (e : qAd u qI = qAd v t) :
    hopfMap u = hopfMap v ∨ hopfMap u = s2Neg (hopfMap v) := by
  rw [formula v t hv ht] at e
  have ha : t.a = 0 := by rw [← coord u, e]
  have hb := ht.1
  simp [onS3, qNormSq, ha, ht.2.1, ht.2.2] at hb
  have h : t.b = 1 ∨ t.b = -1 := by
    exact mul_eq_zero.mp (show (t.b - 1) * (t.b - -1) = 0 by linarith) |>.imp
      sub_eq_zero.mp sub_eq_zero.mp
  change ((qAd u qI).b, (qAd u qI).c, (qAd u qI).d) = _ ∨
    ((qAd u qI).b, (qAd u qI).c, (qAd u qI).d) = _
  rcases h with h | h <;> simp [e, h, s2Neg]

lemma normal (u : Quat) (hu : onS3 u) :
    (∀ t, inMaxTorus t → inMaxTorus (qAd u t)) ↔
      (inMaxTorus u ∨ inMaxTorus (qMul (qConj qJ) u)) := by
  have ho : onS3 qOne := by norm_num [onS3, qOne, qNormSq]
  have idad (t : Quat) : qAd qOne t = t := by simp [qAd, qOne, qConj, qMul]
  have hj : hopfMap qJ = s2Neg (hopfMap qOne) := by
    norm_num [hopfMap, qAd, qJ, qI, qOne, qConj, qMul, s2Neg]
  have f := fiber qOne u ho hu
  rw [show qConj qOne = qOne by simp [qConj, qOne], (one u).1] at f
  rw [← f, ← fiber qJ u uj hu, hj, eq_comm (a := hopfMap qOne),
    eq_comm (a := s2Neg (hopfMap qOne))]
  constructor
  · intro h
    exact signs u qOne ho _ (h _ ti) (idad _).symm
  intro e t ht
  obtain ⟨s, hs, he⟩ := transfer u qOne hu ho e t ht
  rwa [he, idad]

end OMA.Aux_mo_84482

open OMA.S_mo_84482 OMA.Aux_mo_84482

theorem OMA.solution : type_of% @OMA.S_mo_84482.main := by
  refine ⟨rank, roots, ?_, ?_, ?_, ?_, ?_, ?_, ⟨image, fiber⟩, normal, ?_, ?_⟩
  · simp [IsReducedRootSystem1D]
  · norm_num [IsReducedRootSystem1D]
    repeat' apply And.intro
    all_goals first | (use 2; norm_num; done) | (use -2; norm_num)
  · intro n l r hn ho h hr he
    have := (rank n l hn ho h).2.1
    have := roots r hr
    omega
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, (0, 1), ?_, ?_⟩
    · norm_num [onS1, cOne]
    · intro x y hx hy
      unfold onS1 at *
      simp only [cMul]
      linear_combination (y.1 * y.1 + y.2 * y.2) * hx + hy
    · intro x hx
      simpa [onS1, cConj] using hx
    · intros
      simp only [cMul, Prod.mk.injEq]
      constructor <;> ring
    · simp [cMul, cOne]
    · intro x hx
      unfold onS1 at hx
      simp [cMul, cConj, cOne]
      repeat' apply And.intro
      all_goals linarith
    · intros
      simp only [cMul, Prod.mk.injEq]
      constructor <;> ring
    · norm_num [onS1]
    · norm_num [cOne]
  · refine ⟨?_, ti.1, uj, mul, conj, assoc, one, inv, ?_⟩
    · norm_num [onS3, qNormSq, qOne]
    · norm_num [qMul, qI, qJ]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp [onS1, inMaxTorus, onS3, qNormSq, embedS1]
    · simp [embedS1, cMul, qMul]
    · intro q h
      refine ⟨(q.a, q.b), ?_, ?_⟩
      · simpa [onS1, onS3, qNormSq, h.2.1, h.2.2] using h.1
      · cases q; simp only [embedS1, Quat.mk.injEq]; exact ⟨trivial, trivial, h.2.1.symm, h.2.2.symm⟩
    · intro q hq
      constructor
      · intro h
        have he := h _ ti
        simp [qMul, qI] at he
        exact ⟨hq, by linarith [he.2], by linarith [he.1]⟩
      · intro h t ht
        simp [qMul, h.2.1, h.2.2, ht.2.1, ht.2.2]
        constructor <;> ring
  · intro u h
    have hu := h.1.1
    obtain ⟨_, hc, hd⟩ := h.2
    simp [qMul, qConj, qJ] at hc hd
    norm_num [onS3, qNormSq, hc, hd, h.1.2.1, h.1.2.2] at hu
  · intro u v hu hv
    constructor
    · intro h
      obtain ⟨t, ht, e⟩ := (h _).mp ⟨_, ti, rfl⟩
      exact signs u v hv t ht e
    intro e q
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact transfer u v hu hv e t ht
    · rintro ⟨t, ht, rfl⟩
      apply transfer v u hv hu _ t ht
      rcases e with h | h
      · exact .inl h.symm
      · right
        rw [h]
        simp [s2Neg]
