import OMAStatements.S_mo_471894
import Mathlib

-- Problem: mo-471894
-- Upstream: https://mathoverflow.net/questions/471894
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_471894
open OMA.S_mo_471894

def r (a : Q) : ℚ := a.num / (a.den : ℚ)

lemma pos (a : Q) : (0 : ℚ) < a.den := by exact_mod_cast a.den_pos

lemma le (a b : Q) : qLe a b ↔ r a ≤ r b := by
  unfold r qLe
  rw [div_le_div_iff₀ (pos a) (pos b)]
  norm_cast

lemma lt (a b : Q) : qLt a b ↔ r a < r b := by
  unfold r qLt
  rw [div_lt_div_iff₀ (pos a) (pos b)]
  norm_cast

lemma eqv (a b : Q) : qEq a b ↔ r a = r b := by
  unfold r qEq
  rw [div_eq_div_iff (pos a).ne' (pos b).ne']
  norm_cast

lemma add (a b : Q) : r (qAdd a b) = r a + r b := by
  simp only [r, qAdd, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  rw [div_add_div _ _ (pos a).ne' (pos b).ne']
  ring

lemma mul (a b : Q) : r (qMul a b) = r a * r b := by
  simp [r, qMul, div_mul_div_comm]

lemma neg (a : Q) : r (qNeg a) = -r a := by simp [r, qNeg, neg_div]

lemma sub (a b : Q) : r (qSub a b) = r a - r b := by
  rw [qSub, add, neg, sub_eq_add_neg]

lemma num (n : ℤ) : r (qOfInt n) = n := by simp [r, qOfInt]

lemma frac (n d : ℕ) (h : d > 0) : r (qOfNatPair n d h) = n / (d : ℚ) := by
  simp [r, qOfNatPair]

lemma dist (p q : QPt) : r (dist2 p q) =
    (r p.1 - r q.1)^2 + (r p.2 - r q.2)^2 := by
  simp only [dist2, add, mul, sub, sq]

lemma blend {x y c t : ℚ} (hx : x ≤ c) (hy : y ≤ c) (ht : 0 ≤ t) (hu : t ≤ 1) :
    (1-t)*x + t*y ≤ c := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hx)]

lemma cut (S : QPt → Prop) (u v c : Q) (h : IsConvex S) :
    IsConvex (fun p => S p ∧ qLe (qAdd (qMul u p.1) (qMul v p.2)) c) := by
  intro p q hp hq t ht hu
  refine ⟨h p q hp.1 hq.1 t ht hu, ?_⟩
  have a := hp.2
  have b := hq.2
  simp [le, add, mul, sub, num] at a b ht hu ⊢
  linarith only [blend a b ht hu]

def box (l u d v : ℚ) (p : QPt) : Prop :=
  l ≤ r p.1 ∧ r p.1 ≤ u ∧ d ≤ r p.2 ∧ r p.2 ≤ v

lemma lower {x y c t : ℚ} (hx : c ≤ x) (hy : c ≤ y) (ht : 0 ≤ t) (hu : t ≤ 1) :
    c ≤ (1-t)*x + t*y := by
  linarith only [blend (neg_le_neg hx) (neg_le_neg hy) ht hu]

lemma convexBox (l u d v : ℚ) : IsConvex (box l u d v) := by
  intro p q hp hq t ht hu
  simp [le, num] at ht hu
  simp only [box, add, mul, sub, num, Int.cast_one]
  exact ⟨lower hp.1 hq.1 ht hu, blend hp.2.1 hq.2.1 ht hu,
    lower hp.2.2.1 hq.2.2.1 ht hu, blend hp.2.2.2 hq.2.2.2 ht hu⟩

lemma congrVia (A B : QPt → Prop) (T U : QPt → QPt)
    (hd : ∀ p q, r (dist2 (T p) (T q)) = r (dist2 p q))
    (hi : ∀ p, r (T (U p)).1 = r p.1 ∧ r (T (U p)).2 = r p.2)
    (hf : ∀ p, A p → B (T p)) (hb : ∀ p, B p → A (U p)) : IsCongruent A B := by
  have inv (p : QPt) : qEq (T (U p)).1 p.1 ∧ qEq (T (U p)).2 p.2 :=
    ⟨(eqv _ _).mpr (hi p).1, (eqv _ _).mpr (hi p).2⟩
  exact ⟨T, ⟨fun p q => (eqv _ _).mpr (hd p q), fun p => ⟨U p, inv p⟩⟩,
    hf, fun p hp => ⟨U p, hb p hp, inv p⟩⟩

lemma shift (x y : Q) (w h : ℚ) :
    IsCongruent (box 0 w 0 h) (box (r x) (r x + w) (r y) (r y + h)) := by
  apply congrVia _ _ (fun p => (qAdd x p.1, qAdd y p.2))
    (fun p => (qSub p.1 x, qSub p.2 y))
  · intro p q
    erw [dist, dist]
    simp [add]
  · intro p
    simp [add, sub]
  · intro p hp
    simp [box, add] at *
    exact hp
  · intro p hp
    simp only [box, sub] at *
    obtain ⟨a,b,c,d⟩ := hp
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma vert (a b : Q) (m j : ℕ) (hm : m > 0) :
    vertStrip a b m j hm =
    box (j / (m : ℚ) * r a) (j / (m : ℚ) * r a + r a / m) 0 (r b) := by
  funext p
  simp only [vertStrip, box, le, mul, frac, num, Int.cast_zero, Nat.cast_add, Nat.cast_one]
  rw [show ((j : ℚ)+1)/m*r a = j/(m : ℚ)*r a + r a/m by ring]

lemma horiz (a b : Q) (m j : ℕ) (hm : m > 0) :
    horizStrip a b m j hm =
    box 0 (r a) (j / (m : ℚ) * r b) (j / (m : ℚ) * r b + r b / m) := by
  funext p
  simp only [horizStrip, box, le, mul, frac, num, Int.cast_zero, Nat.cast_add, Nat.cast_one]
  rw [show ((j : ℚ)+1)/m*r b = j/(m : ℚ)*r b + r b/m by ring]

lemma bound {x y l u : ℚ} (a : l ≤ x) (b : x ≤ u) (c : l ≤ y) (d : y ≤ u) :
    (x-y)^2 ≤ (u-l)^2 := by
  nlinarith [mul_nonneg (show 0 ≤ u-l-(x-y) by linarith)
    (show 0 ≤ u-l+(x-y) by linarith)]

lemma boxDist {l u d v : ℚ} {p q : QPt} (hp : box l u d v p) (hq : box l u d v q) :
    r (dist2 p q) ≤ (u-l)^2 + (v-d)^2 := by
  rw [dist]
  exact add_le_add (bound hp.1 hp.2.1 hq.1 hq.2.1)
    (bound hp.2.2.1 hp.2.2.2 hq.2.2.1 hq.2.2.2)

lemma separate {A B : QPt → Prop} {p q : QPt} {d : ℚ} (hp : A p) (hq : A q)
    (big : d < r (dist2 p q)) (small : ∀ x y, B x → B y → r (dist2 x y) ≤ d) :
    ¬ IsCongruent A B := by
  rintro ⟨T, hi, hf, _⟩
  exact big.not_ge (((eqv _ _).mp (hi.1 p q)) ▸ small (T p) (T q) (hf p hp) (hf q hq) : r (dist2 p q) ≤ d)

lemma strips (a b : Q) (m : ℕ) (hm : 2 ≤ m)
    (ha : qLt (qOfInt 0) a) (hb : qLt a b) :
    IsConvex (rectRegion a b) ∧
    (∀ j, j < m → IsConvex (vertStrip a b m j (by omega)) ∧
      IsCongruent (vertStrip a b m 0 (by omega)) (vertStrip a b m j (by omega))) ∧
    (∀ j, j < m → IsConvex (horizStrip a b m j (by omega)) ∧
      IsCongruent (horizStrip a b m 0 (by omega)) (horizStrip a b m j (by omega))) ∧
    ¬ IsCongruent (vertStrip a b m 0 (by omega)) (horizStrip a b m 0 (by omega)) := by
  simp [lt, num] at ha hb
  have hm' : (1 : ℚ) < m := by exact_mod_cast (show 1 < m by omega)
  have h : 0 < m := by omega
  have rect : rectRegion a b = box 0 (r a) 0 (r b) := by
    funext p
    simp [rectRegion, box, le, num]
  simp only [rect, vert, horiz, Nat.cast_zero, zero_div, zero_mul, zero_add]
  refine ⟨convexBox _ _ _ _, ?_, ?_, ?_⟩
  · intro j _
    refine ⟨convexBox _ _ _ _, ?_⟩
    simpa [mul, frac, num] using
      shift (qMul (qOfNatPair j m h) a) (qOfInt 0) (r a / m) (r b)
  · intro j _
    refine ⟨convexBox _ _ _ _, ?_⟩
    simpa [mul, frac, num] using
      shift (qOfInt 0) (qMul (qOfNatPair j m h) b) (r a) (r b / m)
  · have hw : 0 < r a / m := by positivity
    have hv := ha.trans hb
    refine separate (p := (qOfInt 0, qOfInt 0)) (q := (qMul (qOfNatPair 1 m h) a, b))
      (d := (r a - 0)^2 + (r b / m - 0)^2) ?_ ?_ ?_ (fun _ _ => boxDist)
    · simp [box, num, hw.le, hv.le]
    · simp [box, mul, frac, hv.le, inv_mul_eq_div, hw.le]
    · erw [dist]
      simp only [num, mul, frac, Nat.cast_one, Int.cast_zero]
      have hd := div_lt_self (show 0 < (r b)^2 - (r a)^2 by nlinarith)
        (show (1 : ℚ) < (m : ℚ)^2 by nlinarith)
      rw [sub_div, ← div_pow, ← div_pow] at hd
      rw [one_div, inv_mul_eq_div]
      linarith

lemma square : IsConvex unitSquare := by
  have e : unitSquare = box (-1) 1 (-1) 1 := by
    funext p
    simp [unitSquare, box, le, num]
  rw [e]
  exact convexBox _ _ _ _

lemma halves (k : ℕ) :
    IsConvex (halfPos k) ∧ IsConvex (halfNeg k) ∧ IsCongruent (halfPos k) (halfNeg k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q hp hq t ht hu
    refine ⟨square p q hp.1 hq.1 t ht hu, ?_⟩
    have a := hp.2
    have b := hq.2
    simp [le, add, mul, sub, num] at a b ht hu ⊢
    linarith only [lower a b ht hu]
  · intro p q hp hq t ht hu
    refine ⟨square p q hp.1 hq.1 t ht hu, ?_⟩
    have a := hp.2
    have b := hq.2
    simp [le, add, mul, sub, num] at a b ht hu ⊢
    linarith only [blend a b ht hu]
  · apply congrVia _ _ (fun p => (qNeg p.1, qNeg p.2)) (fun p => (qNeg p.1, qNeg p.2))
    · intro p q
      erw [dist, dist]
      simp only [neg]
      ring
    · intro p
      simp [neg]
    all_goals
      intro p hp
      simp only [halfPos, halfNeg, unitSquare, le, num, add, mul, neg] at hp ⊢
      obtain ⟨⟨a,b,c,d⟩,e⟩ := hp
      norm_num at *
      repeat' constructor
      all_goals linarith

lemma enclosure {k : ℕ} (hk : (0 : ℚ) < k) {p : QPt} (hp : halfPos k p) :
    box (-1) 1 (-1 / (k : ℚ)) 1 p := by
  simp [halfPos, unitSquare, le, add, mul, num] at hp
  obtain ⟨⟨a,b,_,d⟩,e⟩ := hp
  exact ⟨a,b,(div_le_iff₀ hk).mpr (by linarith),d⟩

lemma distinct (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) :
    ¬ IsCongruent (halfPos i) (halfPos j) := by
  have a : (1 : ℚ) ≤ i := by exact_mod_cast hi
  have b : (i : ℚ) < j := by exact_mod_cast hij
  have c : (0 : ℚ) < i := by linarith
  have d : (0 : ℚ) < j := by linarith
  have e : 1 / (i : ℚ) ≤ 1 := (div_le_iff₀ c).mpr (by linarith)
  have f : 1 / (j : ℚ) < 1 / (i : ℚ) := one_div_lt_one_div_of_lt c b
  have g : 0 < 1 / (j : ℚ) := by positivity
  refine separate (p := (qOfInt (-1), qOfInt 1))
    (q := (qOfInt 1, qNeg (qOfNatPair 1 i hi)))
    (d := (1 - (-1) : ℚ)^2 + (1 - -1 / (j : ℚ))^2) ?_ ?_ ?_
    (fun _ _ x y => boxDist (enclosure d x) (enclosure d y))
  · norm_num [halfPos, unitSquare, le, num, add, mul]
    linarith
  · have z : (i : ℚ) * (1 / (i : ℚ)) = 1 := by field_simp
    norm_num [halfPos, unitSquare, le, num, add, mul, neg, frac, ← one_div]
    exact ⟨⟨e, by linarith⟩, z.le⟩
  · erw [dist]
    simp only [num, neg, frac, Nat.cast_one, Int.cast_neg, Int.cast_one, neg_div]
    nlinarith

end OMA.Aux_mo_471894

theorem OMA.solution : type_of% @OMA.S_mo_471894.main := by
  exact ⟨OMA.Aux_mo_471894.cut, OMA.Aux_mo_471894.strips,
    fun k _ => OMA.Aux_mo_471894.halves k, OMA.Aux_mo_471894.distinct⟩
