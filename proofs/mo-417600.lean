import OMAStatements.S_mo_417600
import Mathlib

-- Problem: mo-417600
-- Upstream: https://mathoverflow.net/questions/417600
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_417600
open OMA.S_mo_417600

noncomputable def ptX (a : Pose) (s r : ℝ) := a.x + a.u * s - a.v * r
noncomputable def ptY (a : Pose) (s r : ℝ) := a.y + a.v * s + a.u * r

lemma inside {t : ℝ} (ht : 0 < t) (h : t < 1) (a : Pose) (s r : ℝ)
    (hs : (s = 0 ∧ |r| ≤ 6) ∨ (r = 0 ∧ 0 ≤ s ∧ s ≤ 4)) :
    covers (pent t) a (ptX a s r) (ptY a s r) := by
  unfold covers Pose.tr Pose.ax ptX ptY
  ring_nf
  convert (show pent t r s from by
    unfold pent
    rcases hs with ⟨rfl, hr⟩ | ⟨rfl, hs, hu⟩
    · exact ⟨by linarith, Or.inl (by nlinarith [mul_le_mul_of_nonneg_left hr ht.le])⟩
    · rw [abs_zero]
      exact ⟨by linarith, Or.inr (by nlinarith)⟩) using 1 <;>
    first | linear_combination r * a.unit | linear_combination s * a.unit

lemma norm (a : Pose) (x y : ℝ) :
    a.ax x y ^ 2 + a.tr x y ^ 2 = (x-a.x)^2 + (y-a.y)^2 := by
  unfold Pose.ax Pose.tr
  linear_combination ((x-a.x)^2 + (y-a.y)^2) * a.unit

def close (a b : Pose) := (a.x-b.x)^2 + (a.y-b.y)^2 < (12/5 : ℝ)^2

lemma small {a b : Pose} (hc : close a b) :
    |b.ax a.x a.y| < 12/5 ∧ |b.tr a.x a.y| < 12/5 := by
  unfold close at hc
  rw [← norm] at hc
  constructor <;> apply abs_lt.mpr <;> constructor <;>
    nlinarith [sq_nonneg (b.ax a.x a.y), sq_nonneg (b.tr a.x a.y)]

noncomputable def dot (a b : Pose) := b.u*a.u + b.v*a.v
noncomputable def det (a b : Pose) := b.v*a.u - b.u*a.v

lemma reach {a b : Pose} (hc : close a b) {s r : ℝ}
    (hs : (s = 0 ∧ |r| ≤ 7/2) ∨ (r = 0 ∧ 0 ≤ s ∧ s ≤ 7/2)) :
    |b.tr (ptX a s r) (ptY a s r)| ≤ 6 := by
  have hu : dot a b ^ 2 + det a b ^ 2 = 1 := by
    unfold dot det
    linear_combination (b.u^2+b.v^2)*a.unit + b.unit
  have he : b.tr (ptX a s r) (ptY a s r) =
      b.tr a.x a.y + (dot a b*r - det a b*s) := by
    unfold Pose.tr ptX ptY dot det
    ring
  rw [he]
  apply (abs_add_le ..).trans
  have hd : |dot a b| ≤ 1 := abs_le.mpr (by constructor <;> nlinarith [sq_nonneg (det a b)])
  have hk : |det a b| ≤ 1 := abs_le.mpr (by constructor <;> nlinarith [sq_nonneg (dot a b)])
  rcases hs with ⟨rfl, hr⟩ | ⟨rfl, hs, hu'⟩
  · rw [mul_zero, sub_zero, abs_mul]
    nlinarith [(small hc).2, abs_nonneg r]
  · rw [mul_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg hs]
    nlinarith [(small hc).2]

lemma separated {a b : Pose} {t : ℝ} (ht : 0 < t) (h : t < 1)
    (hc : close a b) (hd : 0 ≤ dot a b)
    (hn : ∀ X Y, covers (pent t) a X Y → ¬ covers (pent t) b X Y) :
    7/2 * |det a b| < b.ax a.x a.y := by
  have avoid (s r : ℝ)
      (hs : (s = 0 ∧ |r| ≤ 7/2) ∨ (r = 0 ∧ 0 ≤ s ∧ s ≤ 7/2)) :
      b.ax a.x a.y + dot a b*s + det a b*r ≠ 0 := by
    intro he
    have hz : b.ax (ptX a s r) (ptY a s r) = 0 := by
      unfold Pose.ax ptX ptY
      unfold Pose.ax dot det at he
      linear_combination he
    apply hn _ _ (inside ht h a s r (by
      rcases hs with ⟨e, l⟩ | ⟨e, l, u⟩
      · exact Or.inl ⟨e, by linarith⟩
      · exact Or.inr ⟨e, l, by linarith⟩))
    unfold covers pent
    rw [hz]
    exact ⟨by linarith, Or.inl (by
      nlinarith [mul_le_mul_of_nonneg_left (reach hc hs) ht.le])⟩
  have hnz : b.ax a.x a.y ≠ 0 := by
    simpa using avoid 0 0 (Or.inl ⟨rfl, by norm_num⟩)
  have hl : 7/2 * |det a b| < |b.ax a.x a.y| := by
    by_contra! hh
    have hk : det a b ≠ 0 := by
      intro e
      rw [e, abs_zero] at hh
      linarith [abs_pos.mpr hnz]
    apply avoid 0 (-b.ax a.x a.y / det a b) (Or.inl ⟨rfl, by
      rw [abs_div, abs_neg]
      exact (div_le_iff₀ (abs_pos.mpr hk)).mpr hh⟩)
    field_simp
    ring
  rcases hnz.lt_or_gt with he | he
  · rw [abs_of_neg he] at hl
    have hu : dot a b ^ 2 + det a b ^ 2 = 1 := by
      unfold dot det
      linear_combination (b.u^2+b.v^2)*a.unit + b.unit
    have hk : |det a b| < 7/10 := by linarith [(abs_lt.mp (small hc).1).1]
    have hp : 7/10 < dot a b := by
      nlinarith [sq_abs (det a b), abs_nonneg (det a b)]
    have hp' : 0 < dot a b := by linarith
    apply False.elim
    apply avoid (-b.ax a.x a.y / dot a b) 0 (Or.inr ⟨rfl,
      div_nonneg (by linarith) hd, (div_le_iff₀ hp').mpr (by
        linarith [(abs_lt.mp (small hc).1).1])⟩)
    field_simp
    ring
  · rwa [abs_of_pos he] at hl

lemma collision {a b : Pose} {t : ℝ} (ht : 0 < t) (h : t < 1)
    (hc : close a b) (hd : 0 ≤ dot a b)
    (hn : ∀ X Y, covers (pent t) a X Y → ¬ covers (pent t) b X Y) : False := by
  have hc' : close b a := by
    unfold close at *
    rwa [sub_sq_comm b.x, sub_sq_comm b.y]
  have h1 := separated ht h hc hd hn
  have h2 := separated ht h hc' (by unfold dot at *; linarith)
    (fun X Y hb ha => hn X Y ha hb)
  have eq : b.ax a.x a.y + dot a b * a.ax b.x b.y =
      -(det a b * a.tr b.x b.y) := by
    unfold Pose.ax Pose.tr dot det
    linear_combination (b.u*(b.x-a.x)+b.v*(b.y-a.y))*a.unit
  have hh : -(det a b * a.tr b.x b.y) ≤ 7/2 * |det a b| := by
    apply (neg_le_abs _).trans
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [(small hc').2]) (abs_nonneg _)
  linarith [mul_nonneg hd (show 0 ≤ a.ax b.x b.y by linarith [abs_nonneg (det b a)])]

lemma sameSign {x y : ℝ} (h : decide (0 ≤ x) = decide (0 ≤ y)) : 0 ≤ y*x := by
  by_cases hx : 0 ≤ x
  · have hy : 0 ≤ y := by simpa [hx] using h.symm
    exact mul_nonneg hy hx
  · have hy : ¬ 0 ≤ y := by simpa [hx] using h.symm
    exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hy) (le_of_not_ge hx)

lemma near {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : ⌊3*x/5⌋₊ = ⌊3*y/5⌋₊) : (x-y)^2 < (5/3 : ℝ)^2 := by
  have p := Nat.floor_le (show 0 ≤ 3*x/5 by positivity)
  have q := Nat.lt_floor_add_one (3*x/5)
  rw [he] at p q
  have r := Nat.floor_le (show 0 ≤ 3*y/5 by positivity)
  have s := Nat.lt_floor_add_one (3*y/5)
  nlinarith [show 0 < (5/3-(x-y))*(5/3+(x-y)) by
    exact mul_pos (by linarith) (by linarith)]

lemma count {t : ℝ} (ht : 0 < t) (h : t < 1)
    (I : Type) [Fintype I] (f : I → Pose) (n : ℕ)
    (hf : fits (pent t) n f) : Fintype.card I ≤ 2 * n ^ 2 := by
  cases isEmpty_or_nonempty I with
  | inl he => simp
  | inr he =>
    obtain ⟨i⟩ := he
    have hn : 8 ≤ n := by
      have p := hf.1 i _ _ (inside ht h (f i) 0 6 (Or.inl ⟨rfl, by norm_num⟩))
      have q := hf.1 i _ _ (inside ht h (f i) 0 (-6) (Or.inl ⟨rfl, by norm_num⟩))
      unfold ptX ptY at p q
      suffices hh : (8 : ℝ) ≤ n by exact_mod_cast hh
      by_contra! hh
      have aux (z : ℝ) (hz : -8 < 12*z) (hz' : 12*z < 8) : z^2 < 4/9 := by
        nlinarith [mul_pos (sub_pos.mpr hz') (sub_pos.mpr hz)]
      linarith [aux (f i).u (by linarith) (by linarith),
        aux (f i).v (by linarith) (by linarith), (f i).unit]
    let m := (3*n+4)/5
    have hm : 10*m ≤ 7*n := by unfold m; omega
    have bound (x : ℝ) (hx : x < n) : ⌊3*x/5⌋₊ < m := by
      have hmn : 3*n ≤ 5*m := by unfold m; omega
      have hh : (3:ℝ)*n ≤ 5*m := by exact_mod_cast hmn
      apply (Nat.floor_lt' (by omega : m ≠ 0)).mpr
      linarith
    have box (j : I) := hf.1 j (f j).x (f j).y (by
      simpa [ptX, ptY] using inside ht h (f j) 0 0 (Or.inl ⟨rfl, by norm_num⟩))
    let g : I → Fin m × Fin m × Bool × Bool := fun j =>
      (⟨_, bound _ (box j).2.1⟩, ⟨_, bound _ (box j).2.2.2⟩,
       decide (0 ≤ (f j).u), decide (0 ≤ (f j).v))
    have hg : Function.Injective g := by
      intro j k e
      simp only [g, Prod.mk.injEq, Fin.mk.injEq] at e
      by_contra hj
      apply collision ht h _ _ (hf.2 j k hj)
      · unfold close
        linarith [near (box j).1 (box k).1 e.1,
          near (box j).2.2.1 (box k).2.2.1 e.2.1]
      · exact add_nonneg (sameSign e.2.2.1) (sameSign e.2.2.2)
    apply (Fintype.card_le_of_injective g hg).trans
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul hm hm]

lemma grid (P : ℝ → ℝ → Prop) (area : ℝ) (B : ℕ) (hb : 0 < B)
    (hp : ∀ x y, P x y → |x| < B ∧ |y| < B) :
    rate P area (area / (2 * (B : ℝ))^2) := by
  intro M
  let k := M+1
  let c (i : Fin k) : ℝ := 2*B*i.val+B
  let f : Fin k × Fin k → Pose := fun i => ⟨c i.1, c i.2, 0, 1, by norm_num⟩
  have hb' : (0 : ℝ) < B := by exact_mod_cast hb
  have loc (i : Fin k × Fin k) (X Y : ℝ) (h : covers P (f i) X Y) :
      |X-c i.1| < B ∧ |Y-c i.2| < B := by
    rw [abs_sub_comm X]
    simpa [f, Pose.tr, Pose.ax] using hp _ _ h
  have range' (i : Fin k) (X : ℝ) (h : |X-c i| < B) :
      0 ≤ X ∧ X < ((2*B*k : ℕ) : ℝ) := by
    unfold c at h
    rw [abs_lt] at h
    push_cast
    have hi : (i.val : ℝ)+1 ≤ k := by exact_mod_cast i.isLt
    constructor <;> nlinarith [show (0:ℝ) ≤ i.val by positivity]
  have unique (i j : Fin k) (X : ℝ) (hi : |X-c i| < B) (hj : |X-c j| < B) : i = j := by
    unfold c at hi hj
    rw [abs_lt] at hi hj
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hl | hl | hl
    · have h : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast hl
      nlinarith
    · exact hl
    · have h : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast hl
      nlinarith
  refine ⟨2*B*k, lt_of_lt_of_le (Nat.lt_succ_self M)
    (Nat.le_mul_of_pos_left k (by omega)), Fin k × Fin k, inferInstance, f, ⟨?_, ?_⟩, ?_⟩
  · intro i X Y h
    obtain ⟨hx,hy⟩ := loc i X Y h
    exact ⟨(range' _ X hx).1, (range' _ X hx).2, range' _ Y hy⟩
  · intro i j hij X Y h g
    exact hij (Prod.ext (unique _ _ X (loc i X Y h).1 (loc j X Y g).1)
      (unique _ _ Y (loc i X Y h).2 (loc j X Y g).2))
  · simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    apply le_of_eq
    field_simp

lemma lower {t : ℝ} (ht : 0 < t) (h : t < 1) :
    rate (pent t) (16*t) (t/64) := by
  rw [show t/64 = 16*t / (2 * ((16:ℕ):ℝ))^2 by norm_num; ring]
  apply grid _ _ 16 (by decide)
  intro x y hp
  norm_num
  obtain ⟨hy, h1 | h1⟩ := hp
  · have hx : |x| < 8 := by
      nlinarith [mul_pos (show 0 < 8-t by linarith) hy]
    exact ⟨by linarith, abs_lt.mpr ⟨by linarith, by
      nlinarith [mul_nonneg ht.le (abs_nonneg x)]⟩⟩
  · have hu : y+t/4 < 8 := by
      nlinarith [mul_nonneg (show 0 ≤ 8-t by linarith) (abs_nonneg x)]
    exact ⟨by nlinarith [mul_pos ht hy, abs_nonneg x], abs_lt.mpr ⟨by linarith, by linarith⟩⟩

lemma upper {t : ℝ} (ht : 0 < t) (h : t < 1)
    (d : ℝ) (hd : rate (pent t) (16*t) d) : d ≤ 32*t := by
  obtain ⟨n, hn, I, inst, f, hf, he⟩ := hd 0
  have hc : (Fintype.card I : ℝ) ≤ 2*(n:ℝ)^2 := by
    exact_mod_cast count ht h I f n hf
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)^2 by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hc ht.le]

end OMA.Aux_mo_417600

open OMA.Aux_mo_417600

theorem OMA.solution : type_of% @OMA.S_mo_417600.main := by
  refine ⟨fun _ ht h => ⟨count ht h, lower ht h, upper ht h⟩, ?_, ?_⟩
  · intro ε he
    let t := min (ε/64) (1/2)
    have ht : 0 < t := by unfold t; positivity
    have hu : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    refine ⟨t, ht, hu, fun d hd => ?_⟩
    linarith [upper ht hu d hd, show t ≤ ε/64 from min_le_left _ _]
  · rintro P area ha ⟨B,hB⟩
    refine ⟨_, ?_, grid P area (B+1) (by omega) ?_⟩
    · positivity
    · intro x y hp
      push_cast
      constructor <;> linarith [(hB x y hp).1, (hB x y hp).2]
