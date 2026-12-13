import OMAStatements.S_mo_224521
import Mathlib

-- Problem: mo-224521
-- Upstream: https://mathoverflow.net/questions/224521
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_224521
open OMA.S_mo_224521

def c (z : QComplex) : ℂ := ⟨z.re, z.im⟩

lemma add (x y) : c (qcAdd x y) = c x + c y := by
  apply Complex.ext <;> simp [c, qcAdd]

lemma mul (x y) : c (qcMul x y) = c x * c y := by
  apply Complex.ext <;> simp [c, qcMul]

lemma ns (x) : (qcNormSq x : ℝ) = ‖c x‖ ^ 2 := by
  simp [Complex.sq_norm, Complex.normSq_apply, c, qcNormSq]

lemma ds (x y) : (qcNormSq (qcSub x y) : ℝ) = ‖c x - c y‖ ^ 2 := by
  rw [ns, show c (qcSub x y) = c x - c y by apply Complex.ext <;> simp [c, qcSub]]

lemma disk {x R} (hr : (0 : ℚ) ≤ R) (hx : qcNormSq x ≤ R * R) : ‖c x‖ ≤ (R : ℝ) := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← ns, sq]
  exact_mod_cast hx

lemma small (x y) (m : ℕ) :
    qcNormSq (qcSub x y) * ((m : ℚ) * m) ≤ 1 ↔ ‖c x - c y‖ * (m : ℝ) ≤ 1 := by
  rw [← sq_le_sq₀ (show 0 ≤ ‖c x - c y‖ * (m : ℝ) by positivity) zero_le_one,
    mul_pow, ← ds, one_pow, sq]
  exact_mod_cast Iff.rfl

lemma lip (D f L) (hl : (0 : ℚ) ≤ L) :
    IsLipschitzOn D f L ↔ ∀ z w, D z → D w →
      ‖c (f z) - c (f w)‖ ≤ (L : ℝ) * ‖c z - c w‖ := by
  unfold IsLipschitzOn
  rw [and_iff_right hl]
  refine forall_congr' fun z => forall_congr' fun w => imp_congr_right fun _ =>
    imp_congr_right fun _ => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, ← ds, ← ds, sq]
  exact_mod_cast Iff.rfl

lemma fromLip (D f) (L : ℕ) (H : IsLipschitzOn D f L) :
    HasUniformModulus D f (lipModulus L) := by
  intro k z w hz hw h
  apply (small ..).mpr
  have t := (small ..).mp h
  unfold lipModulus at t
  push_cast at *
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right ((lip _ _ _ H.1).mp H z w hz hw) (by positivity)
    _ ≤ 1 := by push_cast; nlinarith [norm_nonneg (c z - c w)]

lemma shrink {x y m n} (hm : m ≤ n)
    (h : qcNormSq (qcSub x y) * (((n+1 : ℕ) : ℚ) * ((n+1 : ℕ) : ℚ)) ≤ 1) :
    ‖c x - c y‖ * ((m : ℝ) + 1) ≤ 1 := by
  have t := (small ..).mp h
  push_cast at t
  exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_succ hm :
    (m : ℝ) + 1 ≤ n + 1) (norm_nonneg _)) t

lemma prod (a b x y : ℂ) :
    ‖a*x - b*y‖ ≤ ‖a‖ * ‖x-y‖ + ‖a-b‖ * ‖y‖ := by
  rw [← norm_mul, ← norm_mul]
  exact (show a*x - b*y = a*(x-y)+(a-b)*y by ring) ▸
    (by exact norm_add_le _ _)

lemma plus (a b x y : ℂ) :
    ‖a+x - (b+y)‖ ≤ ‖a-b‖ + ‖x-y‖ := by
  rw [show a+x - (b+y) = (a-b)+(x-y) by ring]
  exact norm_add_le _ _

lemma power {z w : QComplex} {r : ℝ} (hr : 0 ≤ r) (hz : ‖c z‖ ≤ r)
    (hw : ‖c w‖ ≤ r) (n : ℕ) :
    ‖c (qcPow z n) - c (qcPow w n)‖ ≤ n * r^(n-1) * ‖c z - c w‖ := by
  have p (x : QComplex) (i : ℕ) : c (qcPow x i) = c x ^ i := by
    induction i with
    | zero => apply Complex.ext <;> simp [qcPow, qcOne, c]
    | succ i ih => rw [qcPow, mul, ih, pow_succ]
  rw [p, p]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.add_sub_cancel]
    calc
      _ ≤ _ := prod _ _ _ _
      _ ≤ r^n * ‖c z - c w‖ + (n * r^(n-1) * ‖c z - c w‖) * r := by
        rw [norm_pow]
        gcongr
      _ = _ := by
        cases n with
        | zero => simp
        | succ n => rw [Nat.add_sub_cancel, pow_succ]; push_cast; ring

lemma poly (a : ℕ → QComplex) (B : ℕ → ℚ) (R : ℚ) (N : ℕ)
    (hr : 0 ≤ R) (ha : ∀ n, n < N → 0 ≤ B n ∧ qcNormSq (a n) ≤ B n * B n) :
    IsLipschitzOn (closedDisk R) (evalPoly a N) (polyLipBound B R N) := by
  induction N with
  | zero => simp [IsLipschitzOn, evalPoly, polyLipBound, qcNormSq, qcSub]
  | succ n ih =>
    have u := ih fun i hi => ha i (by omega)
    obtain ⟨hb, he⟩ := ha n (by omega)
    have hu := u.1
    rw [polyLipBound, lip _ _ _ (by positivity)]
    intro z w hz hw
    rw [evalPoly, evalPoly, add, add, mul, mul]
    push_cast
    calc
      _ ≤ _ := plus _ _ _ _
      _ ≤ (polyLipBound B R n : ℝ) * ‖c z - c w‖ +
          (B n : ℝ) * (n * (R : ℝ)^(n-1) * ‖c z - c w‖) := by
        rw [← mul_sub, norm_mul]
        exact add_le_add ((lip _ _ _ hu).mp u z w hz hw)
          (mul_le_mul (disk hb he) (power (by positivity) (disk hr hz) (disk hr hw) n)
            (norm_nonneg _) (by positivity))
      _ = _ := by ring

lemma weaken {D f L K} (h : IsLipschitzOn D f L) (hk : L ≤ K) :
    IsLipschitzOn D f K := by
  apply (lip _ _ _ (h.1.trans hk)).mpr
  intro z w hz hw
  exact ((lip _ _ _ h.1).mp h z w hz hw).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (norm_nonneg _))

def b (n : ℕ) : ℚ := 1 / (natFact n : ℚ)

lemma fp (n : ℕ) : 0 < (natFact n : ℚ) := by
  induction n with
  | zero => simp [natFact]
  | succ n ih => rw [natFact, Nat.cast_mul]; positivity

lemma eb (N : ℕ) : polyLipBound b 1 N ≤ 3 := by
  have t (n : ℕ) : polyLipBound b 1 (n+2) ≤ 3 - 2 / (natFact (n+1) : ℚ) := by
    induction n with
    | zero => norm_num [polyLipBound, b, natFact]
    | succ n ih =>
      rw [polyLipBound, one_pow, mul_one]
      unfold b at *
      apply le_trans (add_le_add_left ih _)
      rw [show natFact (n+1+1) = (n+1+1) * natFact (n+1) from rfl, Nat.cast_mul]
      have hp := fp (n+1)
      have hn : (2 : ℚ) ≤ ↑(n+1+1) := by exact_mod_cast (show 2 ≤ n+1+1 by omega)
      field_simp
      linarith
  match N with
  | 0 => norm_num [polyLipBound]
  | 1 => norm_num [polyLipBound]
  | n+2 => exact (t n).trans (sub_le_self _ (by have := fp (n+1); positivity))

lemma expL (N : ℕ) : IsLipschitzOn (closedDisk 1) (expPartial N) 3 := by
  apply weaken (poly _ b 1 N zero_le_one _) (eb N)
  intro n _
  have := fp n
  exact ⟨by unfold b; positivity, by simp [qcNormSq, qcOfRat, b]⟩

def d (n : ℕ) : ℚ := 2 - 1 / (n : ℚ)

lemma step (n : ℕ) (hn : 0 < n) :
    d n + 1 / (((n+1 : ℕ) : ℚ) * ↑(n+1 : ℕ)) ≤ d (n+1) := by
  unfold d
  push_cast
  field_simp
  nlinarith

lemma dir (D : QComplex → Prop) (a : ℕ → QComplex) (p : ℕ → QComplex → QComplex)
    (B N : ℕ)
    (ha : ∀ n, 1 ≤ n → n ≤ N → qcNormSq (a n) ≤ (B : ℚ) * B)
    (hp : ∀ n, 1 ≤ n → n ≤ N → IsLipschitzOn D (p n) (1 / ((n : ℚ) * n))) :
    IsLipschitzOn D (dirichletPartial a p N) (d N * B) := by
  induction N with
  | zero =>
    simp [IsLipschitzOn, dirichletPartial, qcNormSq, qcSub, d]
    intros
    simp only [← sq]
    positivity
  | succ n ih =>
    have u := ih (fun i hi hj => ha i hi (by omega)) (fun i hi hj => hp i hi (by omega))
    have v := hp (n+1) (by omega) le_rfl
    have e := disk (Nat.cast_nonneg B) (ha (n+1) (by omega) le_rfl)
    let L : ℚ := if n = 0 then 0 else d n * B
    have l : IsLipschitzOn D (dirichletPartial a p n) L := by
      by_cases h : n = 0
      · subst n
        simp [L, IsLipschitzOn, dirichletPartial, qcNormSq, qcSub]
      · simpa [L, h] using u
    refine weaken (L := L + (B : ℚ) * (1 / (((n+1 : ℕ) : ℚ) * ↑(n+1 : ℕ)))) ?_ ?_
    · have := l.1
      apply (lip _ _ _ (by positivity)).mpr
      intro z w hz hw
      rw [dirichletPartial, dirichletPartial, add, add, mul, mul]
      calc
        _ ≤ _ := plus _ _ _ _
        _ ≤ _ := by
          rw [← mul_sub, norm_mul, Rat.cast_add, Rat.cast_mul, add_mul, mul_assoc]
          exact add_le_add ((lip _ _ _ l.1).mp l z w hz hw)
            (mul_le_mul e ((lip _ _ _ v.1).mp v z w hz hw) (norm_nonneg _) (by positivity))
    · by_cases h : n = 0
      · subst n
        norm_num [L, d]
      · simp only [L, if_neg h]
        linarith [mul_le_mul_of_nonneg_right (step n (by omega)) (Nat.cast_nonneg B : (0 : ℚ) ≤ B)]

lemma grid (f : ℚ → ℚ) (m j : ℕ) (hm : 0 < m) (hj : j ≤ m) :
    (∃ x, 0 ≤ x ∧ x ≤ 1 ∧ f x = gridMax f m j) ∧
    ∀ i : ℕ, i ≤ j → f (i / (m : ℚ)) ≤ gridMax f m j := by
  induction j with
  | zero => exact ⟨⟨0, le_rfl, zero_le_one, rfl⟩, by simp [gridMax]⟩
  | succ j ih =>
    obtain ⟨⟨x,hx,hy,he⟩,hi⟩ := ih (by omega)
    rw [gridMax]
    constructor
    · rcases le_total (gridMax f m j) (f (↑(j+1 : ℕ) / (m : ℚ))) with h|h
      · rw [max_eq_right h]
        exact ⟨_, by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hj), rfl⟩
      · exact ⟨x,hx,hy, he.trans (max_eq_left h).symm⟩
    · intro i h
      rcases h.eq_or_lt with rfl|hs
      · exact le_max_right _ _
      · exact (hi i (by omega)).trans (le_max_left _ _)

lemma approx (f h) (H : HasRealUniformModulus f h) (k : ℕ) (x : ℚ)
    (hx : 0 ≤ x) (hy : x ≤ 1) : f x ≤ approxSup f h k + 1 / ((k+1 : ℕ) : ℚ) := by
  let m := h k + 1
  have hm : 0 < m := Nat.succ_pos _
  have mp : (0 : ℚ) < m := by positivity
  let i := ⌊x * m⌋₊
  have hi : i ≤ m := Nat.floor_le_of_le (mul_le_of_le_one_left mp.le hy)
  have he : (i : ℚ) ≤ x * m := Nat.floor_le (by positivity)
  have ht : x * (m : ℚ) < i + 1 := Nat.lt_floor_add_one _
  have hq : (i : ℚ) / m * m = i := div_mul_cancel₀ _ mp.ne'
  have hu : (i : ℚ) / m ≤ 1 := (div_le_one mp).mpr (by exact_mod_cast hi)
  have v := H k x (i / (m : ℚ)) hx hy (by positivity) hu
  have h0 : 0 ≤ (x - (i : ℚ)/m) * m := by linarith
  have h1 : (x - (i : ℚ)/m) * m ≤ 1 := by linarith
  have t := v (by
    change (x - (i : ℚ)/m) * _ * ((m : ℚ) * m) ≤ 1
    nlinarith only [mul_le_mul_of_nonneg_left h1 h0, h1])
  have u := le_of_sq_le_sq (a := (f x - f (i / (m : ℚ))) * ↑(k+1 : ℕ))
    (b := (1 : ℚ)) (by nlinarith only [t]) zero_le_one
  have w := (le_div_iff₀ (by positivity : (0 : ℚ) < ↑(k+1 : ℕ))).mpr u
  unfold approxSup
  change f x ≤ gridMax f m m + _
  linarith [(grid f m m hm le_rfl).2 i hi]

lemma tri (x y z : ℂ) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

end OMA.Aux_mo_224521

open OMA.S_mo_224521 OMA.Aux_mo_224521

theorem OMA.solution : type_of% @OMA.S_mo_224521.main := by
  refine ⟨⟨fromLip, ?_, ?_, ?_⟩, poly, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro D f g hf hg F G k z w hz hw h
    let j := 2*k+1
    have u := (small ..).mp (F j z w hz hw ((small ..).mpr
      (by push_cast; exact shrink (le_max_left (hf j) (hg j)) h)))
    have v := (small ..).mp (G j z w hz hw ((small ..).mpr
      (by push_cast; exact shrink (le_max_right (hf j) (hg j)) h)))
    apply (small ..).mpr
    rw [add, add]
    unfold j at u v
    push_cast at u v ⊢
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right (plus _ _ _ _) (by positivity)
      _ ≤ 1 := by linarith
  · intro D E f g hf hg e F G k z w hz hw h
    exact G k _ _ (e z hz) (e w hw) (F (hg k) z w hz hw h)
  · intro D f g M hf hg ef eg F G k z w hz hw h
    let j := 2*M*(k+1)
    have u := (small ..).mp (F j z w hz hw ((small ..).mpr
      (by push_cast; exact shrink (le_max_left (hf j) (hg j)) h)))
    have v := (small ..).mp (G j z w hz hw ((small ..).mpr
      (by push_cast; exact shrink (le_max_right (hf j) (hg j)) h)))
    have a := disk (Nat.cast_nonneg M) (ef z hz)
    have b' := disk (Nat.cast_nonneg M) (eg w hw)
    apply (small ..).mpr
    rw [mul, mul]
    unfold j at u v
    push_cast at u v a b' ⊢
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right (prod _ _ _ _) (by positivity)
      _ ≤ ((M : ℝ) * ‖c (g z) - c (g w)‖ + ‖c (f z) - c (f w)‖ * M) * (k+1) := by
        gcongr
      _ ≤ 1 := by linarith [norm_nonneg (c (g z) - c (g w)), norm_nonneg (c (f z) - c (f w))]
  · intro D f s r h e H k z w hz hw t
    have u := (small ..).mp (e k z hz)
    have v := (small ..).mp (e k w hw)
    have l := (small ..).mp (H (r k) (3*k+2) z w hz hw t)
    apply (small ..).mpr
    push_cast at u v l ⊢
    have p := tri (c (f z)) (c (s (r k) z)) (c (f w))
    have q := tri (c (s (r k) z)) (c (s (r k) w)) (c (f w))
    rw [norm_sub_rev (c (s (r k) w))] at q
    linarith [mul_le_mul_of_nonneg_right (p.trans (add_le_add_right q _))
      (by positivity : (0 : ℝ) ≤ k+1)]
  · intro N
    exact ⟨expL N, fromLip _ _ 3 (by norm_num; exact expL N)⟩
  · intro D a p B N ha hp
    have t : IsLipschitzOn D (dirichletPartial a p N) ((2 * B : ℕ) : ℚ) := by
      apply weaken (dir D a p B N ha hp)
      push_cast
      exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
    exact ⟨t, fromLip _ _ _ t⟩
  · intro f h H
    exact ⟨fun k => (grid f _ _ (Nat.succ_pos (h k)) le_rfl).1, approx f h H⟩
