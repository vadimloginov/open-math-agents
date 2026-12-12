import OMAStatements.S_mo_484596
import Mathlib

-- Problem: mo-484596
-- Upstream: https://mathoverflow.net/questions/484596
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_484596
open Finset

def sumZ : ℕ → (ℕ → ℤ) → ℤ := fun n f =>
      Nat.rec 0 (fun k acc => acc + f k) n
def sumN : ℕ → (ℕ → ℕ) → ℕ := fun n f =>
      Nat.rec 0 (fun k acc => acc + f k) n
def lap : ℕ → (ℕ → ℕ → ℕ) → (ℕ → ℤ) → (ℕ → ℤ) := fun n adj f v =>
      sumZ n (fun u => (adj v u : ℤ) * (f v - f u))
abbrev adjWalk : ℕ → (ℕ → ℕ → ℕ) → ℕ → List ℕ → ℕ → Prop :=
      fun n adj u w v =>
        List.rec (fun a => a < n ∧ a = v)
          (fun x _ ih a => a < n ∧ 0 < adj a x ∧ ih x) w u
abbrev adjKn : ℕ → ℕ → ℕ := fun u v => if u = v then 0 else 1
abbrev adjCn : ℕ → ℕ → ℕ → ℕ := fun n u v =>
      if (u + 1) % n = v ∨ (v + 1) % n = u then 1 else 0
abbrev mat2Mul : (ℚ × ℚ × ℚ × ℚ) → (ℚ × ℚ × ℚ × ℚ) → (ℚ × ℚ × ℚ × ℚ) :=
      fun A B =>
        (A.1 * B.1 + A.2.1 * B.2.2.1,
         A.1 * B.2.1 + A.2.1 * B.2.2.2,
         A.2.2.1 * B.1 + A.2.2.2 * B.2.2.1,
         A.2.2.1 * B.2.1 + A.2.2.2 * B.2.2.2)
abbrev mat2One : ℚ × ℚ × ℚ × ℚ := (1, 0, 0, 1)
abbrev mat2Det : (ℚ × ℚ × ℚ × ℚ) → ℚ := fun A =>
      A.1 * A.2.2.2 - A.2.1 * A.2.2.1
abbrev mat2Tr : (ℚ × ℚ × ℚ × ℚ) → ℚ := fun A => A.1 + A.2.2.2
abbrev hol2 : (ℕ → ℕ → ℚ × ℚ × ℚ × ℚ) → ℕ → List ℕ → (ℚ × ℚ × ℚ × ℚ) :=
      fun A u w =>
        List.rec (fun _ => mat2One)
          (fun v _ ih cur => mat2Mul (A cur v) (ih v)) w u
abbrev admissibleTheta : ℕ → ℕ → ℕ → ℕ → Prop := fun k a b c =>
      a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ a + b + c ≤ 2 * k ∧ (a + b + c) % 2 = 0
theorem sz (n : ℕ) (f : ℕ → ℤ) : sumZ n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumZ]
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

def prevV (n i : ℕ) := if i = 0 then n-1 else i-1
theorem nextV {n i : ℕ} (hi : i < n) :
    (i+1)%n = if i+1 = n then 0 else i+1 := by
  split
  · next h => rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem cycLap {n : ℕ} (hn : 3 ≤ n) (f : ℕ → ℤ) (i : ℕ) (hi : i < n) :
    lap n (adjCn n) f i =
      (f i - f (prevV n i)) - (f ((i+1)%n) - f i) := by
  have hp : prevV n i < n := by unfold prevV; split <;> omega
  have hs : (i+1)%n < n := Nat.mod_lt _ (by omega)
  rw [lap, sz]
  calc
    _ = ∑ j ∈ range n, ((if prevV n i = j then f i - f j else 0) +
        (if (i+1)%n = j then f i - f j else 0)) := by
      refine sum_congr rfl fun j hj => ?_
      replace hj := mem_range.mp hj
      rw [adjCn, nextV hi, nextV hj, prevV]
      split_ifs <;> omega
    _ = _ := by
      rw [sum_add_distrib]
      simp [hp, hs]
      ring

theorem weighted (d : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ range n, (i : ℤ) * (d i - d (i+1)) =
      (∑ i ∈ range n, d i) + d n - d 0 - n * d n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, sum_range_succ, ih, Nat.cast_succ]; ring

theorem cycles : (∀ n : ℕ, 3 ≤ n →
        (∀ f : ℕ → ℤ, sumZ n (fun i => (i : ℤ) * lap n (adjCn n) f i) % (n : ℤ) = 0) ∧
        (∀ D : ℕ → ℤ, sumZ n D = 0 →
          sumZ n (fun i => (i : ℤ) * D i) % (n : ℤ) = 0 →
          ∃ f : ℕ → ℤ, ∀ v, v < n → lap n (adjCn n) f v = D v) ∧
        (∀ r : ℕ, r < n →
          ∃ D : ℕ → ℤ, sumZ n D = 0 ∧
            sumZ n (fun i => (i : ℤ) * D i) % (n : ℤ) = (r : ℤ))) := by
  intro n hn
  simp only [sz]
  refine ⟨?_, ?_, ?_⟩
  · intro f
    let F (i : ℕ) := f (prevV n i)
    let d (i : ℕ) := F (i+1) - F i
    have hF (i : ℕ) : F (i+1) = f i := by simp [F, prevV]
    have hd : (∑ i ∈ range n, d i) = 0 := by
      unfold d
      rw [sum_range_sub F]
      simp [F, prevV, show n ≠ 0 by omega]
    let b (i : ℕ) := f (i%n) - F i
    have hb (i : ℕ) (hi : i ∈ range n) : b i = d i := by
      simp only [b,d,hF,Nat.mod_eq_of_lt (mem_range.mp hi)]
    have eq (i : ℕ) (hi : i ∈ range n) : lap n (adjCn n) f i = b i - b (i+1) := by
      rw [cycLap hn f i (mem_range.mp hi), hb i hi]
      simp only [b,d,hF]
      rfl
    rw [sum_congr rfl (fun (i : ℕ) hi => congrArg (fun x : ℤ => (i : ℤ) * x) (eq i hi)),
      weighted, sum_congr rfl hb, hd, show b n = b 0 by simp [b,F,prevV,show n ≠ 0 by omega]]
    simp
  · intro D hD hm
    obtain ⟨t,ht⟩ := Int.dvd_of_emod_eq_zero hm
    let d (i : ℕ) := -t - ∑ j ∈ range i, D j
    have hd (i : ℕ) : D i = d i - d (i+1) := by
      unfold d
      rw [sum_range_succ]
      ring
    have hz : (∑ i ∈ range n, d i) = 0 := by
      have hw := weighted d n
      simp_rw [← hd] at hw
      rw [ht, show d 0 = -t by simp [d], show d n = -t by simp [d,hD]] at hw
      linear_combination -hw
    let f (i : ℕ) := ∑ j ∈ range (i+1), d j
    have hf (i : ℕ) : f i - f (prevV n i) = d i := by
      cases i with
      | zero => simp [f,prevV,Nat.sub_add_cancel (show 1 ≤ n by omega),hz]
      | succ i =>
        simp only [prevV, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, f]
        rw [sum_range_succ]
        ring
    refine ⟨f, fun i hi => ?_⟩
    rw [cycLap hn f i hi, hf, hd i, nextV hi]
    split
    · next e =>
        rw [e, show d n = d 0 by simp [d,hD], ← hf 0]
        simp [prevV, show n-1 = i by omega]
    · rw [← hf (i+1)]
      simp [prevV]
  · intro r hr
    refine ⟨fun i => (if r = i then 1 else 0) - (if 0 = i then 1 else 0), ?_, ?_⟩
    · simp [sum_sub_distrib,hr,show 0 < n by omega]
    · simp [mul_sub, sum_sub_distrib, mul_ite,hr,show 0 < n by omega]
      exact Int.emod_eq_of_lt (by omega) (by omega)
theorem bilinear {n : ℕ} {a : ℕ → ℕ → ℕ}
    (hs : ∀ u v, u < n → v < n → a u v = a v u) (f g : ℕ → ℤ) :
    2 * sumZ n (fun v => f v * lap n a g v) =
      ∑ u ∈ range n, ∑ v ∈ range n, (a u v : ℤ) * (f u - f v) * (g u - g v) := by
  let b (u v : ℕ) := f u * ((a u v : ℤ) * (g u - g v))
  have h : sumZ n (fun v => f v * lap n a g v) =
      ∑ u ∈ range n, ∑ v ∈ range n, b u v := by
    simp only [lap,sz,mul_sum,b]
  rw [h, two_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v hv => ?_
  unfold b
  rw [hs u v (mem_range.mp hu) (mem_range.mp hv)]
  ring

theorem walkEq {n : ℕ} {a : ℕ → ℕ → ℕ} {f : ℕ → ℤ}
    (h : ∀ u v, u < n → v < n → 0 < a u v → f u = f v)
    (u v : ℕ) (w : List ℕ) (hw : adjWalk n a u w v) : u < n ∧ f u = f v := by
  induction w generalizing u with
  | nil =>
    change u < n ∧ u = v at hw
    exact ⟨hw.1, congrArg f hw.2⟩
  | cons x w ih =>
    change u < n ∧ 0 < a u x ∧ adjWalk n a x w v at hw
    obtain ⟨hx,he⟩ := ih x hw.2.2
    exact ⟨hw.1, (h u x hw.1 hx hw.2.1).trans he⟩

theorem part1 :
    ((∀ (n : ℕ) (adj : ℕ → ℕ → ℕ),
        (∀ u v, u < n → v < n → adj u v = adj v u) →
        (∀ f : ℕ → ℤ, sumZ n (lap n adj f) = 0) ∧
        (∀ f g : ℕ → ℤ,
          sumZ n (fun v => f v * lap n adj g v) =
            sumZ n (fun v => g v * lap n adj f v)) ∧
        (∀ f : ℕ → ℤ,
          2 * sumZ n (fun v => f v * lap n adj f v) =
            sumZ n (fun u => sumZ n (fun v =>
              (adj u v : ℤ) * (f u - f v) * (f u - f v))) ∧
          0 ≤ sumZ n (fun v => f v * lap n adj f v)) ∧
        ((∀ u v, u < n → v < n → ∃ w : List ℕ, adjWalk n adj u w v) →
          ∀ f : ℕ → ℤ, (∀ v, v < n → lap n adj f v = 0) →
            ∀ u v, u < n → v < n → f u = f v)) ∧
     (∀ n : ℕ, 2 ≤ n → ∀ D : ℕ → ℤ, sumZ n D = 0 →
        ∃ f : ℕ → ℤ, ∀ v, v < n → lap n adjKn f v = (n : ℤ) * D v) ∧
     (∀ n : ℕ, 3 ≤ n →
        (∀ f : ℕ → ℤ, sumZ n (fun i => (i : ℤ) * lap n (adjCn n) f i) % (n : ℤ) = 0) ∧
        (∀ D : ℕ → ℤ, sumZ n D = 0 →
          sumZ n (fun i => (i : ℤ) * D i) % (n : ℤ) = 0 →
          ∃ f : ℕ → ℤ, ∀ v, v < n → lap n (adjCn n) f v = D v) ∧
        (∀ r : ℕ, r < n →
          ∃ D : ℕ → ℤ, sumZ n D = 0 ∧
            sumZ n (fun i => (i : ℤ) * D i) % (n : ℤ) = (r : ℤ)))) := by
  refine ⟨?_, ?_, cycles⟩
  · intro n a hs
    have pos (f : ℕ → ℤ) (u v : ℕ) :
        0 ≤ (a u v : ℤ) * (f u - f v) * (f u - f v) := by
      rw [mul_assoc]
      exact mul_nonneg (by positivity) (mul_self_nonneg _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro f
      have h := bilinear hs (fun _ => 1) f
      simp only [one_mul,sub_self,mul_zero,zero_mul,sum_const_zero] at h
      exact (mul_eq_zero.mp h).resolve_left (by decide)
    · intro f g
      apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
      rw [bilinear hs, bilinear hs]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
    · intro f
      have h := bilinear hs f f
      constructor
      · simp only [sz] at h ⊢
        exact h
      · have hh : 0 ≤ 2 * sumZ n (fun v => f v * lap n a f v) := by
          rw [h]
          exact sum_nonneg fun u _ => sum_nonneg fun v _ => pos f u v
        omega
    · intro conn f hf u v hu hv
      have h := bilinear hs f f
      have hz : sumZ n (fun v => f v * lap n a f v) = 0 := by
        rw [sz]
        exact sum_eq_zero fun i hi => by rw [hf i (mem_range.mp hi),mul_zero]
      rw [hz,mul_zero] at h
      obtain ⟨w,hw⟩ := conn u v hu hv
      refine (walkEq (f := f) ?_ u v w hw).2
      intro i j hi hj hij
      have row := (sum_eq_zero_iff_of_nonneg
        (fun i _ => sum_nonneg fun j _ => pos f i j)).mp h.symm i (mem_range.mpr hi)
      have e := (sum_eq_zero_iff_of_nonneg
        (fun j _ => pos f i j)).mp row j (mem_range.mpr hj)
      have ha : a i j ≠ 0 := by omega
      simp [ha,sub_eq_zero] at e
      exact e
  · intro n _ D hd
    refine ⟨D, fun v _ => ?_⟩
    rw [lap,sz]
    rw [sz] at hd
    calc
      _ = ∑ u ∈ range n, (D v - D u) := by
        refine sum_congr rfl fun u _ => ?_
        by_cases e : v = u <;> simp [adjKn,e]
      _ = _ := by simp [sum_sub_distrib,hd]
def normG {H : Type} [Group H] (p d : ℕ → ℕ) (r : ℕ) (A : ℕ → ℕ → H) (v : ℕ) : H :=
  if v ≠ r ∧ d (p v) < d v then
    normG p d r A (p v) * (A v (p v))⁻¹
  else 1
termination_by d v
decreasing_by exact (by assumption : v ≠ r ∧ d (p v) < d v).2

theorem groups (H : Type) [Group H] :
      let one : H := 1
      let mul : H → H → H := (· * ·)
      let inv : H → H := Inv.inv
      let gaugeAct : (ℕ → H) → (ℕ → ℕ → H) → (ℕ → ℕ → H) :=
        fun g A u v => mul (g u) (mul (A u v) (inv (g v)))
      (∀ (A : ℕ → ℕ → H) (u v : ℕ), gaugeAct (fun _ => one) A u v = A u v) ∧
      (∀ (g1 g2 : ℕ → H) (A : ℕ → ℕ → H) (u v : ℕ),
        gaugeAct (fun w => mul (g1 w) (g2 w)) A u v =
          gaugeAct g1 (gaugeAct g2 A) u v) ∧
      (∀ (n : ℕ) (g : ℕ → H) (A : ℕ → ℕ → H),
        (∀ u v, u < n → v < n → A v u = inv (A u v)) →
        (∀ u v, u < n → v < n → gaugeAct g A v u = inv (gaugeAct g A u v))) ∧
      (∀ (n r : ℕ) (parent depth : ℕ → ℕ),
        (∀ v, v < n → v ≠ r → parent v < n ∧ depth (parent v) < depth v) →
        (∀ A : ℕ → ℕ → H,
          ∃ g : ℕ → H, g r = one ∧
            (∀ v, v < n → v ≠ r → gaugeAct g A v (parent v) = one) ∧
            (∀ g' : ℕ → H, g' r = one →
              (∀ v, v < n → v ≠ r → gaugeAct g' A v (parent v) = one) →
              ∀ v, v < n → g' v = g v)) ∧
        (∀ A1 A2 : ℕ → ℕ → H,
          (∀ v, v < n → v ≠ r → A1 v (parent v) = one) →
          (∀ v, v < n → v ≠ r → A2 v (parent v) = one) →
          ((∃ g : ℕ → H, ∀ u v, u < n → v < n → gaugeAct g A1 u v = A2 u v) ↔
           (∃ h : H, ∀ u v, u < n → v < n → A2 u v = mul h (mul (A1 u v) (inv h))))) ∧
        ((∀ x y, mul x y = mul y x) →
          ∀ A1 A2 : ℕ → ℕ → H,
            (∀ v, v < n → v ≠ r → A1 v (parent v) = one) →
            (∀ v, v < n → v ≠ r → A2 v (parent v) = one) →
            ((∃ g : ℕ → H, ∀ u v, u < n → v < n → gaugeAct g A1 u v = A2 u v) ↔
             (∀ u v, u < n → v < n → A1 u v = A2 u v)))) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intros; simp
  · intros; simp [mul_assoc]
  · intro n g A ha u v hu hv
    rw [ha u v hu hv]
    simp [mul_assoc]
  intro n r p d hp
  have uniq (A : ℕ → ℕ → H) (g f : ℕ → H) (hr : g r = f r)
      (hg : ∀ v, v < n → v ≠ r → g v * (A v (p v) * (g (p v))⁻¹) = 1)
      (hf : ∀ v, v < n → v ≠ r → f v * (A v (p v) * (f (p v))⁻¹) = 1)
      (v : ℕ) (hv : v < n) : g v = f v := by
    induction v using (measure d).wf.induction with
    | h v ih =>
      by_cases e : v = r
      · exact e ▸ hr
      obtain ⟨ht,hd⟩ := hp v hv e
      have h := hg v hv e
      rw [ih (p v) hd ht] at h
      exact mul_right_cancel (h.trans (hf v hv e).symm)
  constructor
  · intro A
    let g := normG p d r A
    have hr : g r = 1 := by unfold g; rw [normG]; simp
    have hg (v : ℕ) (hv : v < n) (e : v ≠ r) :
        g v * (A v (p v) * (g (p v))⁻¹) = 1 := by
      unfold g
      rw [normG, if_pos ⟨e, (hp v hv e).2⟩]
      simp [mul_assoc]
    exact ⟨g, hr, hg, fun f h hf => uniq A f g (h.trans hr.symm) hf hg⟩
  have fixed (A B : ℕ → ℕ → H)
      (ha : ∀ v, v < n → v ≠ r → A v (p v) = 1)
      (hb : ∀ v, v < n → v ≠ r → B v (p v) = 1)
      (g : ℕ → H) (hg : ∀ u v, u < n → v < n → g u * (A u v * (g v)⁻¹) = B u v)
      (u v : ℕ) (hu : u < n) (hv : v < n) :
      B u v = g r * (A u v * (g r)⁻¹) := by
    have h := uniq A g (fun _ => g r) rfl
      (fun w hw e => (hg w _ hw (hp w hw e).1).trans (hb w hw e))
      (by intro w hw e; simp [ha w hw e])
    rw [← hg u v hu hv, h u hu, h v hv]
  constructor
  · intro A B ha hb
    constructor
    · rintro ⟨g,hg⟩
      exact ⟨g r, fixed A B ha hb g hg⟩
    · rintro ⟨h,hh⟩
      exact ⟨fun _ => h, fun u v hu hv => (hh u v hu hv).symm⟩
  · intro comm A B ha hb
    constructor
    · rintro ⟨g,hg⟩ u v hu hv
      rw [fixed A B ha hb g hg u v hu hv, ← mul_assoc, comm (g r)]
      simp [mul_assoc]
    · intro h
      exact ⟨fun _ => 1, fun u v hu hv => by simp [h u v hu hv]⟩
theorem part2 :
    (∀ (H : Type) (one : H) (mul : H → H → H) (inv : H → H),
      (∀ x y z, mul (mul x y) z = mul x (mul y z)) →
      (∀ x, mul one x = x) →
      (∀ x, mul x one = x) →
      (∀ x, mul (inv x) x = one) →
      (∀ x, mul x (inv x) = one) →
      let gaugeAct : (ℕ → H) → (ℕ → ℕ → H) → (ℕ → ℕ → H) :=
        fun g A u v => mul (g u) (mul (A u v) (inv (g v)))
      (∀ (A : ℕ → ℕ → H) (u v : ℕ), gaugeAct (fun _ => one) A u v = A u v) ∧
      (∀ (g1 g2 : ℕ → H) (A : ℕ → ℕ → H) (u v : ℕ),
        gaugeAct (fun w => mul (g1 w) (g2 w)) A u v =
          gaugeAct g1 (gaugeAct g2 A) u v) ∧
      (∀ (n : ℕ) (g : ℕ → H) (A : ℕ → ℕ → H),
        (∀ u v, u < n → v < n → A v u = inv (A u v)) →
        (∀ u v, u < n → v < n → gaugeAct g A v u = inv (gaugeAct g A u v))) ∧
      (∀ (n r : ℕ) (parent depth : ℕ → ℕ),
        (∀ v, v < n → v ≠ r → parent v < n ∧ depth (parent v) < depth v) →
        (∀ A : ℕ → ℕ → H,
          ∃ g : ℕ → H, g r = one ∧
            (∀ v, v < n → v ≠ r → gaugeAct g A v (parent v) = one) ∧
            (∀ g' : ℕ → H, g' r = one →
              (∀ v, v < n → v ≠ r → gaugeAct g' A v (parent v) = one) →
              ∀ v, v < n → g' v = g v)) ∧
        (∀ A1 A2 : ℕ → ℕ → H,
          (∀ v, v < n → v ≠ r → A1 v (parent v) = one) →
          (∀ v, v < n → v ≠ r → A2 v (parent v) = one) →
          ((∃ g : ℕ → H, ∀ u v, u < n → v < n → gaugeAct g A1 u v = A2 u v) ↔
           (∃ h : H, ∀ u v, u < n → v < n → A2 u v = mul h (mul (A1 u v) (inv h))))) ∧
        ((∀ x y, mul x y = mul y x) →
          ∀ A1 A2 : ℕ → ℕ → H,
            (∀ v, v < n → v ≠ r → A1 v (parent v) = one) →
            (∀ v, v < n → v ≠ r → A2 v (parent v) = one) →
            ((∃ g : ℕ → H, ∀ u v, u < n → v < n → gaugeAct g A1 u v = A2 u v) ↔
             (∀ u v, u < n → v < n → A1 u v = A2 u v))))) := by
  intro H e m i a l _ h _
  let : One H := ⟨e⟩
  let : Mul H := ⟨m⟩
  let : Inv H := ⟨i⟩
  let : Group H := Group.ofLeftAxioms a l h
  exact groups H
abbrev M := ℚ × ℚ × ℚ × ℚ
theorem assocM (a b c : M) :
    mat2Mul (mat2Mul a b) c = mat2Mul a (mat2Mul b c) := by
  simp only [mat2Mul, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩
theorem leftM (a : M) : mat2Mul mat2One a = a := by simp [mat2Mul]
theorem rightM (a : M) : mat2Mul a mat2One = a := by simp [mat2Mul]
theorem detM (a b : M) : mat2Det (mat2Mul a b) = mat2Det a * mat2Det b := by
  unfold mat2Det mat2Mul
  ring
theorem trM (a b : M) : mat2Tr (mat2Mul a b) = mat2Tr (mat2Mul b a) := by
  unfold mat2Tr mat2Mul
  ring
theorem cancelM (a b c : M) (h : mat2Mul a b = mat2One) :
    mat2Mul a (mat2Mul b c) = c := by rw [← assocM, h, leftM]
theorem stepM (A : ℕ → ℕ → M) (u v : ℕ) (w : List ℕ) :
    hol2 A u (v :: w) = mat2Mul (A u v) (hol2 A v w) := rfl
theorem part3 :
    (∀ (n : ℕ) (A : ℕ → ℕ → ℚ × ℚ × ℚ × ℚ) (g ginv : ℕ → ℚ × ℚ × ℚ × ℚ),
      (∀ u v, u < n → v < n → mat2Mul (A u v) (A v u) = mat2One) →
      (∀ v, v < n → mat2Mul (g v) (ginv v) = mat2One ∧
                    mat2Mul (ginv v) (g v) = mat2One) →
      let A' : ℕ → ℕ → ℚ × ℚ × ℚ × ℚ :=
        fun u v => mat2Mul (g u) (mat2Mul (A u v) (ginv v))
      (∀ u v, u < n → v < n →
        mat2Mul (A' u v) (A' v u) = mat2One ∧
        mat2Det (A' u v) = mat2Det (g u) * mat2Det (A u v) * mat2Det (ginv v) ∧
        mat2Det (g v) * mat2Det (ginv v) = 1) ∧
      (∀ (u0 : ℕ) (mid : List ℕ),
        u0 < n → (∀ v, v ∈ mid → v < n) →
        hol2 A' u0 (mid ++ [u0]) =
          mat2Mul (g u0) (mat2Mul (hol2 A u0 (mid ++ [u0])) (ginv u0)) ∧
        mat2Tr (hol2 A' u0 (mid ++ [u0])) = mat2Tr (hol2 A u0 (mid ++ [u0])))) := by
  intro n A g gi ha hg B
  constructor
  · intro u v hu hv
    unfold B
    refine ⟨?_, by rw [detM, detM, mul_assoc], ?_⟩
    · simp only [assocM, cancelM _ _ _ (hg v hv).2, cancelM _ _ _ (ha u v hu hv),
        (hg u hu).1]
    · rw [← detM, (hg v hv).1]
      simp [mat2Det]
  · intro u w hu hw
    have path (x : ℕ) (hx : x < n) :
        hol2 B x (w ++ [u]) = mat2Mul (g x) (mat2Mul (hol2 A x (w ++ [u])) (gi u)) := by
      induction w generalizing x with
      | nil =>
        change mat2Mul (B x u) mat2One =
          mat2Mul (g x) (mat2Mul (mat2Mul (A x u) mat2One) (gi u))
        rw [rightM, rightM]
      | cons v w ih =>
        have hv := hw v (by simp)
        rw [List.cons_append, stepM, stepM, ih (fun i hi => hw i (by simp [hi])) v hv]
        unfold B
        simp only [assocM, cancelM _ _ _ (hg v hv).2]
    refine ⟨path u hu, ?_⟩
    rw [path u hu, trM, assocM, (hg u hu).2, rightM]
theorem sn (n : ℕ) (f : ℕ → ℕ) : sumN n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

theorem theta (k a b c : ℕ) :
    admissibleTheta k a b c ↔
      ∃ x y z : ℕ, x + y + z ≤ k ∧ a = y + z ∧ b = x + z ∧ c = x + y := by
  unfold admissibleTheta
  constructor
  · intro h
    exact ⟨(b+c-a)/2, (a+c-b)/2, (a+b-c)/2, by omega⟩
  · rintro ⟨x,y,z,h⟩
    omega

theorem part4 :
    ((∀ k a b c : ℕ,
        admissibleTheta k a b c ↔
          ∃ x y z : ℕ, x + y + z ≤ k ∧ a = y + z ∧ b = x + z ∧ c = x + y) ∧
     (∀ k : ℕ,
        sumN (k + 1) (fun a =>
          sumN (k + 1) (fun b =>
            sumN (k + 1) (fun c =>
              if admissibleTheta k a b c then 1 else 0))) =
          Nat.choose (k + 3) 3)) := by
  refine ⟨theta, fun k => ?_⟩
  let s := (range (k+1)).sigma fun i => (range (i+1)).sigma fun j => range (j+1)
  let t := ((range (k+1)) ×ˢ (range (k+1)) ×ˢ (range (k+1))).filter
    (fun p => admissibleTheta k p.1 p.2.1 p.2.2)
  calc
    _ = ∑ _p ∈ t, 1 := by simp only [t, sum_filter, sum_product, sn]
    _ = ∑ _p ∈ s, 1 := by
      symm
      refine sum_bij (fun ⟨i,⟨j,l⟩⟩ _ => (j, i-j+l, i-l)) ?_ ?_ ?_ (by intros; rfl)
      · rintro ⟨i,j,l⟩ h
        simp [s] at h
        simp [t, admissibleTheta]
        omega
      · rintro ⟨i,j,l⟩ h ⟨a,b,c⟩ g e
        simp [s] at h g
        simp at e
        congr 1 <;> first | omega | (congr 1 <;> omega)
      · rintro ⟨a,b,c⟩ h
        have ha := (theta k a b c).mp (mem_filter.mp h).2
        obtain ⟨x,y,z,hx,rfl,rfl,rfl⟩ := ha
        refine ⟨⟨x+y+z,y+z,z⟩, ?_, ?_⟩
        · simp [s]; omega
        · simp; omega
    _ = _ := by
      simp only [s, sum_sigma]
      simp only [sum_const, card_range, smul_eq_mul, mul_one]
      have h (i : ℕ) : ∑ j ∈ range (i+1), (j+1) = (i+2).choose 2 := by
        simpa using Nat.sum_range_add_choose i 1
      simp only [h]
      exact Nat.sum_range_add_choose k 2
end OMA.Aux_mo_484596

theorem OMA.solution : type_of% @OMA.S_mo_484596.main := by
  exact ⟨OMA.Aux_mo_484596.part1, OMA.Aux_mo_484596.part2,
    OMA.Aux_mo_484596.part3, OMA.Aux_mo_484596.part4⟩
