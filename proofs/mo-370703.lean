import OMAStatements.S_mo_370703
import Mathlib

-- Problem: mo-370703
-- Upstream: https://mathoverflow.net/questions/370703
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_370703
open OMA.S_mo_370703

def conj (s : Equiv.Perm ℕ) (f : Equiv.Perm Tuple) :=
  reorder s * f * (reorder s)⁻¹

theorem conj_apply (s : Equiv.Perm ℕ) (f : Equiv.Perm Tuple) (v : Tuple) (i : ℕ) :
    conj s f v i = f (fun k => v (s k)) (s.symm i) := by
  simp [conj, reorder, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply]
  rfl

theorem swap_finite (i j : ℕ) : {n : ℕ | Equiv.swap i j n ≠ n}.Finite := by
  apply (Set.finite_singleton j |>.insert i).subset
  intro n hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  by_contra h
  push Not at h
  exact hn (Equiv.swap_apply_of_ne_of_ne h.1 h.2)

def inc (i : ℕ) := conj (Equiv.swap 0 i) succ

theorem inc_mem (i : ℕ) : InR (inc i) :=
  InR.perm _ (swap_finite _ _) InR.succ

theorem inc_apply (i : ℕ) (v : Tuple) (k : ℕ) :
    inc i v k = if k = i then v k + 1 else v k := by
  rw [inc, conj_apply]
  simp only [succ, Equiv.coe_fn_mk, Function.update_apply, Equiv.symm_swap,
    Equiv.swap_apply_self]
  by_cases h : k = i
  · subst k
    simp
  · have hh : Equiv.swap 0 i k ≠ 0 := by
      intro he
      apply h
      calc
        k = Equiv.swap 0 i (Equiv.swap 0 i k) := by simp
        _ = i := by simp only [he]; simp
    simp [h, hh]

theorem inc_pow (i : ℕ) (v : Tuple) (k n : ℕ) :
    ((inc i)^n) v k = if k = i then v k + (n : ℤ) else v k := by
  induction n with
  | zero => simp [Equiv.Perm.coe_one]
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, inc_apply, ih]
    split <;> simp_all
    omega

theorem inc_zpow (i : ℕ) (v : Tuple) (k : ℕ) (n : ℤ) :
    ((inc i)^n) v k = if k = i then v k + n else v k := by
  cases n with
  | ofNat n => simpa [Int.ofNat_eq_natCast, zpow_natCast] using inc_pow i v k n
  | negSucc n =>
    have h : (inc i) ^ (Int.negSucc n) = ((inc i) ^ (n+1 : ℕ))⁻¹ := by
      rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_one, ← Nat.cast_add, zpow_natCast]
    rw [h]
    have hh := inc_pow i (((inc i) ^ (n+1 : ℕ))⁻¹ v) k (n+1)
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hh
    rw [Equiv.Perm.inv_def] at *
    split at hh <;> split <;> simp_all
    omega

theorem expo_zero (f : Equiv.Perm Tuple) (v : Tuple) : expo f v 0 = v 0 := by
  simp [expo]

theorem expo_succ (f : Equiv.Perm Tuple) (v : Tuple) (k : ℕ) :
    expo f v (k+1) = (f ^ v 0) (fun i => v (i+1)) k := by
  simp [expo]

def addBase := expo (inc 0)

theorem addBase_apply (v : Tuple) (k : ℕ) :
    addBase v k = if k = 1 then v k + v 0 else v k := by
  cases k with
  | zero => simp [addBase, expo_zero]
  | succ k =>
    rw [addBase, expo_succ, inc_zpow]
    simp

def add (i j : ℕ) := conj (Equiv.swap (Equiv.swap 0 j 1) i * Equiv.swap 0 j) addBase

theorem add_mem (i j : ℕ) : InR (add i j) := by
  apply InR.perm
  · apply (Set.finite_singleton i |>.insert (Equiv.swap 0 j 1) |>.insert j |>.insert 0).subset
    intro n hn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_contra h
    push Not at h
    exact hn (by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h.1 h.2.1,
      Equiv.swap_apply_of_ne_of_ne h.2.2.1 h.2.2.2])
  · exact InR.expo (inc_mem 0)

theorem add_apply (i j : ℕ) (h : i ≠ j) (v : Tuple) (k : ℕ) :
    add i j v k = if k = i then v k + v j else v k := by
  let s := Equiv.swap (Equiv.swap 0 j 1) i * Equiv.swap 0 j
  have hs1 : s 1 = i := by simp [s, Equiv.Perm.mul_apply]
  have hs0 : s 0 = j := by
    have hh : j ≠ Equiv.swap 0 j 1 := by
      intro e
      have e' := (Equiv.swap 0 j).injective ((Equiv.swap_apply_left 0 j).trans e)
      omega
    simp [s, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hh h.symm]
  change conj s addBase v k = _
  rw [conj_apply, addBase_apply, Equiv.apply_symm_apply, hs0]
  have he : s.symm k = 1 ↔ k = i := by
    rw [Equiv.symm_apply_eq, hs1]
  simp only [he]

theorem add_pow (i j : ℕ) (h : i ≠ j) (v : Tuple) (k n : ℕ) :
    (add i j ^ n) v k = if k = i then v k + (n : ℤ) * v j else v k := by
  induction n generalizing k with
  | zero => simp [Equiv.Perm.coe_one]
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, add_apply i j h, ih, ih j]
    simp only [if_neg h.symm, Nat.cast_succ]
    split <;> simp_all
    ring

theorem add_zpow (i j : ℕ) (h : i ≠ j) (v : Tuple) (k : ℕ) (n : ℤ) :
    (add i j ^ n) v k = if k = i then v k + n * v j else v k := by
  cases n with
  | ofNat n => simpa [Int.ofNat_eq_natCast, zpow_natCast] using add_pow i j h v k n
  | negSucc n =>
    have hh : add i j ^ Int.negSucc n = (add i j ^ (n+1 : ℕ))⁻¹ := by
      rw [Int.negSucc_eq, zpow_neg]
      exact congrArg (fun x : Equiv.Perm Tuple => x⁻¹) (by simpa only [Nat.cast_add, Nat.cast_one] using zpow_natCast (add i j) (n+1))
    rw [hh]
    let w := (add i j ^ (n+1 : ℕ))⁻¹ v
    have hw : (add i j ^ (n+1 : ℕ)) w = v := by simp [w]
    have hj := add_pow i j h w j (n+1)
    have hk := add_pow i j h w k (n+1)
    rw [hw, if_neg h.symm] at hj
    rw [hw, ← hj] at hk
    change w k = _
    split at hk <;> split <;> simp_all [Int.negSucc_eq]
    nlinarith

theorem mem_natpow {f : Equiv.Perm Tuple} (hf : InR f) (n : ℕ) : InR (f ^ n) := by
  induction n with
  | zero => simpa using InR.one
  | succ n ih => rw [pow_succ']; exact InR.mul hf ih

theorem mem_zpow {f : Equiv.Perm Tuple} (hf : InR f) (n : ℤ) : InR (f ^ n) := by
  cases n with
  | ofNat n => simpa [Int.ofNat_eq_natCast, zpow_natCast] using mem_natpow hf n
  | negSucc n =>
    rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_one, ← Nat.cast_add, zpow_natCast]
    exact InR.inv (mem_natpow hf (n+1))

def rot (i j : ℕ) := add j i ^ (-1 : ℤ) * add i j * add j i ^ (-1 : ℤ)

theorem rot_mem (i j : ℕ) : InR (rot i j) :=
  InR.mul (InR.mul (mem_zpow (add_mem j i) _) (add_mem i j)) (mem_zpow (add_mem j i) _)

theorem rot_apply (i j : ℕ) (h : i ≠ j) (v : Tuple) (k : ℕ) :
    rot i j v k = if k = i then v j else if k = j then -v i else v k := by
  simp only [rot, Equiv.Perm.mul_apply, add_zpow j i h.symm, add_apply i j h]
  by_cases hi : k = i
  · subst k
    simp [h]
  · by_cases hj : k = j
    · subst k
      simp [h, h.symm]
    · simp [hi, hj]

def toggle := inc 1 * rot 1 2 * rot 1 2

theorem toggle_mem : InR toggle :=
  InR.mul (InR.mul (inc_mem 1) (rot_mem 1 2)) (rot_mem 1 2)

theorem toggle_apply (v : Tuple) (k : ℕ) :
    toggle v k = if k = 1 then 1 - v 1 else if k = 2 then -v 2 else v k := by
  simp only [toggle, Equiv.Perm.mul_apply, inc_apply, rot_apply 1 2 (by decide)]
  by_cases h1 : k = 1
  · subst k; norm_num; ring
  · by_cases h2 : k = 2
    · subst k; norm_num
    · simp [h1, h2]

theorem toggle_sq : toggle ^ (2 : ℕ) = 1 := by
  ext v k
  rw [pow_two, Equiv.Perm.mul_apply]
  simp only [toggle_apply, Equiv.Perm.coe_one, id_eq]
  by_cases h1 : k = 1
  · subst k; norm_num
  · by_cases h2 : k = 2
    · subst k; norm_num
    · simp [h1, h2]

def halfStep := toggle * add 0 1

theorem halfStep_mem : InR halfStep := InR.mul toggle_mem (add_mem 0 1)

theorem halfStep_apply (v : Tuple) (k : ℕ) :
    halfStep v k = if k = 0 then v 0 + v 1 else
      if k = 1 then 1 - v 1 else if k = 2 then -v 2 else v k := by
  simp only [halfStep, Equiv.Perm.mul_apply, toggle_apply, add_apply 0 1 (by decide)]
  by_cases h0 : k = 0
  · subst k; norm_num
  · by_cases h1 : k = 1
    · subst k; norm_num
    · by_cases h2 : k = 2
      · subst k; norm_num
      · simp [h0,h1,h2]

theorem halfStep_sq : halfStep ^ (2 : ℕ) = inc 0 := by
  ext v k
  rw [pow_two, Equiv.Perm.mul_apply]
  simp only [halfStep_apply, inc_apply]
  by_cases h0 : k = 0
  · subst k; norm_num
  · by_cases h1 : k = 1
    · subst k; norm_num
    · by_cases h2 : k = 2
      · subst k; norm_num
      · simp [h0,h1,h2]

theorem pow_decomp (f : Equiv.Perm Tuple) (n : ℤ) :
    f ^ n = (f ^ (n % 2)) * (f ^ (2 : ℤ)) ^ (n / 2) := by
  rw [← zpow_mul, ← zpow_add]
  congr 1
  omega

theorem halfStep_zpow (v : Tuple) (k : ℕ) (n : ℤ) :
    (halfStep ^ n) v k =
    if k = 0 then v 0 + n / 2 + (n % 2) * v 1 else
      if k = 1 then (if n % 2 = 0 then v 1 else 1 - v 1) else
      if k = 2 then (if n % 2 = 0 then v 2 else -v 2) else v k := by
  rw [pow_decomp, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, halfStep_sq]
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hn with hn | hn
  · simp [hn, inc_zpow]
    by_cases h0 : k = 0 <;> by_cases h1 : k = 1 <;> by_cases h2 : k = 2 <;> simp_all
  · simp [hn, Equiv.Perm.mul_apply, halfStep_apply, inc_zpow]
    by_cases h0 : k = 0 <;> by_cases h1 : k = 1 <;> by_cases h2 : k = 2 <;> simp_all

theorem toggle_zpow (v : Tuple) (k : ℕ) (n : ℤ) :
    (toggle ^ n) v k = if n % 2 = 0 then v k else toggle v k := by
  rw [pow_decomp, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, toggle_sq]
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hn with hn | hn <;> simp [hn, Equiv.Perm.coe_one]

def halfBase := expo toggle * expo halfStep

theorem halfBase_mem : InR halfBase := InR.mul (InR.expo toggle_mem) (InR.expo halfStep_mem)

theorem halfBase_apply (v : Tuple) (k : ℕ) :
    halfBase v k = if k = 1 then v 1 + v 0 / 2 + (v 0 % 2) * v 2 else v k := by
  cases k with
  | zero => simp [halfBase, Equiv.Perm.mul_apply, expo_zero]
  | succ k =>
    simp only [halfBase, Equiv.Perm.mul_apply, expo_succ, expo_zero, toggle_zpow]
    have he (i : ℕ) := halfStep_zpow (fun j => v (j+1)) i (v 0)
    simp only [he, toggle_apply]
    by_cases h : v 0 % 2 = 0
    · simp [h]
      by_cases hk : k = 0
      · subst k; simp
      · by_cases hk1 : k = 1 <;> by_cases hk2 : k = 2 <;> simp_all
    · simp [h]
      by_cases hk : k = 0
      · subst k; norm_num
      · by_cases hk1 : k = 1
        · subst k; norm_num
        · by_cases hk2 : k = 2
          · subst k; norm_num
          · simp [hk,hk1,hk2]

def halfA := conj (Equiv.swap 2 4) halfBase

theorem halfA_mem : InR halfA := InR.perm _ (swap_finite _ _) halfBase_mem

theorem halfA_apply (v : Tuple) (k : ℕ) :
    halfA v k = if k = 1 then v 1 + v 0 / 2 + (v 0 % 2) * v 4 else v k := by
  rw [halfA, conj_apply, halfBase_apply, Equiv.apply_symm_apply]
  simp only [Equiv.symm_apply_eq]
  norm_num [Equiv.swap_apply_def]

def halfB := conj (Equiv.swap 1 2) halfA

theorem halfB_mem : InR halfB := InR.perm _ (swap_finite _ _) halfA_mem

theorem halfB_apply (v : Tuple) (k : ℕ) :
    halfB v k = if k = 2 then v 2 + v 0 / 2 + (v 0 % 2) * v 4 else v k := by
  rw [halfB, conj_apply, halfA_apply, Equiv.apply_symm_apply]
  simp only [Equiv.symm_apply_eq]
  norm_num [Equiv.swap_apply_def]

theorem halfB_inv_apply (v : Tuple) (k : ℕ) :
    halfB⁻¹ v k = if k = 2 then v 2 - v 0 / 2 - (v 0 % 2) * v 4 else v k := by
  let w := halfB⁻¹ v
  have hw : halfB w = v := by simp [w]
  have h0 := halfB_apply w 0
  have h4 := halfB_apply w 4
  have hk := halfB_apply w k
  rw [hw] at h0 h4 hk
  norm_num at h0 h4
  rw [← h0, ← h4] at hk
  change w k = _
  by_cases h : k = 2
  · subst k
    simp only [if_true] at hk ⊢
    linarith
  · simpa [h] using hk.symm

def step :=
  rot 0 2 * (add 1 2 ^ (-1 : ℤ)) * add 2 1 * halfB⁻¹ *
    (add 0 2 ^ (2 : ℤ)) * (add 0 1 ^ (-2 : ℤ)) * halfA

theorem step_mem : InR step := by
  unfold step
  exact InR.mul (InR.mul (InR.mul (InR.mul (InR.mul (InR.mul
    (rot_mem 0 2) (mem_zpow (add_mem 1 2) (-1))) (add_mem 2 1))
    (InR.inv halfB_mem)) (mem_zpow (add_mem 0 2) 2)) (mem_zpow (add_mem 0 1) (-2))) halfA_mem

theorem step_apply (v : Tuple) (h1 : v 1 = 0) (h4 : v 4 = 0) :
    step v 0 = v 0 / 2 ∧ step v 1 = 0 ∧ step v 4 = 0 ∧ step v 5 = v 5 := by
  have hd : (v 0 - 2 * (v 0 / 2) + 2 * v 2) / 2 = v 2 := by omega
  simp only [step, Equiv.Perm.mul_apply, rot_apply 0 2 (by decide),
    add_zpow 1 2 (by decide), add_apply 2 1 (by decide), halfB_inv_apply,
    add_zpow 0 2 (by decide), add_zpow 0 1 (by decide), halfA_apply]
  norm_num [h1, h4]
  constructor
  · omega
  · omega

theorem step_iter (n : ℕ) (v : Tuple) (h1 : v 1 = 0) (h4 : v 4 = 0)
    (h0 : v 0 ≤ 0) (hb : -(n : ℤ) - 1 ≤ v 0) :
    (step ^ n) v 0 = (if v 0 = 0 then 0 else -1) ∧ (step ^ n) v 5 = v 5 := by
  induction n generalizing v with
  | zero =>
    simp only [pow_zero, Equiv.Perm.coe_one, id_eq, Nat.cast_zero] at *
    constructor
    · split <;> omega
    · trivial
  | succ n ih =>
    obtain ⟨hs0, hs1, hs4, hs5⟩ := step_apply v h1 h4
    have hle : step v 0 ≤ 0 := by omega
    have hbound : -(n : ℤ) - 1 ≤ step v 0 := by
      rw [Nat.cast_succ] at hb
      omega
    obtain ⟨ha, hc⟩ := ih (step v) hs1 hs4 hle hbound
    rw [pow_succ, Equiv.Perm.mul_apply, ha, hc, hs5]
    constructor
    · have he : step v 0 = 0 ↔ v 0 = 0 := by omega
      simp [he]
    · rfl

def prep :=
  (add 2 6 ^ (-1 : ℤ)) * (add 1 2 ^ (-1 : ℤ)) * (add 1 0 ^ (-1 : ℤ)) *
    add 6 2 * expo addBase * add 1 0

theorem prep_mem : InR prep := by
  unfold prep
  exact InR.mul (InR.mul (InR.mul (InR.mul (InR.mul
    (mem_zpow (add_mem 2 6) (-1)) (mem_zpow (add_mem 1 2) (-1)))
    (mem_zpow (add_mem 1 0) (-1))) (add_mem 6 2)) (InR.expo (InR.expo (inc_mem 0)))) (add_mem 1 0)

theorem multBase_apply (v : Tuple) (k : ℕ) :
    expo addBase v k = if k = 2 then v 2 + v 0 * v 1 else v k := by
  cases k with
  | zero => simp [expo_zero]
  | succ k =>
    have h : add 1 0 = addBase := by
      ext w l
      rw [add_apply 1 0 (by decide), addBase_apply]
    rw [← h, expo_succ, add_zpow 1 0 (by decide)]
    by_cases hk : k = 1
    · subst k; simp
    · simp [hk]

theorem prep_apply (z : ℤ) :
    prep (zeroInput z) 0 = z ∧
    prep (zeroInput z) 1 = -(z*z) ∧
    prep (zeroInput z) 2 = 0 ∧
    prep (zeroInput z) 5 = 0 ∧
    prep (zeroInput z) 6 = z*z := by
  simp only [prep, Equiv.Perm.mul_apply, add_zpow 2 6 (by decide),
    add_zpow 1 2 (by decide), add_zpow 1 0 (by decide), add_apply 6 2 (by decide),
    multBase_apply, add_apply 1 0 (by decide), zeroInput]
  norm_num

def loop := conj (Equiv.swap 0 6) (expo step)

theorem loop_mem : InR loop := InR.perm _ (swap_finite _ _) (InR.expo step_mem)

theorem loop_apply (z : ℤ) :
    loop (prep (zeroInput z)) 0 = z ∧
    loop (prep (zeroInput z)) 1 = (if z = 0 then 0 else -1) := by
  obtain ⟨h0,h1,h2,h5,h6⟩ := prep_apply z
  let v := prep (zeroInput z)
  let w : Tuple := fun k => v (Equiv.swap 0 6 (k+1))
  have hw0 : w 0 = -(z*z) := by simpa [w, v, Equiv.swap_apply_def] using h1
  have hw1 : w 1 = 0 := by simpa [w, v, Equiv.swap_apply_def] using h2
  have hw4 : w 4 = 0 := by simpa [w, v, Equiv.swap_apply_def] using h5
  have hw5 : w 5 = z := by simpa [w, v, Equiv.swap_apply_def] using h0
  have hz : 0 ≤ z*z := mul_self_nonneg _
  let n := (z*z).toNat
  have hn : (n : ℤ) = z*z := Int.toNat_of_nonneg hz
  obtain ⟨ha,hb⟩ := step_iter n w hw1 hw4 (by omega) (by omega)
  have hcomp (k : ℕ) : loop v (Equiv.swap 0 6 (k+1)) = (step ^ n) w k := by
    rw [loop, conj_apply, Equiv.symm_apply_apply, expo_succ]
    change (step ^ v (Equiv.swap 0 6 0)) w k = _
    rw [Equiv.swap_apply_left]
    change (step ^ prep (zeroInput z) 6) w k = _
    rw [h6, ← hn, zpow_natCast]
  constructor
  · have hh := hcomp 5
    norm_num [Equiv.swap_apply_def] at hh
    rw [hh, hb, hw5]
  · have hh := hcomp 0
    norm_num [Equiv.swap_apply_def] at hh
    rw [hh, ha, hw0]
    by_cases he : z = 0
    · simp [he]
    · simp [he]

end OMA.Aux_mo_370703

theorem OMA.solution : type_of% @OMA.S_mo_370703.main := by
  open OMA.S_mo_370703 OMA.Aux_mo_370703 in
  refine ⟨inc 1 * loop * prep, InR.mul (InR.mul (inc_mem 1) loop_mem) prep_mem, ?_⟩
  intro z
  obtain ⟨h0, h1⟩ := OMA.Aux_mo_370703.loop_apply z
  simp only [Equiv.Perm.mul_apply, OMA.Aux_mo_370703.inc_apply]
  norm_num [h0,h1]
  split <;> simp_all
