import OMAStatements.S_mo_474196
import Mathlib

-- Problem: mo-474196
-- Upstream: https://mathoverflow.net/questions/474196
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_474196
open OMA.S_mo_474196

abbrev N : Ty := Ty.nat

def tI {α : Ty} : TTerm (Ty.arr α α) :=
  TTerm.app (TTerm.app (TTerm.sComb (α := α) (β := Ty.arr N α) (γ := α)) TTerm.kComb)
    (TTerm.kComb (β := N))

def comp {α β γ : Ty} (f : TTerm (Ty.arr β γ)) (g : TTerm (Ty.arr α β)) : TTerm (Ty.arr α γ) :=
  TTerm.app (TTerm.app TTerm.sComb (TTerm.app TTerm.kComb f)) g

def lift2 {α β γ δ : Ty} (h : TTerm (Ty.arr β (Ty.arr γ δ))) (f : TTerm (Ty.arr α β))
    (g : TTerm (Ty.arr α γ)) : TTerm (Ty.arr α δ) :=
  TTerm.app (TTerm.app TTerm.sComb (TTerm.app (TTerm.app TTerm.sComb (TTerm.app TTerm.kComb h)) f)) g

def lift3 {α β γ δ ε : Ty} (h : TTerm (Ty.arr β (Ty.arr γ (Ty.arr δ ε))))
    (f : TTerm (Ty.arr α β)) (g : TTerm (Ty.arr α γ)) (k : TTerm (Ty.arr α δ)) :
    TTerm (Ty.arr α ε) :=
  TTerm.app (TTerm.app TTerm.sComb (lift2 h f g)) k

def constK {α β : Ty} (c : TTerm α) : TTerm (Ty.arr β α) := TTerm.app TTerm.kComb c

def tAdd : TTerm (Ty.arr N (Ty.arr N N)) :=
  TTerm.app (TTerm.app TTerm.sComb TTerm.natRec) (TTerm.app TTerm.kComb (TTerm.app TTerm.kComb TTerm.succ))

theorem tAdd_eq (a b : Nat) : denoteT tAdd a b = a + b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    show Nat.succ (denoteT tAdd a b) = a + (b + 1)
    rw [ih]; rfl

def tMul : TTerm (Ty.arr N (Ty.arr N N)) :=
  TTerm.app (TTerm.app TTerm.sComb (constK (TTerm.app TTerm.natRec TTerm.zero))) (comp TTerm.kComb tAdd)

theorem tMul_eq (a b : Nat) : denoteT tMul a b = a * b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    show denoteT tAdd a (denoteT tMul a b) = a * (b + 1)
    rw [tAdd_eq, ih, Nat.mul_succ, Nat.add_comm]

def tPow2 : TTerm (Ty.arr N N) :=
  TTerm.app (TTerm.app TTerm.natRec (TTerm.app TTerm.succ TTerm.zero))
    (TTerm.app TTerm.kComb (TTerm.app (TTerm.app TTerm.sComb tAdd) tI))

theorem tPow2_eq (n : Nat) : denoteT tPow2 n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show denoteT tAdd (denoteT tPow2 n) (denoteT tPow2 n) = 2 ^ (n + 1)
    rw [tAdd_eq, ih, pow_succ]; ring

def tPred : TTerm (Ty.arr N N) := TTerm.app (TTerm.app TTerm.natRec TTerm.zero) TTerm.kComb

theorem tPred_eq (n : Nat) : denoteT tPred n = n - 1 := by
  cases n with
  | zero => rfl
  | succ n => rfl

def tSub : TTerm (Ty.arr N (Ty.arr N N)) :=
  TTerm.app (TTerm.app TTerm.sComb TTerm.natRec) (TTerm.app TTerm.kComb (TTerm.app TTerm.kComb tPred))

theorem tSub_eq (a b : Nat) : denoteT tSub a b = a - b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    show denoteT tPred (denoteT tSub a b) = a - (b + 1)
    rw [tPred_eq, ih]; exact (Nat.sub_add_eq a b 1).symm

def tMin : TTerm (Ty.arr N (Ty.arr N N)) :=
  TTerm.app (TTerm.app TTerm.sComb (comp TTerm.sComb (comp TTerm.kComb tSub))) tSub

theorem tMin_eq (a b : Nat) : denoteT tMin a b = min a b := by
  show denoteT tSub a (denoteT tSub a b) = min a b
  rw [tSub_eq, tSub_eq]; exact Nat.sub_sub_eq_min a b

def tH (cB cs : TTerm (Ty.arr N N)) : TTerm (Ty.arr N (Ty.arr N (Ty.arr N N))) :=
  comp TTerm.kComb
    (TTerm.app (TTerm.app TTerm.sComb (comp TTerm.sComb (comp TTerm.kComb (comp tMin cB)))) (constK cs))

theorem tH_eq (cB cs : TTerm (Ty.arr N N)) (x m acc : Nat) :
    denoteT (tH cB cs) x m acc = min (denoteT cB x) (denoteT cs acc) := by
  show denoteT tMin (denoteT cB x) (denoteT cs acc) = _
  rw [tMin_eq]

def compile : ElemTerm → TTerm (Ty.arr N N)
  | .var0 => tI
  | .zero => constK TTerm.zero
  | .succ t => comp TTerm.succ (compile t)
  | .add t₁ t₂ => lift2 tAdd (compile t₁) (compile t₂)
  | .mul t₁ t₂ => lift2 tMul (compile t₁) (compile t₂)
  | .pow2 t => comp tPow2 (compile t)
  | .bRec b s B n => lift3 TTerm.natRec (lift2 tMin (compile b) (compile B))
      (tH (compile B) (compile s)) (compile n)

theorem rec_eq (b B : Nat) (s : Nat → Nat) (n : Nat) :
    Nat.rec (motive := fun _ => Nat) (min b B) (fun _ acc => min B (s acc)) n =
      boundedRec b (fun _ acc => s acc) B n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show min B (s (Nat.rec (motive := fun _ => Nat) (min b B) (fun _ acc => min B (s acc)) n)) =
      min (s (boundedRec b (fun _ acc => s acc) B n)) B
    rw [ih, Nat.min_comm]

theorem compile_eq (t : ElemTerm) : ∀ x, denoteT (compile t) x = evalElem t x := by
  induction t with
  | var0 => intro x; rfl
  | zero => intro x; rfl
  | succ t ih =>
    intro x
    show Nat.succ (denoteT (compile t) x) = evalElem t x + 1
    rw [ih]
  | add t₁ t₂ ih₁ ih₂ =>
    intro x
    show denoteT tAdd (denoteT (compile t₁) x) (denoteT (compile t₂) x) = _
    rw [tAdd_eq, ih₁, ih₂]; rfl
  | mul t₁ t₂ ih₁ ih₂ =>
    intro x
    show denoteT tMul (denoteT (compile t₁) x) (denoteT (compile t₂) x) = _
    rw [tMul_eq, ih₁, ih₂]; rfl
  | pow2 t ih =>
    intro x
    show denoteT tPow2 (denoteT (compile t) x) = _
    rw [tPow2_eq, ih]; rfl
  | bRec b s B n ihb ihs ihB ihn =>
    intro x
    show Nat.rec (motive := fun _ => Nat) (denoteT tMin (denoteT (compile b) x) (denoteT (compile B) x))
      (fun m acc => denoteT (tH (compile B) (compile s)) x m acc) (denoteT (compile n) x) = _
    simp only [tH_eq, tMin_eq, ihb, ihs, ihB, ihn]
    rw [rec_eq]
    rfl

def tF : TTerm (Ty.arr (Ty.arr N N) (Ty.arr N N)) :=
  TTerm.app (TTerm.app TTerm.sComb
    (comp TTerm.natRec (TTerm.app (TTerm.app TTerm.sComb tI) (constK (TTerm.app TTerm.succ TTerm.zero)))))
    TTerm.kComb

def tAck : TTerm (Ty.arr N (Ty.arr N N)) := TTerm.app (TTerm.app TTerm.natRec TTerm.succ) (TTerm.app TTerm.kComb tF)

theorem tAck_eq : ∀ x y : Nat, denoteT tAck x y = OMA.S_mo_474196.ack x y := by
  intro x
  induction x with
  | zero =>
    intro y
    show Nat.succ y = _
    simp [OMA.S_mo_474196.ack]
  | succ x ih =>
    intro y
    induction y with
    | zero =>
      show denoteT tAck x 1 = _
      rw [ih]
      simp [OMA.S_mo_474196.ack]
    | succ y ihy =>
      show denoteT tAck x (denoteT tAck (x + 1) y) = _
      rw [ihy, ih]
      simp [OMA.S_mo_474196.ack]

theorem ack_eq : ∀ x y : Nat, OMA.S_mo_474196.ack x y = _root_.ack x y := by
  intro x
  induction x with
  | zero => intro y; simp [OMA.S_mo_474196.ack, ack_zero]
  | succ x ih =>
    intro y
    induction y with
    | zero => simp [OMA.S_mo_474196.ack, ack_succ_zero, ih]
    | succ y ihy => simp [OMA.S_mo_474196.ack, ack_succ_succ, ih, ihy]

theorem two_mul_le (n : Nat) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · have : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h
      rw [pow_succ]; omega

theorem le_tower (k y : Nat) : y ≤ tower k y := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact le_trans ih (le_of_lt (Nat.lt_two_pow_self))

theorem tower_mono_right (k : Nat) {y y' : Nat} (h : y ≤ y') : tower k y ≤ tower k y' := by
  induction k with
  | zero => exact h
  | succ k ih => exact Nat.pow_le_pow_right (by norm_num) ih

theorem tower_le_succ (k y : Nat) : tower k y ≤ tower (k + 1) y :=
  le_of_lt (Nat.lt_two_pow_self)

theorem tower_mono {k k' y y' : Nat} (hk : k ≤ k') (hy : y ≤ y') : tower k y ≤ tower k' y' := by
  induction hk with
  | refl => exact tower_mono_right k hy
  | step _ ih => exact le_trans ih (tower_le_succ _ _)

theorem tower_succ_le (k y : Nat) : tower k y + 1 ≤ tower k (y + 1) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    show 2 ^ tower k y + 1 ≤ 2 ^ tower k (y + 1)
    calc 2 ^ tower k y + 1 ≤ 2 ^ (tower k y + 1) := by
          rw [pow_succ]; have := Nat.one_le_two_pow (n := tower k y); omega
      _ ≤ 2 ^ tower k (y + 1) := Nat.pow_le_pow_right (by norm_num) ih

theorem boundedRec_le (b B : Nat) (s : Nat → Nat → Nat) (n : Nat) : boundedRec b s B n ≤ B := by
  cases n with
  | zero => exact min_le_right _ _
  | succ n => exact min_le_right _ _

theorem elem_bound (t : ElemTerm) : ∃ k c : Nat, ∀ x : Nat, evalElem t x ≤ tower k (x + c) := by
  induction t with
  | var0 => exact ⟨0, 0, fun x => le_rfl⟩
  | zero => exact ⟨0, 0, fun x => Nat.zero_le _⟩
  | succ t ih =>
    obtain ⟨k, c, h⟩ := ih
    refine ⟨k, c + 1, fun x => ?_⟩
    show evalElem t x + 1 ≤ _
    calc evalElem t x + 1 ≤ tower k (x + c) + 1 := by have := h x; omega
      _ ≤ tower k (x + c + 1) := tower_succ_le _ _
      _ = tower k (x + (c + 1)) := by rw [Nat.add_assoc]
  | add t₁ t₂ ih₁ ih₂ =>
    obtain ⟨k₁, c₁, h₁⟩ := ih₁
    obtain ⟨k₂, c₂, h₂⟩ := ih₂
    refine ⟨max k₁ k₂ + 1, max c₁ c₂, fun x => ?_⟩
    show evalElem t₁ x + evalElem t₂ x ≤ 2 ^ tower (max k₁ k₂) (x + max c₁ c₂)
    have a1 : evalElem t₁ x ≤ tower (max k₁ k₂) (x + max c₁ c₂) :=
      le_trans (h₁ x) (tower_mono (le_max_left _ _) (by omega))
    have a2 : evalElem t₂ x ≤ tower (max k₁ k₂) (x + max c₁ c₂) :=
      le_trans (h₂ x) (tower_mono (le_max_right _ _) (by omega))
    have := two_mul_le (tower (max k₁ k₂) (x + max c₁ c₂))
    omega
  | mul t₁ t₂ ih₁ ih₂ =>
    obtain ⟨k₁, c₁, h₁⟩ := ih₁
    obtain ⟨k₂, c₂, h₂⟩ := ih₂
    refine ⟨max k₁ k₂ + 2, max c₁ c₂, fun x => ?_⟩
    show evalElem t₁ x * evalElem t₂ x ≤ 2 ^ 2 ^ tower (max k₁ k₂) (x + max c₁ c₂)
    set T := tower (max k₁ k₂) (x + max c₁ c₂)
    have a1 : evalElem t₁ x ≤ T := le_trans (h₁ x) (tower_mono (le_max_left _ _) (by omega))
    have a2 : evalElem t₂ x ≤ T := le_trans (h₂ x) (tower_mono (le_max_right _ _) (by omega))
    calc evalElem t₁ x * evalElem t₂ x ≤ T * T := Nat.mul_le_mul a1 a2
      _ ≤ 2 ^ T * 2 ^ T := Nat.mul_le_mul (le_of_lt Nat.lt_two_pow_self) (le_of_lt Nat.lt_two_pow_self)
      _ = 2 ^ (2 * T) := by rw [← pow_add, two_mul]
      _ ≤ 2 ^ 2 ^ T := Nat.pow_le_pow_right (by norm_num) (two_mul_le T)
  | pow2 t ih =>
    obtain ⟨k, c, h⟩ := ih
    exact ⟨k + 1, c, fun x => Nat.pow_le_pow_right (by norm_num) (h x)⟩
  | bRec b s B n _ _ ihB _ =>
    obtain ⟨k, c, h⟩ := ihB
    exact ⟨k, c, fun x => le_trans (boundedRec_le _ _ _ _) (h x)⟩

theorem tower_lt_ack (k c : Nat) : ∃ m, ∀ y, tower k (y + c) < _root_.ack m y := by
  induction k with
  | zero => exact ⟨c, fun y => by have := add_lt_ack c y; show y + c < _; omega⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨max 3 m + 2, fun y => ?_⟩
    have h2 : ∀ n, 2 ^ n ≤ _root_.ack 3 n := by
      intro n
      rw [ack_three, pow_add]
      have := Nat.one_le_two_pow (n := n)
      norm_num
      omega
    calc tower (k + 1) (y + c) = 2 ^ tower k (y + c) := rfl
      _ ≤ _root_.ack 3 (tower k (y + c)) := h2 _
      _ < _root_.ack 3 (_root_.ack m y) := ack_strictMono_right 3 (hm y)
      _ < _root_.ack (max 3 m + 2) y := ack_ack_lt_ack_max_add_two 3 m y

end OMA.Aux_mo_474196

theorem OMA.solution : type_of% @OMA.S_mo_474196.main := by
  open OMA.S_mo_474196 OMA.Aux_mo_474196 in
  refine ⟨⟨elem_bound, fun t => ⟨compile t, compile_eq t⟩,
    ⟨TTerm.app (TTerm.app TTerm.sComb tAck) tI, fun x => tAck_eq x x⟩, ?_⟩,
    ⟨compile elemDoubleExp, fun x => ⟨compile_eq _ x, rfl⟩⟩, ?_⟩
  · intro k c
    obtain ⟨m, hm⟩ := tower_lt_ack k c
    exact ⟨m, by rw [ack_eq]; exact hm m⟩
  · rintro ⟨t, ht⟩
    obtain ⟨k, c, hb⟩ := elem_bound t
    obtain ⟨m, hm⟩ := tower_lt_ack k c
    have h1 := hb m
    rw [ht m, ack_eq] at h1
    exact absurd (hm m) (not_lt.mpr h1)
