import OMAStatements.S_mo_362247
import Mathlib

-- Problem: mo-362247
-- Upstream: https://mathoverflow.net/questions/362247
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Pmo362247
open OMA.S_mo_362247

theorem addMod_assoc' {n : Nat} (hn : 0 < n) (a b c : Fin n) :
    addMod hn (addMod hn a b) c = addMod hn a (addMod hn b c) := by
  apply Fin.ext
  simp [addMod, Nat.add_assoc]

theorem addMod_zero_left' {n : Nat} (hn : 0 < n) (a : Fin n) : addMod hn ⟨0, hn⟩ a = a := by
  apply Fin.ext
  simp [addMod, Nat.mod_eq_of_lt a.isLt]

theorem addMod_zero_right' {n : Nat} (hn : 0 < n) (a : Fin n) : addMod hn a ⟨0, hn⟩ = a := by
  apply Fin.ext
  simp [addMod, Nat.mod_eq_of_lt a.isLt]

theorem negMod_zero' {n : Nat} (hn : 0 < n) : negMod hn ⟨0, hn⟩ = ⟨0, hn⟩ := by
  apply Fin.ext
  show (n - 0) % n = 0
  rw [Nat.sub_zero, Nat.mod_self]

theorem addMod_one_ne {n : Nat} (hn : 0 < n) (h2 : 2 ≤ n) (v : Fin n) :
    addMod hn ⟨1, h2⟩ v ≠ v := by
  intro h
  have h' : (1 + v.val) % n = v.val := congrArg Fin.val h
  have hv := v.isLt
  by_cases hlt : 1 + v.val < n
  · rw [Nat.mod_eq_of_lt hlt] at h'
    omega
  · have e : 1 + v.val = n := by omega
    rw [e, Nat.mod_self] at h'
    omega

theorem evalList_append' {n k : Nat} (hn : 0 < n) (L₁ L₂ : List ((Fin k → Int) × Fin n))
    (x : Fin k → Int) :
    evalList hn (L₁ ++ L₂) x = addMod hn (evalList hn L₁ x) (evalList hn L₂ x) := by
  induction L₁ with
  | nil => exact (addMod_zero_left' hn _).symm
  | cons p rest ih =>
    rcases p with ⟨y, a⟩
    simp only [List.cons_append, evalList]
    by_cases h : ∀ i : Fin k, y i = x i
    · rw [if_pos h, if_pos h, ih, addMod_assoc']
    · rw [if_neg h, if_neg h, ih]

theorem evalList_map_shift' {n k : Nat} (hn : 0 < n) (t : Fin k → Int)
    (L : List ((Fin k → Int) × Fin n)) (x : Fin k → Int) :
    evalList hn (L.map fun p => (fun i => p.1 i + t i, p.2)) x =
      evalList hn L (fun i => x i - t i) := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨y, a⟩
    simp only [List.map_cons, evalList]
    have heq : (∀ i : Fin k, y i + t i = x i) ↔ (∀ i : Fin k, y i = x i - t i) := by
      constructor
      · intro h i; have := h i; omega
      · intro h i; have := h i; omega
    by_cases h : ∀ i : Fin k, y i = x i - t i
    · rw [if_pos (heq.mpr h), if_pos h, ih]
    · rw [if_neg (fun hh => h (heq.mp hh)), if_neg h, ih]

theorem evalList_map_neg' {n k : Nat} (hn : 0 < n) (L : List ((Fin k → Int) × Fin n))
    (x : Fin k → Int) :
    evalList hn (L.map fun p => (p.1, negMod hn p.2)) x = negMod hn (evalList hn L x) := by
  induction L with
  | nil =>
    apply Fin.ext
    simp [evalList, negMod]
  | cons p rest ih =>
    rcases p with ⟨y, a⟩
    simp only [List.map_cons, evalList]
    by_cases h : ∀ i : Fin k, y i = x i
    · rw [if_pos h, if_pos h, ih]
      apply Fin.ext
      dsimp [addMod, negMod]
      have ha : a.val < n := a.isLt
      have hb : (evalList hn rest x).val < n := (evalList hn rest x).isLt
      rw [Nat.mod_add_mod, Nat.add_mod_mod]
      by_cases hlt : a.val + (evalList hn rest x).val < n
      · rw [Nat.mod_eq_of_lt hlt]
        have h1 : n - a.val + (n - (evalList hn rest x).val) =
            (n - (a.val + (evalList hn rest x).val)) + n := by omega
        rw [h1, Nat.add_mod_right]
      · have hsub : (a.val + (evalList hn rest x).val) % n =
            a.val + (evalList hn rest x).val - n := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hsub]
        have h1 : n - a.val + (n - (evalList hn rest x).val) =
            n - (a.val + (evalList hn rest x).val - n) := by omega
        rw [h1]
    · rw [if_neg h, if_neg h, ih]

theorem evalList_far {n k : Nat} (hn : 0 < n) (L : List ((Fin k → Int) × Fin n)) (i0 : Fin k) :
    ∃ M : Int, ∀ y : Fin k → Int, M < y i0 → evalList hn L y = ⟨0, hn⟩ := by
  induction L with
  | nil => exact ⟨0, fun _ _ => rfl⟩
  | cons p rest ih =>
    obtain ⟨M, hM⟩ := ih
    rcases p with ⟨q, a⟩
    refine ⟨max M (q i0), fun y hy => ?_⟩
    have h1 := Int.le_max_left M (q i0)
    have h3 := Int.le_max_right M (q i0)
    simp only [evalList]
    rw [if_neg (show ¬ ∀ i : Fin k, q i = y i from fun h => by have := h i0; omega)]
    exact hM y (by omega)

def ev {n k : Nat} {hn : 0 < n} (g : RestrictedWreath n k hn) (x : Fin k → Int) : Fin n :=
  Quot.lift (fun L => evalList hn L x) (fun _ _ h => h x) g.lamp

def sh {n k : Nat} (hn : 0 < n) (s : Fin k → Int) : RestrictedWreath n k hn :=
  ⟨Quot.mk (lampEquiv n k hn) [], s⟩

def delta {n k : Nat} (hn : 0 < n) (v : Fin n) : RestrictedWreath n k hn :=
  ⟨Quot.mk (lampEquiv n k hn) [((fun _ => (0 : Int)), v)], fun _ => 0⟩

theorem ev_mul {n k : Nat} {hn : 0 < n} (a b : RestrictedWreath n k hn) (x : Fin k → Int) :
    ev (a * b) x = addMod hn (ev a x) (ev b (fun i => x i - a.shift i)) := by
  rcases a with ⟨la, sa⟩
  rcases b with ⟨lb, sb⟩
  obtain ⟨La, rfl⟩ := Quot.exists_rep la
  obtain ⟨Lb, rfl⟩ := Quot.exists_rep lb
  show evalList hn (La ++ Lb.map fun p => (fun i => p.1 i + sa i, p.2)) x =
    addMod hn (evalList hn La x) (evalList hn Lb (fun i => x i - sa i))
  rw [evalList_append', evalList_map_shift']

theorem ev_inv {n k : Nat} {hn : 0 < n} (a : RestrictedWreath n k hn) (x : Fin k → Int) :
    ev a⁻¹ x = negMod hn (ev a (fun i => x i + a.shift i)) := by
  rcases a with ⟨la, sa⟩
  obtain ⟨La, rfl⟩ := Quot.exists_rep la
  show evalList hn ((La.map fun p => (p.1, negMod hn p.2)).map
      fun p => (fun i => p.1 i + -sa i, p.2)) x =
    negMod hn (evalList hn La (fun i => x i + sa i))
  rw [evalList_map_shift' hn (fun i => -sa i), evalList_map_neg']
  apply congrArg (fun y => negMod hn (evalList hn La y))
  funext i
  show x i - -sa i = x i + sa i
  omega

theorem shift_mul {n k : Nat} {hn : 0 < n} (a b : RestrictedWreath n k hn) :
    (a * b).shift = fun i => a.shift i + b.shift i := rfl

theorem shift_one {n k : Nat} {hn : 0 < n} :
    (1 : RestrictedWreath n k hn).shift = fun _ => 0 := rfl

theorem ev_one {n k : Nat} {hn : 0 < n} (x : Fin k → Int) :
    ev (1 : RestrictedWreath n k hn) x = ⟨0, hn⟩ := rfl

theorem ev_sh {n k : Nat} {hn : 0 < n} (s x : Fin k → Int) :
    ev (sh hn s) x = ⟨0, hn⟩ := rfl

theorem ev_congr {n k : Nat} {hn : 0 < n} (g : RestrictedWreath n k hn) {x y : Fin k → Int}
    (h : ∀ i, x i = y i) : ev g x = ev g y :=
  congrArg (ev g) (funext h)

theorem ext_ev {n k : Nat} {hn : 0 < n} {a b : RestrictedWreath n k hn}
    (h1 : ∀ x, ev a x = ev b x) (h2 : a.shift = b.shift) : a = b := by
  rcases a with ⟨la, sa⟩
  rcases b with ⟨lb, sb⟩
  obtain ⟨La, rfl⟩ := Quot.exists_rep la
  obtain ⟨Lb, rfl⟩ := Quot.exists_rep lb
  have h2' : sa = sb := h2
  subst h2'
  have h3 : Quot.mk (lampEquiv n k hn) La = Quot.mk (lampEquiv n k hn) Lb := Quot.sound h1
  rw [h3]

theorem ev_delta_pos {n k : Nat} (hn : 0 < n) (v : Fin n) (x : Fin k → Int)
    (h : ∀ i, x i = 0) : ev (delta hn v) x = v := by
  show evalList hn [((fun _ => (0 : Int)), v)] x = v
  simp only [evalList]
  exact (if_pos (show ∀ i : Fin k, (0 : Int) = x i from fun i => (h i).symm)).trans
    (addMod_zero_right' hn v)

theorem ev_delta_ne {n k : Nat} (hn : 0 < n) (v : Fin n) (x : Fin k → Int)
    (h : ¬ ∀ i, x i = 0) : ev (delta hn v) x = ⟨0, hn⟩ := by
  show evalList hn [((fun _ => (0 : Int)), v)] x = ⟨0, hn⟩
  simp only [evalList]
  exact if_neg (show ¬ ∀ i : Fin k, (0 : Int) = x i from fun h' => h (fun i => (h' i).symm))

theorem ev_comm {n k : Nat} {hn : 0 < n} (g : RestrictedWreath n k hn) (s x : Fin k → Int) :
    ev (g * sh hn s * g⁻¹ * (sh hn s)⁻¹) x =
      addMod hn (ev g x) (negMod hn (ev g (fun i => x i - s i))) := by
  rw [ev_mul, ev_mul, ev_mul, ev_inv, ev_inv, ev_sh, ev_sh, negMod_zero', addMod_zero_right',
    addMod_zero_right']
  apply congrArg (fun v => addMod hn (ev g x) (negMod hn (ev g v)))
  funext i
  show x i - (g.shift i + s i) + g.shift i = x i - s i
  omega

theorem center_trivial {n k : Nat} {hn : 0 < n} (h2 : 2 ≤ n) (hk : 1 ≤ k)
    (z : RestrictedWreath n k hn) (hz : ∀ g : RestrictedWreath n k hn, z * g = g * z) :
    z = 1 := by
  have hs : ∀ i, z.shift i = 0 := by
    refine Classical.byContradiction fun hc => ?_
    have hne : ¬ ∀ i : Fin k, (0 : Int) - z.shift i = 0 :=
      fun h => hc (fun i => by have := h i; omega)
    have e1 : ev (z * delta hn ⟨1, h2⟩) (fun _ => 0) = ev z (fun _ => 0) := by
      rw [ev_mul, ev_delta_ne hn _ (fun i => (0 : Int) - z.shift i) hne]
      all_goals exact addMod_zero_right' hn _
    have e2 : ev (delta hn ⟨1, h2⟩ * z) (fun _ => 0) =
        addMod hn ⟨1, h2⟩ (ev z (fun _ => 0)) := by
      rw [ev_mul, ev_delta_pos hn _ (fun _ => (0 : Int)) (fun _ => rfl)]
      all_goals exact congrArg (addMod hn ⟨1, h2⟩) (ev_congr z (fun i => by
        show (0 : Int) - 0 = 0
        omega))
    rw [hz, e2] at e1
    exact addMod_one_ne hn h2 _ e1
  have hinv : ∀ x s : Fin k → Int, ev z x = ev z (fun i => x i - s i) := by
    intro x s
    have e1 : ev (z * sh hn s) x = ev z x := by
      rw [ev_mul, ev_sh]
      all_goals exact addMod_zero_right' hn _
    have e2 : ev (sh hn s * z) x = ev z (fun i => x i - s i) := by
      rw [ev_mul, ev_sh]
      all_goals exact addMod_zero_left' hn _
    rw [← e1, hz, e2]
  have hzero : ∀ x, ev z x = ⟨0, hn⟩ := by
    obtain ⟨y, hy⟩ : ∃ y, ev z y = ⟨0, hn⟩ := by
      rcases z with ⟨lz, sz⟩
      obtain ⟨L, rfl⟩ := Quot.exists_rep lz
      obtain ⟨M, hM⟩ := evalList_far hn L ⟨0, hk⟩
      exact ⟨fun _ => M + 1, hM _ (by show M < M + 1; omega)⟩
    intro x
    have e3 : ev z (fun i => x i - (x i - y i)) = ev z y :=
      ev_congr z (fun i => by show x i - (x i - y i) = y i; omega)
    exact ((hinv x (fun i => x i - y i)).trans e3).trans hy
  exact ext_ev (fun x => (hzero x).trans (ev_one x).symm) (funext hs)

theorem pow_delta {n k : Nat} (hn : 0 < n) (h2 : 2 ≤ n) (m : Nat) :
    ((delta hn ⟨1, h2⟩ : RestrictedWreath n k hn) ^ m).shift = (fun _ => 0) ∧
    ∀ x : Fin k → Int, ev ((delta hn ⟨1, h2⟩ : RestrictedWreath n k hn) ^ m) x =
      if ∀ i, x i = 0 then ⟨m % n, Nat.mod_lt _ hn⟩ else ⟨0, hn⟩ := by
  induction m with
  | zero =>
    refine ⟨(congrArg RestrictedWreath.shift (pow_zero _)).trans shift_one, fun x => ?_⟩
    rw [pow_zero, ev_one]
    by_cases hx : ∀ i, x i = 0
    · rw [if_pos hx]
      all_goals exact Fin.ext (Nat.zero_mod n).symm
    · rw [if_neg hx]
  | succ m ih =>
    have hs : ((delta hn ⟨1, h2⟩ : RestrictedWreath n k hn) ^ m).shift = fun _ => 0 := ih.1
    refine ⟨?_, fun x => ?_⟩
    · rw [pow_succ, shift_mul, hs]
      all_goals (funext i; show (0 : Int) + 0 = 0; omega)
    · have hq : ev ((delta hn ⟨1, h2⟩ : RestrictedWreath n k hn) ^ m * delta hn ⟨1, h2⟩) x =
          addMod hn (ev ((delta hn ⟨1, h2⟩ : RestrictedWreath n k hn) ^ m) x)
            (ev (delta hn ⟨1, h2⟩ : RestrictedWreath n k hn) x) := by
        rw [ev_mul]
        apply congrArg (addMod hn _)
        apply ev_congr
        intro i
        rw [hs]
        all_goals (show x i - 0 = x i; omega)
      rw [pow_succ, hq, ih.2 x]
      by_cases hx : ∀ i, x i = 0
      · rw [if_pos hx, if_pos hx, ev_delta_pos hn _ x hx]
        all_goals exact Fin.ext (Nat.mod_add_mod m n 1)
      · rw [if_neg hx, if_neg hx, ev_delta_ne hn _ x hx]
        all_goals exact addMod_zero_left' hn _

theorem pow_n {n k : Nat} (hn : 0 < n) (h2 : 2 ≤ n) :
    (delta hn ⟨1, h2⟩ : RestrictedWreath n k hn) ^ n = 1 := by
  apply ext_ev
  · intro x
    rw [(pow_delta (k := k) hn h2 n).2 x, ev_one]
    by_cases hx : ∀ i, x i = 0
    · rw [if_pos hx]
      all_goals exact Fin.ext (Nat.mod_self n)
    · rw [if_neg hx]
  · exact (pow_delta hn h2 n).1.trans shift_one.symm

theorem pow_ne {n k : Nat} (hn : 0 < n) (h2 : 2 ≤ n) (m : Nat) (hm1 : 0 < m) (hm2 : m < n) :
    (delta hn ⟨1, h2⟩ : RestrictedWreath n k hn) ^ m ≠ 1 := by
  intro h
  have e : ev ((delta hn ⟨1, h2⟩ : RestrictedWreath n k hn) ^ m) (fun _ => (0 : Int)) =
      ⟨m % n, Nat.mod_lt _ hn⟩ := by
    rw [(pow_delta (k := k) hn h2 m).2]
    exact if_pos (by intro _; rfl)
  rw [h, ev_one] at e
  have e' : 0 = m % n := congrArg Fin.val e
  rw [Nat.mod_eq_of_lt hm2] at e'
  omega

def eZ {k : Nat} : Fin k → Int := fun i => if i.val = 0 then 1 else 0

theorem not_nil {n k : Nat} {hn : 0 < n} (h2 : 2 ≤ n) (hk : 1 ≤ k) :
    ¬ IsNilpotentGroup (RestrictedWreath n k hn) := by
  rintro ⟨c, hc⟩
  have he : (eZ : Fin k → Int) ⟨0, hk⟩ = 1 := if_pos rfl
  have key : ∀ m : Nat, ∃ g : RestrictedWreath n k hn, LowerCentral m g ∧
      ev g (fun _ => 0) = ⟨1, h2⟩ ∧ ∀ x : Fin k → Int, x ⟨0, hk⟩ < 0 → ev g x = ⟨0, hn⟩ := by
    intro m
    induction m with
    | zero =>
      refine ⟨delta hn ⟨1, h2⟩, LowerCentral.base _, ev_delta_pos hn _ _ (fun _ => rfl),
        fun x hx => ev_delta_ne hn _ x (fun h => ?_)⟩
      have := h ⟨0, hk⟩
      omega
    | succ m ih =>
      obtain ⟨g, hg, h0, hneg⟩ := ih
      refine ⟨g * sh hn eZ * g⁻¹ * (sh hn eZ)⁻¹, LowerCentral.comm hg _, ?_, ?_⟩
      · rw [ev_comm, h0, hneg (fun i => 0 - (eZ : Fin k → Int) i)
          (by show (0 : Int) - (eZ : Fin k → Int) ⟨0, hk⟩ < 0; omega), negMod_zero']
        all_goals exact addMod_zero_right' hn _
      · intro x hx
        rw [ev_comm, hneg x hx, hneg (fun i => x i - (eZ : Fin k → Int) i)
          (by show x ⟨0, hk⟩ - (eZ : Fin k → Int) ⟨0, hk⟩ < 0; omega), negMod_zero']
        all_goals exact addMod_zero_left' hn _
  obtain ⟨g, hg, h0, -⟩ := key c
  rw [hc g hg, ev_one] at h0
  have h3 : (0 : Nat) = 1 := congrArg Fin.val h0
  omega

def psi {k : Nat} (n : Nat) (s : Fin k → Int) : Fin k → Int :=
  fun i => if i.val = 0 then s i - (n : Int) * s i else 0

def tv {k : Nat} (n : Nat) (x y : Fin k → Int) : Fin k → Int :=
  fun i => if i.val = 0 then y i / (n : Int) - x i / (n : Int) else y i - x i

def phi {n k : Nat} (hn : 0 < n) : RestrictedWreath n k hn →* RestrictedWreath n k hn where
  toFun g := sh hn (psi n g.shift)
  map_one' := by
    apply ext_ev
    · intro x
      rfl
    · funext i
      show (if i.val = 0 then (0 : Int) - (n : Int) * 0 else 0) = 0
      by_cases hi : i.val = 0
      · rw [if_pos hi]
        all_goals omega
      · rw [if_neg hi]
  map_mul' a b := by
    apply ext_ev
    · intro x
      rw [ev_mul]
      exact (addMod_zero_left' hn _).symm
    · funext i
      show psi n (fun i => a.shift i + b.shift i) i = psi n a.shift i + psi n b.shift i
      by_cases hi : i.val = 0
      · have e1 : psi n (fun i => a.shift i + b.shift i) i =
            (a.shift i + b.shift i) - (n : Int) * (a.shift i + b.shift i) := if_pos hi
        have e2 : psi n a.shift i = a.shift i - (n : Int) * a.shift i := if_pos hi
        have e3 : psi n b.shift i = b.shift i - (n : Int) * b.shift i := if_pos hi
        rw [Int.mul_add] at e1
        omega
      · have e1 : psi n (fun i => a.shift i + b.shift i) i = 0 := if_neg hi
        have e2 : psi n a.shift i = 0 := if_neg hi
        have e3 : psi n b.shift i = 0 := if_neg hi
        omega

def cls {n k : Nat} (hn : 0 < n) (hk : 1 ≤ k) (g : RestrictedWreath n k hn) : Fin n :=
  ⟨(g.shift ⟨0, hk⟩ % (n : Int)).toNat, by
    have h1 := Int.emod_nonneg (g.shift ⟨0, hk⟩) (b := (n : Int)) (by omega)
    have h2 := Int.emod_lt_of_pos (g.shift ⟨0, hk⟩) (b := (n : Int)) (by omega)
    have h3 := Int.toNat_of_nonneg h1
    omega⟩

def rep {n k : Nat} (hn : 0 < n) (r : Fin n) : RestrictedWreath n k hn :=
  sh hn (fun i => if i.val = 0 then (r.val : Int) else 0)

theorem cls_rep {n k : Nat} (hn : 0 < n) (hk : 1 ≤ k) (r : Fin n) :
    cls hn hk (rep hn r : RestrictedWreath n k hn) = r := by
  apply Fin.ext
  have e : (rep hn r : RestrictedWreath n k hn).shift ⟨0, hk⟩ = (r.val : Int) := by
    show (if (⟨0, hk⟩ : Fin k).val = 0 then (r.val : Int) else 0) = r.val
    exact if_pos rfl
  have hr := r.isLt
  have e3 : (rep hn r : RestrictedWreath n k hn).shift ⟨0, hk⟩ % (n : Int) = (r.val : Int) := by
    rw [e]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  show ((rep hn r : RestrictedWreath n k hn).shift ⟨0, hk⟩ % (n : Int)).toNat = r.val
  exact (congrArg Int.toNat e3).trans rfl

def uz {n k : Nat} (hn : 0 < n) (h2 : 2 ≤ n) : UnrestrictedWreath n k hn :=
  ⟨fun _ => ⟨1, h2⟩, fun _ => 0⟩

theorem uz_ne {n k : Nat} (hn : 0 < n) (h2 : 2 ≤ n) :
    (uz hn h2 : UnrestrictedWreath n k hn) ≠ 1 := by
  intro h
  have e := congrArg (fun w : UnrestrictedWreath n k hn => (w.lamp (fun _ => 0)).val) h
  have e' : (1 : Nat) = 0 := e
  omega

theorem uz_comm {n k : Nat} (hn : 0 < n) (h2 : 2 ≤ n) (g : UnrestrictedWreath n k hn) :
    uz hn h2 * g = g * uz hn h2 := by
  rcases g with ⟨lg, sg⟩
  show UnrestrictedWreath.mk (fun x => addMod hn ⟨1, h2⟩ (lg (fun i => x i - 0)))
      (fun i => 0 + sg i) =
    UnrestrictedWreath.mk (fun x => addMod hn (lg x) ⟨1, h2⟩) (fun i => sg i + 0)
  congr 1
  · funext x
    have hx : lg (fun i => x i - 0) = lg x :=
      congrArg lg (funext fun i => by show x i - 0 = x i; omega)
    rw [hx]
    apply Fin.ext
    show (1 + (lg x).val) % n = ((lg x).val + 1) % n
    rw [Nat.add_comm 1 (lg x).val]
  · funext i
    omega

end OMA.Pmo362247

open OMA.S_mo_362247 OMA.Pmo362247

theorem OMA.solution : type_of% @OMA.S_mo_362247.main := by
  intro n k h2 hk hn0
  refine ⟨fun z hz => center_trivial h2 hk z hz,
    ⟨not_nil h2 hk, delta hn0 ⟨1, h2⟩, pow_n hn0 h2,
      fun m hm1 hm2 => pow_ne hn0 h2 m hm1 hm2⟩, ?_, ?_, ?_⟩
  · refine ⟨fun i => sh hn0 (fun _ => i), fun i j h => ?_⟩
    obtain ⟨g, hg⟩ := h
    have e := congrArg (fun w : RestrictedWreath n k hn0 => w.shift ⟨0, hk⟩) hg
    have e2 : j = g.shift ⟨0, hk⟩ + i + -g.shift ⟨0, hk⟩ := e
    omega
  · refine ⟨phi hn0, cls hn0 hk, rep hn0, fun x y => ⟨fun h => ?_, fun h => ?_⟩,
      fun r => cls_rep hn0 hk r⟩
    · obtain ⟨g, hg⟩ := h
      have e := congrArg (fun w : RestrictedWreath n k hn0 => w.shift ⟨0, hk⟩) hg
      have e2 : y.shift ⟨0, hk⟩ =
          g.shift ⟨0, hk⟩ + x.shift ⟨0, hk⟩ + -(psi n g.shift ⟨0, hk⟩) := e
      have e3 : psi n g.shift ⟨0, hk⟩ = g.shift ⟨0, hk⟩ - (n : Int) * g.shift ⟨0, hk⟩ :=
        if_pos rfl
      have e4 : y.shift ⟨0, hk⟩ = x.shift ⟨0, hk⟩ + (n : Int) * g.shift ⟨0, hk⟩ := by omega
      apply Fin.ext
      show (x.shift ⟨0, hk⟩ % (n : Int)).toNat = (y.shift ⟨0, hk⟩ % (n : Int)).toNat
      rw [e4, Int.add_mul_emod_self_left]
    · have hc : (x.shift ⟨0, hk⟩ % (n : Int)).toNat = (y.shift ⟨0, hk⟩ % (n : Int)).toNat :=
        congrArg Fin.val h
      have hx1 := Int.emod_nonneg (x.shift ⟨0, hk⟩) (b := (n : Int)) (by omega)
      have hy1 := Int.emod_nonneg (y.shift ⟨0, hk⟩) (b := (n : Int)) (by omega)
      have hmod : x.shift ⟨0, hk⟩ % (n : Int) = y.shift ⟨0, hk⟩ % (n : Int) :=
        (Int.toNat_of_nonneg hx1).symm.trans
          ((congrArg (fun t : Nat => (t : Int)) hc).trans (Int.toNat_of_nonneg hy1))
      have hT : (fun i => y.shift i + psi n (tv n x.shift y.shift) i + -x.shift i) =
          tv n x.shift y.shift := by
        funext i
        show y.shift i + psi n (tv n x.shift y.shift) i + -x.shift i = tv n x.shift y.shift i
        by_cases hi : i.val = 0
        · have hi' : i = ⟨0, hk⟩ := Fin.ext hi
          subst hi'
          have e2 : tv n x.shift y.shift ⟨0, hk⟩ =
              y.shift ⟨0, hk⟩ / (n : Int) - x.shift ⟨0, hk⟩ / (n : Int) := if_pos rfl
          have e1 : psi n (tv n x.shift y.shift) ⟨0, hk⟩ =
              tv n x.shift y.shift ⟨0, hk⟩ - (n : Int) * tv n x.shift y.shift ⟨0, hk⟩ :=
            if_pos rfl
          rw [e2, Int.mul_sub] at e1
          have hx : x.shift ⟨0, hk⟩ % (n : Int) + (n : Int) * (x.shift ⟨0, hk⟩ / (n : Int)) =
              x.shift ⟨0, hk⟩ := Int.emod_add_mul_ediv _ _
          have hy : y.shift ⟨0, hk⟩ % (n : Int) + (n : Int) * (y.shift ⟨0, hk⟩ / (n : Int)) =
              y.shift ⟨0, hk⟩ := Int.emod_add_mul_ediv _ _
          omega
        · have e1 : psi n (tv n x.shift y.shift) i = 0 := if_neg hi
          have e2 : tv n x.shift y.shift i = y.shift i - x.shift i := if_neg hi
          omega
      refine Exists.intro (y * sh hn0 (psi n (tv n x.shift y.shift)) * x⁻¹) ?_
      have hφ : phi hn0 (y * sh hn0 (psi n (tv n x.shift y.shift)) * x⁻¹) =
          sh hn0 (psi n (tv n x.shift y.shift)) := by
        show sh hn0 (psi n (y * sh hn0 (psi n (tv n x.shift y.shift)) * x⁻¹).shift) = _
        rw [show (y * sh hn0 (psi n (tv n x.shift y.shift)) * x⁻¹).shift =
          tv n x.shift y.shift from hT]
      rw [hφ, inv_mul_cancel_right, mul_inv_cancel_right]
  · refine ⟨⟨uz hn0 h2, uz_ne hn0 h2, uz_comm hn0 h2⟩, ?_⟩
    rintro ⟨e, he1, he2⟩
    obtain ⟨w, hw⟩ := he2 (uz hn0 h2)
    have hc : ∀ g : RestrictedWreath n k hn0, w * g = g * w := by
      intro g
      apply he1
      rw [map_mul, map_mul, hw]
      exact uz_comm hn0 h2 (e g)
    have hw1 := center_trivial h2 hk w hc
    rw [hw1, map_one] at hw
    exact uz_ne hn0 h2 hw.symm
