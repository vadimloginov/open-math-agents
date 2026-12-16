import OMAStatements.S_mo_226267
import Mathlib

-- Problem: mo-226267
-- Upstream: https://mathoverflow.net/questions/226267
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_226267
open OMA.S_mo_226267

lemma fiber {n m : Nat} (f : Fin n → Nat) (p : ∀ i, 1 ≤ f i)
    (q : ∀ i, m ∣ f i) :
    m ∣ sumFin f ∧ n * m ≤ sumFin f ∧
    sumFin (fun i => f i - 1) + n = sumFin f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => p _) (fun i => q _)
    have h := p (Fin.last n)
    have k := Nat.le_of_dvd h (q (Fin.last n))
    rw [sumFin, sumFin, Nat.succ_mul]
    exact ⟨dvd_add a (q _), Nat.add_le_add b k, by
      simp only [Fin.last] at *
      omega⟩

lemma bounds {n d : Nat} (f g : Fin n → Nat)
    (h : ∀ i, d ≤ 2 * f i ∧ f i ≤ g i ∧ f i < d) :
    d * n ≤ 2 * sumFin f ∧ sumFin f ≤ sumFin g ∧ sumFin f ≤ (d-1)*n := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => h _)
    have k := h (Fin.last n)
    rw [sumFin, sumFin, Nat.mul_succ, Nat.mul_succ]
    simp only [Fin.last] at *
    omega

variable (c : MultisectionCover)

lemma info (i : Fin c.s) :
    c.mult i ∣ c.d ∧ c.d / c.mult i * c.mult i = c.d ∧
    1 ≤ c.d / c.mult i ∧ 2 * (c.d / c.mult i) ≤ c.d ∧
    c.d - c.d / c.mult i ≤ sumFin (fun j => c.ramIdx i j - 1) := by
  have H := fiber (c.ramIdx i) (c.hram_pos i) (c.hram_dvd i)
  rw [c.hram_sum] at H
  have e := Nat.div_mul_cancel H.1
  have m := c.hmult i
  have l := (Nat.le_div_iff_mul_le (by omega : 0 < c.mult i)).2 H.2.1
  have p := Nat.div_pos (Nat.le_of_dvd c.hd H.1) (by omega)
  exact ⟨H.1,e,p,by nlinarith,by omega⟩

lemma basic : orbifoldDefect c ≤ 2*c.d-2 ∧ c.d*c.s ≤ 4*c.d-4 ∧
    c.s ≤ 3 ∧ c.d*c.s ≤ 2*orbifoldDefect c ∧ orbifoldDefect c ≤ (c.d-1)*c.s := by
  have H := bounds (d := c.d) (fun i => c.d - c.d / c.mult i)
    (fun i => sumFin (fun j => c.ramIdx i j - 1)) (fun i => by
      have := info c i
      omega)
  unfold orbifoldDefect
  have := c.hRH
  have := c.hd
  have s : c.s ≤ 3 := by
    by_contra! h
    have := Nat.mul_le_mul_left c.d (show 4 ≤ c.s by omega)
    rw [Nat.mul_comm c.d 4] at this
    omega
  omega

lemma triple {d a b z : Nat} (ha : 2 ≤ a) (ab : a ≤ b) (bz : b ≤ z)
    (ea : d/a*a = d) (eb : d/b*b = d) (ez : d/z*z = d)
    (h : d-d/a + (d-d/b) + (d-d/z) ≤ 2*d-2) (hd : 1 ≤ d) :
    IsPlatonicTriple a b z ∧
    (a = 2 ∧ b = 2 → 2*z ≤ d) ∧
    (a = 2 ∧ b = 3 ∧ z = 3 → 12 ≤ d) ∧
    (a = 2 ∧ b = 3 ∧ z = 4 → 24 ≤ d) ∧
    (a = 2 ∧ b = 3 ∧ z = 5 → 60 ≤ d) := by
  have bound : ∀ x k : Nat, k ≤ x → d/x*x = d → d/x*k ≤ d :=
    fun x k hk e => (Nat.mul_le_mul_left _ hk).trans_eq e
  have A : a = 2 := by
    by_contra hn
    have := bound a 3 (by omega) ea
    have := bound b 3 (by omega) eb
    have := bound z 3 (by omega) ez
    omega
  subst a
  have B : b ≤ 3 := by
    by_contra! hn
    have := bound b 4 hn eb
    have := bound z 4 (by omega) ez
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold IsPlatonicTriple
    by_cases hz : 6 ≤ z
    · have := bound z 6 hz ez
      by_cases hb : b = 3
      · subst b
        omega
      omega
    omega
  · rintro ⟨_,rfl⟩
    have t : 2 ≤ d/z := by omega
    exact (Nat.mul_le_mul_right z t).trans_eq ez
  all_goals rintro ⟨_,rfl,rfl⟩; omega

lemma sumTwo {n : Nat} (h : n = 2) (f : Fin n → Nat) :
    sumFin f = f ⟨0,by omega⟩ + f ⟨1,by omega⟩ := by
  subst n
  simp [sumFin]

lemma sumThree {n : Nat} (h : n = 3) (f : Fin n → Nat) :
    sumFin f = f ⟨0,by omega⟩ + f ⟨1,by omega⟩ + f ⟨2,by omega⟩ := by
  subst n
  simp [sumFin]

lemma equality (hs : c.s = 2) : orbifoldDefect c = c.d ↔ ∀ i, c.mult i = 2 := by
  let a : Fin c.s := ⟨0,by omega⟩
  let b : Fin c.s := ⟨1,by omega⟩
  rw [orbifoldDefect, sumTwo hs]
  change c.d - c.d / c.mult a + (c.d - c.d / c.mult b) = c.d ↔ _
  have A := info c a
  have B := info c b
  constructor
  · intro h i
    have e : i = a ∨ i = b := by
      unfold a b
      simp only [Fin.ext_iff]
      omega
    have t : 2 * (c.d / c.mult i) = c.d := by rcases e with rfl | rfl <;> omega
    exact Nat.eq_of_mul_eq_mul_left (info c i).2.2.1
      ((info c i).2.1.trans (by rw [Nat.mul_comm]; exact t.symm))
  · intro h
    rw [h a, h b] at *
    omega

lemma euler (L : List KodairaFiber) :
    (1 ≤ sumListEuler L → ∃ F ∈ L, ¬ F.isSmoothMultiple ∧ 1 ≤ F.euler) ∧
    ((∀ F ∈ L, F.euler ≤ 10) →
      sumListEuler L ≤ 10 * (L.filter (fun F => decide (1 ≤ F.euler))).length) := by
  induction L with
  | nil => simp [sumListEuler]
  | cons F L ih =>
    rw [sumListEuler]
    constructor
    · intro h
      by_cases p : 1 ≤ F.euler
      · refine ⟨F, by simp, ?_, p⟩
        cases F <;> simp_all [KodairaFiber.isSmoothMultiple, KodairaFiber.euler]
      obtain ⟨G,g,k⟩ := ih.1 (by omega)
      exact ⟨G,List.mem_cons_of_mem _ g,k⟩
    · intro h
      have := ih.2 (fun G g => h G (List.mem_cons_of_mem _ g))
      have := h F (by simp)
      by_cases p : 1 ≤ F.euler <;> simp [p] <;> omega

def cover (d n : Nat) (m k : Fin n → Nat) (hd : 1 ≤ d) (hm : ∀ i, 2 ≤ m i)
    (hk : ∀ i, k i * m i = d)
    (hr : sumFin (fun i => k i * (m i - 1)) ≤ 2*d-2) : MultisectionCover where
  d := d
  hd := hd
  s := n
  mult := m
  hmult := hm
  fiberSize := k
  ramIdx := fun i _ => m i
  hram_pos := fun i _ => le_trans (by decide : 1 ≤ 2) (hm i)
  hram_dvd := fun _ _ => dvd_refl _
  hram_sum := fun i => by rw [constant, hk]
  hRH := by simp only [constant]; exact hr
where
  constant {r : Nat} (x : Nat) : sumFin (fun _ : Fin r => x) = r*x := by
    induction r with
    | zero => simp [sumFin]
    | succ r ih => rw [sumFin, ih, Nat.succ_mul]

lemma squares {n : Nat} (f : Fin n → Nat) (p : ∀ i, 1 ≤ f i) :
    (sumFin (fun i => f i * f i) = n ∧ sumFin (fun i => f i * (f i - 1) / 2) = 0) ∨
    ((∃ i, 2 ≤ f i) ∧ 4 ≤ sumFin (fun i => f i * f i) ∧
      1 ≤ sumFin (fun i => f i * (f i - 1) / 2)) := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    rw [sumFin, sumFin]
    let j : Fin (n+1) := ⟨n,by omega⟩
    have h := p j
    by_cases q : 2 ≤ f j
    · have h₁ := Nat.mul_le_mul q q
      have h₂ := Nat.mul_le_mul q (show 1 ≤ f j - 1 by omega)
      refine Or.inr ⟨⟨j,q⟩, ?_, ?_⟩ <;> unfold j at * <;> omega
    have e : f ⟨n,by omega⟩ = 1 := by unfold j at *; omega
    rw [e]
    rcases ih (fun i => f ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩) (fun i => p _) with
      H | ⟨⟨i,hi⟩,H⟩
    · left
      omega
    · exact Or.inr ⟨⟨i.castSucc,hi⟩,by omega,by omega⟩

end OMA.Aux_mo_226267

open OMA.S_mo_226267 OMA.Aux_mo_226267

theorem OMA.solution : type_of% @OMA.S_mo_226267.main := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro c
    obtain ⟨h,b,s,_⟩ := basic c
    refine ⟨fun i => (info c i).1,h,b,s,?_,?_,?_,?_⟩
    · intro e
      rw [e, one_mul] at b
      omega
    · intro e
      rw [e] at b
      refine ⟨by omega, fun i => ?_⟩
      have := Nat.le_of_dvd c.hd (info c i).1
      have := c.hmult i
      omega
    · intro e
      rw [e] at b
      refine ⟨by omega, fun i => ?_⟩
      have k := (info c i).1
      rw [e] at k
      have := c.hmult i
      rcases (Nat.dvd_prime Nat.prime_three).mp k with t | t <;> omega
    · intro hs
      dsimp only
      intro ab bz
      rw [orbifoldDefect, sumThree hs] at h
      exact triple (c.hmult _) ab bz (info c _).2.1 (info c _).2.1 (info c _).2.1 h c.hd
  · intro c chi h
    obtain ⟨a,_,s,b,u⟩ := basic c
    have hd := c.hd
    have p : 1 ≤ chi := by
      by_contra! hn
      rw [show chi = 0 by omega, zero_mul] at h
      omega
    have t : chi = 1 → 2 ≤ c.s ∧ c.s ≤ 3 ∧ 2 ≤ c.d := by
      intro e
      rw [e,one_mul] at h
      have l : 2 ≤ c.s := by
        by_contra! hn
        have := Nat.mul_le_mul_left (c.d-1) (show c.s ≤ 1 by omega)
        omega
      omega
    refine ⟨p,t,?_,?_⟩
    · intro e
      have := t e
      rw [e,one_mul]
      constructor
      · intro k
        have hs : c.s = 2 := by
          by_contra hn
          rw [show c.s = 3 by omega] at b
          omega
        exact ⟨hs,(equality c hs).mp (by omega)⟩
      · rintro ⟨hs,q⟩
        have := (equality c hs).mpr q
        omega
    · intro L _ he
      refine ⟨(euler L).1 (by omega), fun q => ?_⟩
      have := (euler L).2 q
      omega
  · exact ⟨cover 1 0 (fun _ => 2) (fun _ => 0) (by decide)
      (by decide) (by decide) (by decide), rfl, rfl⟩
  · exact ⟨cover 2 2 (fun _ => 2) (fun _ => 1) (by decide)
      (by decide) (by decide) (by decide), rfl, rfl, rfl, fun _ => rfl⟩
  · intro m hm
    exact ⟨cover (2*m) 3 ![2,2,m] ![m,m,2] (by omega)
      (by intro i; fin_cases i <;> simp [hm])
      (by intro i; fin_cases i <;> simp [Nat.mul_comm])
      (by simp [sumFin]; omega), rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨cover 12 3 ![2,3,3] ![6,4,4] (by decide)
      (by decide) (by decide) (by decide), rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨cover 24 3 ![2,3,4] ![12,8,6] (by decide)
      (by decide) (by decide) (by decide), rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨cover 60 3 ![2,3,5] ![30,20,12] (by decide)
      (by decide) (by decide) (by decide), rfl, rfl, rfl, rfl, rfl⟩
  · intro B
    have := B.hAdj
    have := B.hK_nef
    unfold strictSelfInt strictGenus
    rcases squares B.mult B.hmult_pos with h | ⟨e,h⟩
    · omega
    · exact ⟨by omega,by omega,by omega,fun _ _ => Or.inr ⟨e,by omega,by omega⟩⟩
