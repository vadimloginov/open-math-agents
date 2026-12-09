import OMAStatements.S_mo_269408
import Mathlib

-- Problem: mo-269408
-- Upstream: https://mathoverflow.net/questions/269408
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux269408

open OMA.S_mo_269408 OMA.S_mo_269408.PG

noncomputable section

theorem le_iff (x y : PG) :
    le x y ↔ (∀ i, ¬ le y (x.mL i)) ∧ (∀ j, ¬ le (y.mR j) x) := by
  unfold le
  rw [Sym2.GameAdd.recursion_eq]

/-- Codes for finite index types. -/
inductive Ty : Type
  | e | u | f2 | s (a b : Ty)

def El : Ty → Type
  | .e => Empty
  | .u => Unit
  | .f2 => Fin 2
  | .s a b => El a ⊕ El b

def all : (t : Ty) → (El t → Bool) → Bool
  | .e, _ => true
  | .u, f => f ()
  | .f2, f => f (0 : Fin 2) && f (1 : Fin 2)
  | .s a b, f => all a (fun i => f (Sum.inl i)) && all b (fun i => f (Sum.inr i))

theorem all_iff (t : Ty) (f : El t → Bool) : all t f = true ↔ ∀ i, f i = true := by
  induction t with
  | e => simp only [all, true_iff]; intro i; exact i.elim
  | u => simp only [all]; exact ⟨fun h _ => h, fun h => h ()⟩
  | f2 =>
    simp only [all, Bool.and_eq_true]
    exact ⟨fun h i => by
      have : ∀ i : Fin 2, f i = true := by
        rw [Fin.forall_fin_two]; exact h
      exact this i, fun h => ⟨h _, h _⟩⟩
  | s a b iha ihb =>
    simp only [all, Bool.and_eq_true, iha, ihb]
    exact ⟨fun h i => by cases i with
      | inl i => exact h.1 i
      | inr i => exact h.2 i, fun h => ⟨fun i => h _, fun i => h _⟩⟩

/-- Computable finite games. -/
inductive SG : Type
  | mk (a b : Ty) (L : El a → SG) (R : El b → SG) : SG

def toPG : SG → PG
  | .mk a b L R => PG.mk (El a) (El b) (fun i => toPG (L i)) (fun j => toPG (R j))

def sneg : SG → SG
  | .mk a b L R => .mk b a (fun j => sneg (R j)) (fun i => sneg (L i))

def sadd : SG → SG → SG := fun x =>
  SG.rec (motive := fun _ => SG → SG)
    (fun xl xr _ _ IHxl IHxr y =>
      SG.rec (motive := fun _ => SG)
        (fun yl yr yL yR IHyl IHyr =>
          .mk (.s xl yl) (.s xr yr)
            (Sum.elim (fun i => IHxl i (.mk yl yr yL yR)) IHyl)
            (Sum.elim (fun i => IHxr i (.mk yl yr yL yR)) IHyr)) y) x

theorem toPG_neg (s : SG) : toPG (sneg s) = neg (toPG s) := by
  induction s with
  | mk a b L R ihL ihR =>
    simp only [sneg, toPG, neg, ihL, ihR]

theorem toPG_add (s t : SG) : toPG (sadd s t) = add (toPG s) (toPG t) := by
  induction s generalizing t with
  | mk a b L R ihL ihR =>
    induction t with
    | mk c d L' R' ihL' ihR' =>
      show toPG (.mk (.s a c) (.s b d)
          (Sum.elim (fun i => sadd (L i) (.mk c d L' R')) (fun i => sadd (.mk a b L R) (L' i)))
          (Sum.elim (fun i => sadd (R i) (.mk c d L' R')) (fun i => sadd (.mk a b L R) (R' i))))
        = PG.mk (El a ⊕ El c) (El b ⊕ El d)
          (Sum.elim (fun i => add (toPG (L i)) (toPG (.mk c d L' R')))
            (fun i => add (toPG (.mk a b L R)) (toPG (L' i))))
          (Sum.elim (fun i => add (toPG (R i)) (toPG (.mk c d L' R')))
            (fun i => add (toPG (.mk a b L R)) (toPG (R' i))))
      simp only [toPG]
      congr 1
      · funext i
        cases i with
        | inl i => simpa only [toPG, Sum.elim_inl, Sum.elim_inr] using ihL i (.mk c d L' R')
        | inr i => simpa only [toPG, Sum.elim_inl, Sum.elim_inr] using ihL' i
      · funext i
        cases i with
        | inl i => simpa only [toPG, Sum.elim_inl, Sum.elim_inr] using ihR i (.mk c d L' R')
        | inr i => simpa only [toPG, Sum.elim_inl, Sum.elim_inr] using ihR' i

/-- `lb n true s t` certifies `s ≤ t`; `lb n false s t` certifies `¬ s ≤ t`. -/
def lb : ℕ → Bool → SG → SG → Bool
  | 0, _, _, _ => false
  | n + 1, true, .mk a b L R, .mk c d L' R' =>
      all a (fun i => lb n false (.mk c d L' R') (L i)) &&
      all d (fun j => lb n false (R' j) (.mk a b L R))
  | n + 1, false, .mk a b L R, .mk c d L' R' =>
      !(all a (fun i => !(lb n true (.mk c d L' R') (L i))) &&
        all d (fun j => !(lb n true (R' j) (.mk a b L R))))

theorem lb_sound (n : ℕ) : ∀ s t : SG,
    (lb n true s t = true → le (toPG s) (toPG t)) ∧
    (lb n false s t = true → ¬ le (toPG s) (toPG t)) := by
  induction n with
  | zero => intro s t; simp [lb]
  | succ n ih =>
    intro s t
    obtain ⟨a, b, L, R⟩ := s
    obtain ⟨c, d, L', R'⟩ := t
    constructor
    · intro h
      simp only [lb, Bool.and_eq_true, all_iff] at h
      rw [le_iff]
      exact ⟨fun i => (ih _ _).2 (h.1 i), fun j => (ih _ _).2 (h.2 j)⟩
    · intro h hle
      rw [le_iff] at hle
      simp only [lb, Bool.not_eq_true', Bool.and_eq_false_iff] at h
      rcases h with h | h
      · have : ¬ ∀ i, (!(lb n true (.mk c d L' R') (L i))) = true := by
          rw [← all_iff]; simp [h]
        push Not at this
        obtain ⟨i, hi⟩ := this
        simp only [Bool.not_eq_true, Bool.not_eq_false'] at hi
        exact hle.1 i ((ih _ _).1 hi)
      · have : ¬ ∀ j, (!(lb n true (R' j) (.mk a b L R))) = true := by
          rw [← all_iff]; simp [h]
        push Not at this
        obtain ⟨j, hj⟩ := this
        simp only [Bool.not_eq_true, Bool.not_eq_false'] at hj
        exact hle.2 j ((ih _ _).1 hj)

def s0 : SG := .mk .e .e nofun nofun
def snat : ℕ → SG
  | 0 => s0
  | n + 1 => .mk .u .e (fun _ => snat n) nofun
def sstar : SG := .mk .u .u (fun _ => s0) (fun _ => s0)
def sup : SG := .mk .u .u (fun _ => s0) (fun _ => sstar)
def sA : SG := .mk .u .u (fun _ => sadd (snat 4) sstar) (fun _ => sneg (snat 4))
def sB : SG := .mk .u .u (fun _ => snat 4) (fun _ => sneg (snat 4))
def sG : SG := sadd sA (sneg sB)
def sc1 : SG := .mk .u .u (fun _ => sadd (snat 8) sstar) (fun _ => sstar)
def sc2 : SG := .mk .u .u (fun _ => sadd (snat 8) sstar) (fun _ => s0)
def sc3 : SG := .mk .u .u (fun _ => s0) (fun _ => sneg (snat 8))
def sc4 : SG := .mk .u .u (fun _ => sstar) (fun _ => sneg (snat 8))
def sC : SG :=
  .mk .f2 .f2 (fun i : Fin 2 => Fin.cases sc1 (fun _ => sc2) i)
    (fun i : Fin 2 => Fin.cases sc3 (fun _ => sc4) i)

theorem t0 : toPG s0 = zero := by
  simp only [s0, toPG, zero]; congr 1 <;> (funext i; exact i.elim)
theorem tnat (n : ℕ) : toPG (snat n) = nat n := by
  induction n with
  | zero => exact t0
  | succ n ih => simp only [snat, toPG, nat, ih]; congr 1; funext i; exact i.elim
theorem tstar : toPG sstar = star := by simp only [sstar, toPG, PG.star, t0]; rfl
theorem tup : toPG sup = up := by simp only [sup, toPG, PG.up, t0, tstar]; rfl
theorem tA : toPG sA = PG.A := by
  show _ = PG.mk Unit Unit (fun _ => add (nat 4) star) (fun _ => neg (nat 4))
  simp only [sA, toPG, toPG_add, toPG_neg, tnat, tstar]; rfl
theorem tB : toPG sB = PG.B := by
  show _ = PG.mk Unit Unit (fun _ => nat 4) (fun _ => neg (nat 4))
  simp only [sB, toPG, toPG_neg, tnat]; rfl
theorem tG : toPG sG = PG.G := by
  show _ = add PG.A (neg PG.B)
  rw [sG, toPG_add, toPG_neg, tA, tB]
theorem tc1 : toPG sc1 = PG.mk Unit Unit (fun _ => eight_star) (fun _ => star) := by
  show _ = PG.mk Unit Unit (fun _ => add (nat 8) star) (fun _ => star)
  simp only [sc1, toPG, toPG_add, tnat, tstar]; rfl
theorem tc2 : toPG sc2 = PG.mk Unit Unit (fun _ => eight_star) (fun _ => zero) := by
  show _ = PG.mk Unit Unit (fun _ => add (nat 8) star) (fun _ => zero)
  simp only [sc2, toPG, toPG_add, tnat, tstar, t0]; rfl
theorem tc3 : toPG sc3 = PG.mk Unit Unit (fun _ => zero) (fun _ => neg (nat 8)) := by
  simp only [sc3, toPG, toPG_neg, tnat, t0]; rfl
theorem tc4 : toPG sc4 = PG.mk Unit Unit (fun _ => star) (fun _ => neg (nat 8)) := by
  simp only [sc4, toPG, toPG_neg, tnat, tstar]; rfl
theorem tC : toPG sC = PG.C := by
  show _ = PG.mk (Fin 2) (Fin 2)
    ![mk Unit Unit (fun _ => eight_star) (fun _ => star),
      mk Unit Unit (fun _ => eight_star) (fun _ => zero)]
    ![mk Unit Unit (fun _ => zero) (fun _ => neg (nat 8)),
      mk Unit Unit (fun _ => star) (fun _ => neg (nat 8))]
  simp only [sC, toPG]
  congr 1
  · funext (i : Fin 2); fin_cases i
    · exact tc1
    · exact tc2
  · funext (i : Fin 2); fin_cases i
    · exact tc3
    · exact tc4
theorem tuu : toPG (sadd sup sup) = add up up := by rw [toPG_add, tup]

theorem c1 : lb 30 true sG sC = true := by decide +kernel
theorem c2 : lb 30 true sC sG = true := by decide +kernel
theorem c3 : lb 30 false sG s0 = true := by decide +kernel
theorem c4 : lb 30 false s0 sG = true := by decide +kernel
theorem c5 : lb 30 false sG sstar = true := by decide +kernel
theorem c6 : lb 30 false sstar sG = true := by decide +kernel
theorem c7 : lb 30 true sG (sadd sup sup) = true := by decide +kernel
theorem c8 : lb 30 false (sadd sup sup) sG = true := by decide +kernel

end

end OMA.Aux269408

open OMA.S_mo_269408 OMA.S_mo_269408.PG OMA.Aux269408 in
theorem OMA.solution : type_of% @OMA.S_mo_269408.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := (lb_sound 30 sG sC).1 c1; rwa [tG, tC] at this
  · have := (lb_sound 30 sC sG).1 c2; rwa [tG, tC] at this
  · have := (lb_sound 30 sG s0).2 c3; rwa [tG, t0] at this
  · have := (lb_sound 30 s0 sG).2 c4; rwa [tG, t0] at this
  · have := (lb_sound 30 sG sstar).2 c5; rwa [tG, tstar] at this
  · have := (lb_sound 30 sstar sG).2 c6; rwa [tG, tstar] at this
  · have := (lb_sound 30 sG (sadd sup sup)).1 c7; rwa [tG, tuu] at this
  · have := (lb_sound 30 (sadd sup sup) sG).2 c8; rwa [tG, tuu] at this
