import OMAStatements.S_mo_303562
import Mathlib

-- Problem: mo-303562
-- Upstream: https://mathoverflow.net/questions/303562
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_303562
namespace OMA.Aux_mo_303562

variable {M : Set (Set ℕ)} {p q : Formula}

def Definable (M : Set (Set ℕ)) (P : (ℕ → ℕ) → (ℕ → Set ℕ) → Prop) :=
  ∃ r, IsAnalytical r ∧ ∀ n s, eval M r n s ↔ P n s

def liftIdx (f : ℕ → ℕ) := consEnv 0 (fun i => f i + 1)

lemma shift (s : ℕ → Set ℕ) (X : Set ℕ) (f : ℕ → ℕ) :
    consEnv X s ∘ liftIdx f = consEnv X (s ∘ f) := by
  funext i
  cases i <;> rfl

lemma ren (h : IsArithmetical p) (f : ℕ → ℕ) :
    ∃ r, IsArithmetical r ∧ ∀ n s, eval M r n s ↔ eval M p n (s ∘ f) := by
  induction h with
  | eq a b => exact ⟨_, .eq a b, fun _ _ => Iff.rfl⟩
  | mem a i => exact ⟨_, .mem a (f i), fun _ _ => Iff.rfl⟩
  | neg _ ih =>
    obtain ⟨_, ha, ea⟩ := ih
    exact ⟨_, .neg ha, fun n s => not_congr (ea n s)⟩
  | and _ _ ih jh =>
    obtain ⟨_, ha, ea⟩ := ih
    obtain ⟨_, hb, eb⟩ := jh
    exact ⟨_, .and ha hb, fun n s => and_congr (ea n s) (eb n s)⟩
  | exNat _ ih =>
    obtain ⟨_, ha, ea⟩ := ih
    exact ⟨_, .exNat ha, fun n s => exists_congr fun x => ea (consEnv x n) s⟩

lemma complement (h : IsAnalytical p) :
    Definable M (fun n s => ¬ eval M p n s) := by
  induction h with
  | arith a => exact ⟨_, .arith (.neg a), fun _ _ => Iff.rfl⟩
  | exSet _ ih =>
    obtain ⟨_, ha, ea⟩ := ih
    exact ⟨_, .allSet ha, by simp [eval, ea]⟩
  | allSet _ ih =>
    obtain ⟨_, ha, ea⟩ := ih
    exact ⟨_, .exSet ha, by simp [eval, ea]⟩

lemma pull (hne : M.Nonempty) (h : IsAnalytical p) (f g : ℕ → ℕ)
    (base : ∀ {a}, IsArithmetical a → ∀ j k : ℕ → ℕ,
      Definable M (fun n s => eval M a n (s ∘ j) ∧ eval M q n (s ∘ k))) :
    Definable M (fun n s => eval M p n (s ∘ f) ∧ eval M q n (s ∘ g)) := by
  induction h generalizing f g with
  | arith a => exact base a f g
  | exSet _ ih =>
    obtain ⟨_, ha, ea⟩ := ih (liftIdx f) (fun i => g i + 1)
    refine ⟨_, .exSet ha, ?_⟩
    intro n s
    simp only [eval, ea, shift]
    exact ⟨fun ⟨X,hX,hp,hq⟩ => ⟨⟨X,hX,hp⟩,hq⟩,
      fun ⟨⟨X,hX,hp⟩,hq⟩ => ⟨X,hX,hp,hq⟩⟩
  | allSet _ ih =>
    obtain ⟨_, ha, ea⟩ := ih (liftIdx f) (fun i => g i + 1)
    obtain ⟨Y,hY⟩ := hne
    refine ⟨_, .allSet ha, ?_⟩
    intro n s
    simp only [eval, ea, shift]
    exact ⟨fun H => ⟨fun X hx => (H X hx).1, (H Y hY).2⟩,
      fun H X hx => ⟨H.1 X hx,H.2⟩⟩

lemma combine (hne : M.Nonempty) (hp : IsAnalytical p) (hq : IsAnalytical q) :
    Definable M (fun n s => eval M p n s ∧ eval M q n s) := by
  apply pull (q := q) hne hp id id
  intro a ha f g
  obtain ⟨r, hr, er⟩ := pull (M := M) (q := a) hne hq g f (by
    intro b hb j k
    obtain ⟨_, hx, ex⟩ := ren (M := M) hb j
    obtain ⟨_, hy, ey⟩ := ren (M := M) ha k
    exact ⟨_, .arith (.and hx hy), fun n s => and_congr (ex n s) (ey n s)⟩)
  exact ⟨r, hr, fun n s => (er n s).trans and_comm⟩

def guardSet (i : ℕ) : Formula :=
  .and (.mem (.var 0) i)
    (.neg (.exNat (.and (.mem (.var 0) i) (.neg (.eq (.var 0) (.var 1))))))

lemma guard_eval (n : ℕ → ℕ) (s : ℕ → Set ℕ) (i x : ℕ) :
    eval M (guardSet i) (consEnv x n) s ↔ s i = {x} := by
  change (x ∈ s i ∧ ¬ ∃ y, y ∈ s i ∧ ¬ y = x) ↔ _
  constructor
  · rintro ⟨hx,h⟩
    ext y
    exact ⟨fun hy => by
      change y = x
      exact Classical.byContradiction fun hne => h ⟨y,hy,hne⟩,
      fun hy => by change y = x at hy; subst y; exact hx⟩
  · intro h
    rw [h]
    exact ⟨rfl, fun ⟨_,hy,hn⟩ => hn hy⟩

lemma bindNat (hne : M.Nonempty) (hp : IsAnalytical p) (i : ℕ) (f : ℕ → ℕ) :
    Definable M (fun n s => ∃ x : ℕ, s i = {x} ∧ eval M p (consEnv x n) (s ∘ f)) := by
  induction hp generalizing i f with
  | arith a =>
    obtain ⟨_, ha, ea⟩ := ren (M := M) a f
    have hg : IsArithmetical (guardSet i) :=
      .and (.mem _ _) (.neg (.exNat (.and (.mem _ _) (.neg (.eq _ _)))))
    exact ⟨_, .arith (.exNat (.and hg ha)), fun n s =>
      exists_congr fun x => and_congr (guard_eval n s i x) (ea _ _)⟩
  | exSet _ ih =>
    obtain ⟨_, ha, ea⟩ := ih (i+1) (liftIdx f)
    refine ⟨_, .exSet ha, ?_⟩
    intro n s
    simp only [eval, ea, shift, consEnv]
    exact ⟨fun ⟨X,hX,x,hx,H⟩ => ⟨x,hx,X,hX,H⟩,
      fun ⟨x,hx,X,hX,H⟩ => ⟨X,hX,x,hx,H⟩⟩
  | allSet _ ih =>
    obtain ⟨_, ha, ea⟩ := ih (i+1) (liftIdx f)
    refine ⟨_, .allSet ha, ?_⟩
    intro n s
    simp only [eval, ea, shift, consEnv]
    constructor
    · intro H
      obtain ⟨Y,hY⟩ := hne
      obtain ⟨x,hx,_⟩ := H Y hY
      refine ⟨x,hx,fun X hX => ?_⟩
      obtain ⟨y,hy,he⟩ := H X hX
      have e : y ∈ ({x} : Set ℕ) := by rw [← hx, hy]; exact rfl
      change y = x at e
      subst y
      exact he
    · rintro ⟨x,hx,H⟩ X hX
      exact ⟨x,hx,H X hX⟩

lemma normalize (hs : ∀ x : ℕ, ({x} : Set ℕ) ∈ M) (a : Formula) :
    Definable M (eval M a) := by
  have hne : M.Nonempty := ⟨_, hs 0⟩
  induction a with
  | eq t u => exact ⟨_, .arith (.eq t u), fun _ _ => Iff.rfl⟩
  | mem t i => exact ⟨_, .arith (.mem t i), fun _ _ => Iff.rfl⟩
  | neg _ ih =>
    obtain ⟨_, hp, ep⟩ := ih
    obtain ⟨_, hr, er⟩ := complement (M := M) hp
    exact ⟨_, hr, fun n s => (er n s).trans (not_congr (ep n s))⟩
  | and _ _ ih jh =>
    obtain ⟨_, hp, ep⟩ := ih
    obtain ⟨_, hq, eqv⟩ := jh
    obtain ⟨_, hr, er⟩ := combine hne hp hq
    exact ⟨_, hr, fun n s => (er n s).trans (and_congr (ep n s) (eqv n s))⟩
  | exNat _ ih =>
    obtain ⟨_, hp, ep⟩ := ih
    obtain ⟨_, hr, er⟩ := bindNat hne hp 0 Nat.succ
    refine ⟨_, .exSet hr, ?_⟩
    intro n s
    simp only [eval, er, ep]
    exact ⟨fun ⟨_,_,x,_,H⟩ => ⟨x,H⟩, fun ⟨x,H⟩ => ⟨_,hs x,x,rfl,H⟩⟩
  | exSet _ ih =>
    obtain ⟨_, hp, ep⟩ := ih
    exact ⟨_, .exSet hp, by simp only [eval, ep, implies_true]⟩
  | allSet _ ih =>
    obtain ⟨_, hp, ep⟩ := ih
    exact ⟨_, .allSet hp, by simp only [eval, ep, implies_true]⟩

end OMA.Aux_mo_303562

theorem OMA.solution : type_of% @OMA.S_mo_303562.main := by
  intro M hs
  constructor
  · intro a
    obtain ⟨r, hr, er⟩ := OMA.Aux_mo_303562.normalize hs a
    exact ⟨r, hr, fun n s _ => (er n s).symm⟩
  · intro hc a _ n s h
    obtain ⟨r, hr, er⟩ := OMA.Aux_mo_303562.normalize hs a
    have e : {x : ℕ | eval M a (consEnv x n) s} = {x : ℕ | eval M r (consEnv x n) s} :=
      Set.ext fun x => (er (consEnv x n) s).symm
    rw [e]
    exact hc r hr n s h
