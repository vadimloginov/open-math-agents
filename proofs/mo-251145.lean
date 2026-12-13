import OMAStatements.S_mo_251145
import Mathlib

-- Problem: mo-251145
-- Upstream: https://mathoverflow.net/questions/251145
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_251145
open OMA.S_mo_251145 Turing TM2.Stmt

variable {α : Type} [Fintype α]

def alphabet (α : Type) : Bool → Type
  | false => α
  | true => Bool

def machine [Inhabited α] (f : Option α → Option α → Bool) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ := alphabet α
  Γk₀Fin := ‹Fintype α›
  Λ := Option Bool
  main := none
  σ := Option α
  initialState := none
  m
    | none => pop false (fun _ x => x) (peek false (fun x y =>
        if f x y then some (x.getD default) else none) (goto (fun x => some x.isSome)))
    | some b => pop false (fun _ x => x) (branch Option.isSome (goto (fun _ => some b))
        (push true (fun _ => b) halt))

variable [Inhabited α] (f : Option α → Option α → Bool)

def cfg (b : Bool) (x : Option α) (l : List α) : (machine f).Cfg :=
  ⟨some (some b), x, fun k => Bool.rec (motive := fun i => List (alphabet α i)) l [] k⟩

def tick : Option (machine f).Cfg → Option (machine f).Cfg :=
  flip bind (machine f).step

theorem drain (b : Bool) (l : List α) (x : Option α) :
    (tick f)^[l.length + 1] (some (cfg f b x l)) =
      some (haltList (machine f) [b]) := by
  induction l generalizing x with
  | nil =>
    change some (TM2.Cfg.mk _ _ _) = some (TM2.Cfg.mk _ _ _)
    congr 2
    funext k
    cases k <;> rfl
  | cons a l ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have h : tick f (some (cfg f b x (a :: l))) = some (cfg f b (some a) l) := by
      change some (TM2.Cfg.mk _ _ _) = some (TM2.Cfg.mk _ _ _)
      congr 2
      funext k
      cases k <;> rfl
    rw [h, ih]

theorem computes {β : Type} (e : β → List α) (d : β → Bool)
    (hd : ∀ a, d a = f (e a).head? (e a).tail.head?) :
    Nonempty (TM2ComputableInPolyTime e Computability.encodeBool d) := by
  refine ⟨{ tm := machine f
            inputAlphabet := Equiv.refl α
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.X + 1 + 1
            outputsFun := fun a => ?_ }⟩
  refine { steps := (e a).tail.length + 1 + 1
           steps_le_m := by simp
           evals_in_steps := ?_ }
  change (tick f)^[_] (some (initList (machine f) (@List.map α α id (e a)))) =
    some (haltList (machine f) [d a])
  rw [List.map_id, Function.iterate_succ_apply, hd]
  let x := if f (e a).head? (e a).tail.head? then some ((e a).head?.getD default) else none
  have h : tick f (some (initList (machine f) (e a))) =
      some (cfg f (f (e a).head? (e a).tail.head?) x (e a).tail) := by
    change some (TM2.Cfg.mk _ _ _) = some (TM2.Cfg.mk _ _ _)
    congr 2
    · change some (some x.isSome) = some (some (f (e a).head? (e a).tail.head?))
      unfold x
      cases f (e a).head? (e a).tail.head? <;> rfl
    · funext k
      cases k <;> rfl
  rw [h, drain]

def test (b : Bool) (x : Word) : Bool := if x = [true] then b else !b

theorem decider (b : Bool) :
    Nonempty (TM2ComputableInPolyTime id Computability.encodeBool (test b)) := by
  apply computes (fun x y => if x = some true ∧ y = none then b else !b)
  intro x
  match x with
  | [] => rfl
  | [a] => cases a <;> rfl
  | a :: c :: l => simp [test]

theorem verifier (b : Bool) :
    Nonempty (TM2ComputableInPolyTime encodePair Computability.encodeBool
      (fun p => test b p.1)) := by
  apply computes (fun x y => if x = some (some true) ∧ y = some none then b else !b)
  rintro ⟨x,w⟩
  match x with
  | [] => rfl
  | [a] => cases a <;> rfl
  | a :: c :: l => simp [test, encodePair]

theorem reduce {A B : Language} (h : InP A) (g : Bool ≃ Bool)
    (hg : ∀ b, [g b] ∈ B ↔ b = true) : Karp A B := by
  obtain ⟨d, ⟨m⟩, hd⟩ := h
  refine ⟨fun x => [g (d x)], ⟨{ tm := m.tm
                                 inputAlphabet := m.inputAlphabet
                                 outputAlphabet := m.outputAlphabet.trans g
                                 time := m.time
                                 outputsFun := fun a => ?_ }⟩, fun x => (hd x).trans (hg _).symm⟩
  change TM2OutputsInTime m.tm _ (some [m.outputAlphabet.symm (g.symm (g (d a)))]) _
  rw [g.symm_apply_apply]
  exact m.outputsFun a

theorem easy {A : Language} (b : Bool) (h : ∀ x, x ∈ A ↔ test b x = true) :
    InP A ∧ InNP A := by
  refine ⟨⟨_, decider b, h⟩, _, 0, verifier b, fun x => ?_⟩
  exact (h x).trans ⟨fun hx => ⟨[], Nat.zero_le _, hx⟩, fun ⟨_, _, hx⟩ => hx⟩

end OMA.Aux_mo_251145

open OMA.S_mo_251145 OMA.Aux_mo_251145

theorem OMA.solution : type_of% @OMA.S_mo_251145.main := by
  obtain ⟨p, n⟩ := easy (A := oneWord) true (by simp [oneWord, test])
  obtain ⟨pc, nc⟩ := easy (A := oneWordᶜ) false (by simp [oneWord, test])
  have r : ∀ {A}, InP A → Karp A oneWord :=
    fun h => reduce h (Equiv.refl Bool) (by simp [oneWord])
  have impossible : ¬ ∃ f : Word → Word, Reduces oneWordᶜ oneWord f ∧ Function.Injective f := by
    rintro ⟨f, hf, hi⟩
    have h₁ : f [] = [true] := (hf []).mp (by simp [oneWord])
    have h₂ : f [false] = [true] := (hf [false]).mp (by simp [oneWord])
    cases hi (h₁.trans h₂.symm)
  have complete : Collapse → NPComplete oneWord ∧ NPComplete oneWordᶜ := by
    intro c
    refine ⟨⟨n, fun A h => r (c A h)⟩, nc, fun A h => ?_⟩
    apply reduce (c A h) (Equiv.swap true false)
    intro b
    cases b <;> simp [oneWord]
  refine ⟨p, pc, r pc, impossible, complete, ?_⟩
  intro h c
  obtain ⟨f, _, hr, hi⟩ := h _ _ (complete c).2 (complete c).1 (r pc)
  exact impossible ⟨f, hr, hi⟩
