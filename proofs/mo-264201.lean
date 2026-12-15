import OMAStatements.S_mo_264201
import Mathlib

-- Problem: mo-264201
-- Upstream: https://mathoverflow.net/questions/264201
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_264201
open OMA.S_mo_264201

def ins {n : ℕ} (e : Fin n → ℕ) (d : Fin (n+1)) (k : ℕ) (i : Fin (n+1)) :=
  if h : i.val < d.val then e ⟨i.val, by omega⟩
  else if g : i.val = d.val then k else e ⟨i.val-1, by omega⟩

lemma num {n} (e : Fin n → ℕ) (k) : evalTerm e (numeral k) = k := by
  induction k <;> simp_all [numeral, evalTerm]

lemma term {n} (e : Fin n → ℕ) (d : Fin (n+1)) (k) (t) :
    evalTerm e (substAtTerm d k t) = evalTerm (ins e d k) t := by
  induction t with
  | var i =>
    obtain ⟨i,hi⟩ := i
    simp only [substAtTerm, evalTerm, ins]
    split_ifs <;> simp [evalTerm, num]
  | _ => simp_all [substAtTerm, evalTerm]

lemma shift {n} (e : Fin n → ℕ) (d : Fin (n+1)) (k a) :
    ins (envCons a e) d.succ k = envCons a (ins e d k) := by
  funext ⟨i,hi⟩
  cases i with
  | zero => simp [ins, envCons]
  | succ i =>
    simp [ins, envCons]
    split_ifs <;> try omega
    all_goals cases i <;> first | omega | rfl

lemma sub {n} (e : Fin n → ℕ) (d : Fin (n+1)) (k) (φ) :
    Holds e (substAtForm d k φ) ↔ Holds (ins e d k) φ := by
  fun_induction substAtForm d k φ <;>
    simp_all [Holds, term, shift]

lemma inst (φ : ArithForm 1) (k) :
    TrueArith (subst0Form φ k) ↔ Holds (envCons k Fin.elim0) φ := by
  unfold TrueArith subst0Form
  rw [sub]
  have h : ins Fin.elim0 (⟨0, by decide⟩ : Fin 1) k = envCons k Fin.elim0 := by
    funext i
    fin_cases i
    rfl
  rw [h]

lemma neg {n} (e : Fin n → ℕ) (φ) : Holds e (negForm φ) ↔ ¬ Holds e φ := by
  induction φ <;> simp_all [Holds, negForm]
  tauto

def wt {n} : ArithForm n → ℕ
  | .and p q | .or p q => wt p + wt q + 1
  | .ex p | .all p => wt p + 1
  | _ => 0

lemma sizeSub {n} (d : Fin (n+1)) (k) (φ) :
    wt (substAtForm d k φ) = wt φ ∧ qDepth (substAtForm d k φ) = qDepth φ := by
  fun_induction substAtForm d k φ <;> simp_all [wt, qDepth]

lemma embed {a p φ} (h : IsRecOmegaProof a p φ) : OmegaProv a φ := by
  induction h with
  | eqTrue h => exact .eqTrue h
  | neqTrue h => exact .neqTrue h
  | ltTrue h => exact .ltTrue h
  | geTrue h => exact .geTrue h
  | andIntro l r _ _ i j => exact .andIntro l r i j
  | orLeft l _ i => exact .orLeft l i
  | orRight l _ i => exact .orRight l i
  | exIntro k l _ i => exact .exIntro k l i
  | omegaRule _ _ b _ l _ i => exact .omegaRule b l i

lemma sound {a φ} (h : OmegaProv a φ) : TrueArith φ := by
  induction h with
  | eqTrue h | neqTrue h | ltTrue h | geTrue h => exact h
  | andIntro _ _ _ _ i j => exact ⟨i,j⟩
  | orLeft _ _ i => exact Or.inl i
  | orRight _ _ i => exact Or.inr i
  | exIntro k _ _ i => exact Exists.intro k ((inst _ _).mp i)
  | omegaRule _ _ _ i => exact fun k => (inst _ _).mp (i k)

lemma complete (φ : ArithForm 0) (h : TrueArith φ) :
    ∃ b, OmegaProv (qDepth φ, b) φ := by
  unfold TrueArith at h
  cases he : φ <;> rw [he] at h
  case eq _ _ => exact ⟨0, .eqTrue h⟩
  case neq _ _ => exact ⟨0, .neqTrue h⟩
  case lt _ _ => exact ⟨0, .ltTrue h⟩
  case ge _ _ => exact ⟨0, .geTrue h⟩
  case and p q =>
    obtain ⟨b,i⟩ := complete p h.1
    obtain ⟨c,j⟩ := complete q h.2
    exact ⟨b+c+1, .andIntro (by simp [OrdLt,qDepth]; omega)
      (by simp [OrdLt,qDepth]; omega) i j⟩
  case or p q =>
    rw [Holds] at h
    rcases h with l|r
    · obtain ⟨b,i⟩ := complete p l
      exact ⟨b+1, .orLeft (by simp [OrdLt,qDepth]; omega) i⟩
    · obtain ⟨b,i⟩ := complete q r
      exact ⟨b+1, .orRight (by simp [OrdLt,qDepth]; omega) i⟩
  case ex p =>
    rw [Holds] at h
    obtain ⟨k,hk⟩ := h
    obtain ⟨b,i⟩ := complete _ ((inst p k).mpr hk)
    exact ⟨0, .exIntro k (.inl (by simp [subst0Form, (sizeSub _ _ _).2, qDepth])) i⟩
  case all p =>
    have H := fun k => complete _ ((inst p k).mpr (h k))
    choose b hb using H
    exact ⟨0, .omegaRule (fun k => (qDepth (subst0Form p k), b k))
      (fun k => .inl (by simp [subst0Form, (sizeSub _ _ _).2, qDepth])) hb⟩
termination_by wt φ
decreasing_by all_goals rw [he]; simp [wt, subst0Form, (sizeSub _ _ _).1]

lemma acc (a b : ℕ) : Acc OrdLt (a,b) := by
  constructor
  rintro ⟨c,d⟩ h
  exact acc c d
termination_by (a,b)
decreasing_by
  rcases h with l|⟨e,l⟩
  · exact Prod.Lex.left _ _ l
  · change c = a at e
    subst c
    exact Prod.Lex.right _ l

variable {X : Type} [Primcodable X] {n : ℕ}

lemma evalPrim (e : X → Fin n → ℕ) (he : ∀ i, Primrec fun x => e x i)
    (t : ArithTerm n) : Primrec fun x => evalTerm (e x) t := by
  induction t with
  | var i => exact he i
  | zero => exact Primrec.const _
  | succ _ i => exact Primrec.nat_add.comp i (Primrec.const 1)
  | add _ _ i j => exact Primrec.nat_add.comp i j
  | mul _ _ i j => exact Primrec.nat_mul.comp i j

structure Closing (X : Type) [Primcodable X] (n : ℕ) where
  F : X → ArithForm n → ArithForm 0
  T : X → ArithTerm n → ArithTerm 0
  ev : ∀ t, Primrec fun x => evalTerm Fin.elim0 (T x t)
  eq : ∀ x a b, F x (.eq a b) = .eq (T x a) (T x b)
  neq : ∀ x a b, F x (.neq a b) = .neq (T x a) (T x b)
  lt : ∀ x a b, F x (.lt a b) = .lt (T x a) (T x b)
  ge : ∀ x a b, F x (.ge a b) = .ge (T x a) (T x b)
  conj : ∀ x a b, F x (.and a b) = .and (F x a) (F x b)
  disj : ∀ x a b, F x (.or a b) = .or (F x a) (F x b)

def Good (f : X → ArithForm 0) :=
  (PrimrecPred fun x => TrueArith (f x)) ∧
  ∃ b : ℕ, ∃ p : X → ℕ, Primrec p ∧ ∀ x, TrueArith (f x) → IsRecOmegaProof (0,b) (p x) (f x)

lemma effective (φ : ArithForm n) (h : qDepth φ = 0) (C : Closing X n) :
    Good (fun x => C.F x φ) := by
  classical
  induction φ with
  | eq a b =>
    simp only [C.eq]
    exact ⟨Primrec.eq.comp (C.ev a) (C.ev b), 0, _, Primrec.const (Nat.pair 0 0),
      fun _ e => .eqTrue e⟩
  | neq a b =>
    simp only [C.neq]
    exact ⟨(Primrec.eq.comp (C.ev a) (C.ev b)).not, 0, _, Primrec.const (Nat.pair 1 0),
      fun _ e => .neqTrue e⟩
  | lt a b =>
    simp only [C.lt]
    exact ⟨Primrec.nat_lt.comp (C.ev a) (C.ev b), 0, _, Primrec.const (Nat.pair 2 0),
      fun _ e => .ltTrue e⟩
  | ge a b =>
    simp only [C.ge]
    exact ⟨Primrec.nat_le.comp (C.ev b) (C.ev a), 0, _, Primrec.const (Nat.pair 3 0),
      fun _ e => .geTrue e⟩
  | and a b i j =>
    simp only [C.conj]
    simp [qDepth] at h
    obtain ⟨u,m,p,hp,I⟩ := i h.1 C
    obtain ⟨v,l,q,hq,J⟩ := j h.2 C
    exact ⟨u.and v, m+l+1, _, Primrec₂.natPair.comp (Primrec.const 4)
      (Primrec₂.natPair.comp hp hq), fun x e =>
        .andIntro (β1 := (0,m)) (β2 := (0,l)) (.inr ⟨rfl, by dsimp; omega⟩) (.inr ⟨rfl, by dsimp; omega⟩)
          (I x e.1) (J x e.2)⟩
  | or a b i j =>
    simp only [C.disj]
    simp [qDepth] at h
    obtain ⟨u,m,p,hp,I⟩ := i h.1 C
    obtain ⟨v,l,q,hq,J⟩ := j h.2 C
    refine ⟨u.or v, m+l+1, _, Primrec.ite u (Primrec₂.natPair.comp (Primrec.const 5) hp)
      (Primrec₂.natPair.comp (Primrec.const 6) hq), ?_⟩
    intro x e
    change TrueArith (C.F x a) ∨ TrueArith (C.F x b) at e
    split <;> rename_i hx
    · exact .orLeft (β := (0,m)) (.inr ⟨rfl, by dsimp; omega⟩) (I x hx)
    · exact .orRight (β := (0,l)) (.inr ⟨rfl, by dsimp; omega⟩) (J x (e.resolve_left hx))
  | all | ex => simp [qDepth] at h

def one : Closing ℕ 1 where
  F x a := subst0Form a x
  T x a := substAtTerm 0 x a
  ev t := by
    simp only [term]
    apply evalPrim
    intro i
    fin_cases i
    exact Primrec.id
  eq _ _ _ := by simp [subst0Form, substAtForm]
  neq _ _ _ := by simp [subst0Form, substAtForm]
  lt _ _ _ := by simp [subst0Form, substAtForm]
  ge _ _ _ := by simp [subst0Form, substAtForm]
  conj _ _ _ := by simp [subst0Form, substAtForm]
  disj _ _ _ := by simp [subst0Form, substAtForm]

def two : Closing (ℕ × ℕ) 2 where
  F x a := subst0Form (substAtForm (Fin.succ (0 : Fin 1)) x.1 a) x.2
  T x a := substAtTerm 0 x.2 (substAtTerm (Fin.succ (0 : Fin 1)) x.1 a)
  ev t := by
    simp only [term]
    apply evalPrim
    intro i
    fin_cases i
    · exact Primrec.snd
    · exact Primrec.fst
  eq _ _ _ := by simp [subst0Form, substAtForm]
  neq _ _ _ := by simp [subst0Form, substAtForm]
  lt _ _ _ := by simp [subst0Form, substAtForm]
  ge _ _ _ := by simp [subst0Form, substAtForm]
  conj _ _ _ := by simp [subst0Form, substAtForm]
  disj _ _ _ := by simp [subst0Form, substAtForm]

open Nat.Partrec (Code)

lemma rule {φ : ArithForm 1} {a b : OrdLtW2} {f : ℕ → ℕ} (l : OrdLt b a)
    (hf : Computable f) (h : ∀ k, IsRecOmegaProof b (f k) (subst0Form φ k)) :
    ∃ p, IsRecOmegaProof a p (.all φ) := by
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf.partrec)
  exact ⟨_, .omegaRule c f (fun _ => b) (by intro k; rw [hc]; exact Part.mem_some _) (fun _ => l) h⟩

lemma piOne (φ : ArithForm 1) (d : qDepth φ = 0) (h : TrueArith (.all φ)) :
    ∃ p, IsRecOmegaProof (1,0) p (.all φ) := by
  obtain ⟨_,b,f,hf,H⟩ := effective φ d one
  exact rule (b := (0,b)) (.inl (by simp)) hf.to_comp fun k => H k ((inst φ k).mpr (h k))

lemma piTwo (φ : ArithForm 2) (d : qDepth φ = 0) (h : TrueArith (.all (.ex φ))) :
    ∃ p, IsRecOmegaProof (2,0) p (.all (.ex φ)) := by
  classical
  obtain ⟨u,b,f,hf,H⟩ := effective φ d two
  let P := fun x y : ℕ => TrueArith (two.F (x,y) φ)
  have ex : ∀ x, ∃ y, P x y := by
    intro x
    have e := (inst (.ex φ) x).mpr (h x)
    simp only [subst0Form, substAtForm] at e
    change ∃ y, Holds (envCons y Fin.elim0) (substAtForm (Fin.succ (0 : Fin 1)) x φ) at e
    obtain ⟨y,hy⟩ := e
    exact ⟨y, (inst _ y).mpr hy⟩
  let g x := Nat.find (ex x)
  have hg : Computable g := Computable.find (P := P) u.computablePred ex
  apply rule (b := (0,b+1)) (.inl (by simp))
    (Primrec₂.natPair.to_comp.comp (Computable.const 7)
      (Primrec₂.natPair.to_comp.comp hg (hf.to_comp.comp (Computable.id.pair hg))))
  intro k
  simp only [subst0Form, substAtForm]
  exact IsRecOmegaProof.exIntro (φ := substAtForm (Fin.succ (0 : Fin 1)) k φ)
    (β := (0,b)) (g k) (.inr ⟨rfl, Nat.lt_succ_self _⟩) (H (k,g k) (Nat.find_spec (ex k)))

lemma nonhalt (c : Code) : HasRecOmegaProofNotHalts c ↔ ¬ (c.eval 0).Dom := by
  constructor
  · rintro ⟨e,H⟩ h
    obtain ⟨k,hk⟩ := Code.evaln_complete.mp (Part.get_mem h)
    obtain ⟨_,_,_,hn⟩ := H k
    rw [Option.mem_def] at hk
    simp [hk] at hn
  · intro h
    refine ⟨Code.zero, fun k => ⟨0, ?_, rfl, ?_⟩⟩
    · simp [Code.eval]; exact Part.mem_some _
    · cases he : Code.evaln k c 0 with
      | none => rfl
      | some x => exact (h (Part.dom_iff_mem.mpr ⟨x, Code.evaln_sound he⟩)).elim

lemma barrier : ¬ REPred HasRecOmegaProofNotHalts :=
  fun h => ComputablePred.halting_problem_not_re 0 (h.of_eq nonhalt)

lemma omitRE (T : Code → Prop) (r : REPred T)
    (s : ∀ c, T c → HasRecOmegaProofNotHalts c) :
    ∃ c, HasRecOmegaProofNotHalts c ∧ ¬ T c := by
  by_contra! h
  exact barrier (r.of_eq fun c => ⟨s c, h c⟩)

end OMA.Aux_mo_264201

open OMA.S_mo_264201 OMA.Aux_mo_264201

theorem OMA.solution : type_of% @OMA.S_mo_264201.main := by
  refine ⟨⟨fun a => acc a.1 a.2, fun _ _ _ => embed, fun _ _ => sound, ?_⟩,
    ⟨complete, ?_, ?_⟩, ⟨?_, piOne, piTwo⟩, nonhalt, barrier, omitRE, ?_⟩
  · intro _ _ _ _ φ h g
    exact (neg Fin.elim0 φ).mp (sound (embed g)) (sound (embed h))
  · intro φ
    refine ⟨fun ⟨_,i⟩ => sound i, fun h => ?_⟩
    obtain ⟨b,i⟩ := complete φ h
    exact ⟨_,i⟩
  · let φ : ArithForm 1 := .eq .zero .zero
    have h : TrueArith (.all φ) := fun _ => rfl
    exact ⟨.all φ, h, ⟨_, piOne φ rfl h⟩, by intro i; cases i⟩
  · intro φ d h
    let C : Closing ℕ 0 := ⟨fun _ a => a, fun _ a => a, fun _ => Primrec.const _,
      fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    obtain ⟨_,b,p,_,H⟩ := effective φ d C
    exact ⟨b,p 0,H 0 h⟩
  · intro T U r con pos
    exact omitRE T r fun c t => (nonhalt c).mpr fun h => con c ⟨t,pos c h⟩
