import OMAStatements.S_mo_10972
import Mathlib

-- Problem: mo-10972
-- Upstream: https://mathoverflow.net/questions/10972
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_10972
open OMA.S_mo_10972 Code
variable {q r u v a b : Ty} {σ : Type}

def sub (d : Code u v q r) : ∀ {a b}, Code q r a b → Code u v a b
  | _, _, .ident => .ident
  | _, _, .const x => .const x
  | _, _, .prim p => .prim p
  | _, _, .fst => .fst
  | _, _, .snd => .snd
  | _, _, .seq f g => .seq (sub d f) (sub d g)
  | _, _, .pair f g => .pair (sub d f) (sub d g)
  | _, _, .branch f g h => .branch (sub d f) (sub d g) (sub d h)
  | _, _, .loop f g h k => .loop (sub d f) (sub d g) (sub d h) (sub d k)
  | _, _, .ask => d

theorem simulate {τ : Type} (o : Oracle u v σ) (p : Oracle q r τ)
    (F : σ → τ) (d : Code u v q r)
    (hd : ∀ x s, Prod.map id F (d.run o x s) = p x (F s))
    (c : Code q r a b) (x : a.Val) (s : σ) :
    Prod.map id F ((sub d c).run o x s) = c.run p x (F s) := by
  induction c generalizing s with
  | ask => exact hd x s
  | seq f g ih jh =>
    simp only [sub, run, ← ih, Prod.map, id_eq]
    exact jh _ _
  | pair f g ih jh =>
    simp only [sub, run, ← ih, ← jh, Prod.map, id_eq]
  | branch f g h ih jh kh =>
    simp only [sub, run, ← ih, Prod.map, id_eq]
    split
    · exact jh _ _
    · exact kh _ _
  | loop f g h k ih jh kh lh =>
    simp only [sub, run, ← ih, ← jh, ← kh, Prod.map, id_eq]
    generalize ((sub d f).run o x s).1.length = n
    induction n with
    | zero => rfl
    | succ n hn =>
      simp only [runLoop, ← hn, ← lh, Prod.map, id_eq]
  | _ => rfl

def liftP (c : Pure a b) : Code q r a b := sub (.const ()) c

theorem lifted (c : Pure a b) (o : Oracle q r σ) (x : a.Val) (s : σ) :
    (liftP c).run o x s = (c.eval x, s) := by
  have H := simulate o (fun (_ : Unit) (t : Unit) => ((), t)) (fun _ => ())
    (const ()) (fun _ _ => rfl) c x s
  refine Prod.ext ?_ ?_
  · have h := congrArg Prod.fst H
    exact h
  unfold liftP
  clear H
  induction c generalizing s with
  | seq f g ih jh | pair f g ih jh => simp only [sub, run, jh, ih]
  | branch f g h ih jh kh =>
    simp only [sub, run]
    split <;> simp only [jh, kh, ih]
  | loop f g h k ih jh kh lh =>
    simp only [sub, run, kh, jh, ih]
    generalize ((sub (const ()) f).run o x s).1.length = n
    induction n with
    | zero => rfl
    | succ n hn => simp only [runLoop, lh, hn]
  | _ => rfl

theorem randomSim (o : (ℕ → Bool) → Oracle u v ℕ)
    (p : (ℕ → Bool) → Oracle q r ℕ) (d : Code u v q r)
    (hd : ∀ t x s, d.run (o t) x s = p t x s) {L : Set Word} :
    BoundedError L p → BoundedError L o := by
  rintro ⟨c, P, h, k⟩
  have E : ∀ t x s, (sub d c).run (o t) x s = c.run (p t) x s :=
    fun t => simulate (o t) (p t) id d (hd t) c
  refine ⟨sub d c, P, ?_, ?_⟩
  · intro x t
    rw [E]
    exact h x t
  · intro x
    have he (n : ℕ) : successes L (sub d c) o x n = successes L c p x n := by
      ext seed
      simp only [successes, Finset.mem_filter]
      rw [E]
    rw [he]
    exact k x

theorem randomEq : BunchOfMonkeys = BPP := by
  funext L
  apply propext
  constructor
  · apply randomSim coin batch (loop ident ident (const [])
      (seq (pair snd (seq (const ()) ask)) (prim .snoc)))
    intro t x s
    simp only [run, batch, Ty.clip, List.take_nil]
    have H (n : ℕ) : (chunk t s n).length = n := by
      induction n <;> simp_all [chunk]
    generalize x.length = m
    suffices ∀ n : ℕ, n ≤ m → runLoop (fun i => (seq (pair snd (seq (const ()) ask)) (prim .snoc) : Code .unit .bit (.prod .word .word) .word).run (coin t) (x,i)) (Ty.word.clip m) [] s n = (chunk t s n, s+n) from this m le_rfl
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [runLoop, ih (by omega)]
      simp [run, coin, Prim.eval, Ty.clip, chunk, List.take_of_length_le (show (chunk t s n ++ [t (s+n)]).length ≤ m by simp [H]; omega), Nat.add_assoc]
  · apply randomSim batch coin (seq (seq (const [false]) ask) (prim .head))
    intro t x s
    rfl

theorem iterateWord (step : Word → Unit → Word × Unit) (m : ℕ) (z : Word)
    (I : ℕ → Word → Prop) (hz : I 0 (z.take m))
    (hs : ∀ i w, i < m → I i w → I (i+1) ((step w ()).1.take m)) :
    I m (runLoop step (Ty.word.clip m) (Ty.word.clip m z) () m).1 := by
  suffices ∀ n, n ≤ m → I n (runLoop step (Ty.word.clip m) (Ty.word.clip m z) () n).1 from
    this m le_rfl
  intro n
  induction n with
  | zero => exact fun _ => hz
  | succ n ih =>
    intro h
    rw [runLoop]
    exact hs n _ h (ih (by omega))

variable {L : Set Word}

def branches (V : Verifier q) (W : Pure (.prod q .word) Reply) : Verifier q where
  bound := V.bound
  test :=
    let m := seq fst (liftP V.bound)
    let y := seq (liftP W) snd
    branch (seq (pair m snd) (prim .leLength))
      (branch (seq (liftP W) fst)
        (branch (seq (pair y m) (prim .leLength))
          (seq (pair fst y) (liftP V.test)) (const false)) (const false)) (const false)

theorem branchesOk (V : Verifier q) (W : Pure (.prod q .word) Reply)
    (x : q.Val) (b : Word) :
    (branches V W).accepts x b ↔
      b.length = (V.bound.eval x).length ∧ (W.eval (x,b)).1 = true ∧
        V.accepts x (W.eval (x,b)).2 := by
  unfold Verifier.accepts
  simp only [branches, Pure.eval, run, lifted, Prim.eval, decide_eq_true_eq]
  rw [show ∀ m n : ℕ, m = n ↔ m ≤ n ∧ n ≤ m from fun _ _ => le_antisymm_iff]
  simp only [and_assoc]
  split_ifs <;> simp_all only [Bool.false_eq_true, false_and, true_and, and_false]

theorem parallelAsk : Parallel L → AskAndReceive L := by
  rintro ⟨q,V,W,c,h⟩
  let d : Code q Reply q Reply :=
    seq (pair ident ask) (branch (seq snd fst)
      (seq (pair fst (seq snd snd)) (liftP W)) (const (false, [])))
  refine ⟨q, branches V W, sub d c, ?_⟩
  intro σ o ho x s
  rw [show (sub d c).run o x s = c.run (d.run o) x s from
    simulate o (d.run o) id d (fun _ _ => rfl) c x s]
  apply h
  intro y t
  have H := ho y t
  simp only [d, run, lifted]
  unfold Response at *
  split at H
  · rename_i he
    rw [if_pos he]
    obtain ⟨hl, hw, hv⟩ := (branchesOk V W y _).mp H
    rw [if_pos hw]
    exact ⟨hv, _, hl, Prod.ext hw rfl⟩
  · rename_i he
    rw [if_neg he, if_neg (by decide : false ≠ true)]
    refine ⟨rfl, ?_⟩
    rintro ⟨w, hv, b, hl, hb⟩
    apply H.2
    exact ⟨b, (branchesOk V W y b).mpr (by rw [hb]; exact ⟨hl,rfl,hv⟩)⟩

def worker (V : Verifier q) : Pure (.prod q .word) Reply :=
  pair (const true) (loop snd snd snd
    (branch (seq (pair (seq fst fst) snd) (liftP V.test)) snd (seq snd (prim .dropLast))))

theorem workerOk (V : Verifier q) (x : q.Val) (w : Word) (hw : V.accepts x w) :
    ∃ z, ParallelCandidates V (worker V) x z := by
  let m := (V.bound.eval x).length
  let b := w ++ List.replicate (m-w.length) false
  have hw' : w.length ≤ m := hw.1
  have hb : b.length = m := by simp [b]; omega
  refine ⟨((worker V).eval (x,b)).2, ?_, b, hb, ?_⟩
  · let I := fun (i : ℕ) (y : Word) =>
      V.accepts x y ∨ ∃ l : Word, y = w ++ l ∧ y.length = m-i
    suffices I m ((worker V).eval (x,b)).2 by
      rcases this with H | ⟨l,h1,h2⟩
      · exact H
      · rw [h1, List.length_append, Nat.sub_self] at h2
        have hl : l = [] := List.eq_nil_of_length_eq_zero (by omega)
        simpa [h1, hl] using hw
    unfold Pure.eval worker
    simp only [run, hb]
    apply iterateWord
    · right
      rw [List.take_of_length_le hb.le]
      exact ⟨_,rfl,hb⟩
    · intro i y hi hy
      simp only [lifted, Prim.eval]
      have hylen : y.length ≤ m := by
        rcases hy with h | ⟨_,_,h⟩
        · exact h.1
        · omega
      split
      · rename_i ht
        rw [List.take_of_length_le hylen]
        exact Or.inl ⟨hylen, ht⟩
      · rename_i ht
        rcases hy with h | ⟨l,hl,hlen⟩
        · exact (ht h.2).elim
        have hn : l ≠ [] := by
          intro h
          apply ht
          simpa [hl,h] using hw.2
        rw [List.take_of_length_le (by rw [List.length_dropLast]; omega)]
        right
        refine ⟨l.dropLast, ?_, by rw [List.length_dropLast]; omega⟩
        rw [hl, List.dropLast_append_of_ne_nil hn]
  · unfold Pure.eval worker
    rw [run, run]

theorem pnpParallel : PNP L → Parallel L := by
  rintro ⟨q,V,c,h⟩
  let d : Code q Reply q .bit := seq ask fst
  refine ⟨q,V,worker V,sub d c,?_⟩
  intro σ o ho x s
  have hd : ∀ y t, Prod.map id (fun _ => ()) (d.run o y t) = membership V y () := by
    classical
    intro y t
    have H := ho y t
    simp only [d, run, Prod.map, id_eq, membership, Prod.mk.injEq, and_true]
    unfold Response at H
    split at H
    · rename_i he
      rw [he, eq_comm, decide_eq_true_eq]
      exact ⟨_, H.1⟩
    · rename_i he
      have hn : ¬ ∃ w, V.accepts y w := by
        rintro ⟨w,hw⟩
        exact H.2 (workerOk V y w hw)
      simp [hn, Bool.eq_false_iff.mpr he]
  have E := congrArg Prod.fst (simulate o (membership V) (fun _ => ()) d hd c x s)
  simp only [Prod.map, id_eq] at E
  rw [E]
  exact h x ()

def prefixes (V : Verifier q) : Verifier (.prod q .word) where
  bound := seq fst (liftP V.bound)
  test := branch (seq (pair (seq fst snd) snd) (prim .initialSegment))
    (seq (pair (seq fst fst) snd) (liftP V.test)) (const false)

def possible (V : Verifier q) (x : q.Val) (p : Word) : Prop :=
  ∃ w, p <+: w ∧ V.accepts x w

theorem query (V : Verifier q) (x : q.Val) (p : Word) :
    (membership (prefixes V) (x,p) ()).1 = true ↔ possible V x p := by
  classical
  simp only [membership, decide_eq_true_eq, possible]
  apply exists_congr
  intro w
  simp only [Verifier.accepts, prefixes, Pure.eval, run, lifted, Prim.eval]
  split
  · rename_i h
    exact ⟨fun a => ⟨of_decide_eq_true h, a⟩, fun a => a.2⟩
  · rename_i h
    have hn : ¬ p <+: w := fun hp => h (decide_eq_true hp)
    simp [hn]

def advance (V : Verifier q) :
    Code (.prod q .word) .bit (.prod q .word) .word :=
  let add := fun (t : Bool) => seq (pair snd (const t)) (prim .snoc)
  branch (liftP V.test) snd
    (branch (seq (pair fst (add false)) ask) (add false) (add true))

def search (V : Verifier q) : Code (.prod q .word) .bit q Reply :=
  let m := liftP V.bound
  branch (seq (pair ident (const [])) ask)
    (pair (const true) (loop m m (const []) (advance V))) (const (false, []))

theorem possLength {V : Verifier q} {x : q.Val} {p : Word} (h : possible V x p) :
    p.length ≤ (V.bound.eval x).length := by
  obtain ⟨_, hp, hw⟩ := h
  exact hp.length_le.trans hw.1

theorem extendPossible {V : Verifier q} {x : q.Val} {p : Word}
    (h : possible V x p) (ht : V.test.eval (x,p) ≠ true) :
    possible V x (p ++ [false]) ∨ possible V x (p ++ [true]) := by
  obtain ⟨w, ⟨l,rfl⟩,hw⟩ := h
  cases l with
  | nil => exact (ht (by simpa only [List.append_nil] using hw.2)).elim
  | cons t l =>
    have H : possible V x (p ++ [t]) :=
      ⟨_, ⟨l, by simp⟩, hw⟩
    cases t
    · exact Or.inl H
    · exact Or.inr H

theorem searchOk (V : Verifier q) (x : q.Val) (s : Unit) :
    Response V.accepts x ((search V).run (membership (prefixes V)) x s).1 := by
  cases s
  simp only [search, run, lifted, Response]
  split
  · rename_i h
    rw [if_pos rfl]
    let m := (V.bound.eval x).length
    let I := fun (i : ℕ) (p : Word) => V.accepts x p ∨ (possible V x p ∧ i ≤ p.length)
    have finish (p : Word) (hp : I m p) : V.accepts x p := by
      rcases hp with ha | ⟨hp,hl⟩
      · exact ha
      obtain ⟨w, hw, ha⟩ := hp
      have he := hw.eq_of_length (le_antisymm hw.length_le (ha.1.trans hl))
      exact he.symm ▸ ha
    apply finish
    apply iterateWord
    · rw [List.take_nil]
      exact Or.inr ⟨(query V x []).mp h, Nat.zero_le _⟩
    · intro i p _ hp
      simp only [advance, run, lifted, Prim.eval]
      have hposs : possible V x p := by
        rcases hp with ha | ha
        · exact ⟨p,List.prefix_refl _,ha⟩
        · exact ha.1
      split
      · rename_i ht
        rw [List.take_of_length_le (possLength hposs)]
        exact Or.inl ⟨possLength hposs, ht⟩
      · rename_i ht
        have hl := (hp.resolve_left (fun ha => ht ha.2)).2
        have add (t : Bool) (ha : possible V x (p ++ [t])) :
            I (i+1) ((p ++ [t]).take m) := by
          rw [List.take_of_length_le (possLength ha)]
          exact Or.inr ⟨ha, by simpa using hl⟩
        split
        · rename_i hf
          exact add false ((query V x _).mp hf)
        · rename_i hf
          exact add true ((extendPossible hposs ht).resolve_left (fun H => hf ((query V x _).mpr H)))
  · rename_i h
    rw [if_neg (by decide : false ≠ true)]
    refine ⟨rfl, ?_⟩
    rintro ⟨w,hw⟩
    exact h ((query V x []).mpr ⟨w, List.nil_prefix, hw⟩)

theorem askPnp : AskAndReceive L → PNP L := by
  rintro ⟨q,V,c,h⟩
  refine ⟨_, prefixes V, sub (search V) c, ?_⟩
  intro x s
  let o := membership (prefixes V)
  have he : (sub (search V) c).run o x s = c.run ((search V).run o) x s :=
    simulate o ((search V).run o) id (search V) (fun _ _ => rfl) c x s
  rw [he]
  exact h _ _ (searchOk V) x s

end OMA.Aux_mo_10972

open OMA.Aux_mo_10972

theorem OMA.solution : type_of% @OMA.S_mo_10972.main := by
  exact ⟨funext fun _ => propext ⟨askPnp, fun h => parallelAsk (pnpParallel h)⟩,
    funext fun _ => propext ⟨fun h => askPnp (parallelAsk h), pnpParallel⟩, randomEq⟩
