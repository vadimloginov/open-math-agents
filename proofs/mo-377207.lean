import OMAStatements.S_mo_377207
import Mathlib

-- Problem: mo-377207
-- Upstream: https://mathoverflow.net/questions/377207
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_377207
open OMA.S_mo_377207

theorem transfer (L : FOLang) (B : EMBlueprint L) (I : S_mo_377207.LinOrd)
    (hi : IsUncountableWellOrder I) (hw : WellFounded (emLt B I))
    (J : S_mo_377207.LinOrd) (hj : IsWellOrder J) : WellFounded (emLt B J) := by
  rw [wellFounded_iff_isEmpty_descending_chain] at hw ⊢
  constructor
  rintro ⟨f, hf⟩
  unfold emLt at hf
  choose m c hc s t hs ht hr using hf
  let U := Set.range (fun p : Σ n, Fin (m n) => c p.1 p.2)
  let S : S_mo_377207.LinOrd := {
    Carrier := U
    lt := fun x y => J.lt x.val y.val
    irrefl := fun x => J.irrefl x.val
    trans := fun a b => J.trans a b
    trichot := fun x y => (J.trichot x.val y.val).imp_right
      (fun h => h.imp_left Subtype.ext) }
  have ws : IsWellOrder S := InvImage.wf (fun x : U => x.val) hj
  have : Countable U := (Set.countable_range _).to_subtype
  obtain ⟨g,hg⟩ := Countable.exists_injective_nat U
  obtain ⟨e⟩ := hi.2 S ws ⟨g, fun _ _ h => hg h⟩
  let d (n : ℕ) (i : Fin (m n)) : S.Carrier := ⟨c n i, ⟨⟨n,i⟩, rfl⟩⟩
  let a (n : ℕ) (i : Fin (f n).n) : S.Carrier := d n (t n i)
  have ha (n) (i) : (show U from a n i).val = (f n).tuple i := ht n i
  let F (n : ℕ) : PreElem L I := ⟨(f n).n, (f n).term, fun i => e.toFun (a n i), by
    intro i j h
    apply e.map_lt
    change J.lt (show U from a n i).val (show U from a n j).val
    rw [ha, ha]
    exact (f n).hinc i j h⟩
  apply hw.false
  refine ⟨F, fun n => ⟨m n, fun i => e.toFun (d n i),
    fun i j h => e.map_lt (show S.lt (d n i) (d n j) from hc n i j h),
    s n, t n, ?_, fun _ => rfl, hr n⟩⟩
  intro i
  change e.toFun (d n (s n i)) = e.toFun (a (n+1) i)
  exact congrArg e.toFun (Subtype.ext ((hs n i).trans (ha (n+1) i).symm))

theorem bend (a u v : ℚ) (hu : a < u) (hv : a < v) :
    ∃ e : ℚ ≃o ℚ, e u = v ∧ ∀ x ≤ a, e x = x := by
  let k := (v-a)/(u-a)
  have hk : 0 < k := div_pos (by linarith) (by linarith)
  let f (x : ℚ) := if x ≤ a then x else a + (x-a)*k
  have hm : StrictMono f := by
    intro x y h
    unfold f
    split_ifs with hx hy
    · exact h
    · exact lt_of_le_of_lt hx (lt_add_of_pos_right _ (mul_pos (by linarith) hk))
    · linarith
    · exact add_lt_add_right (mul_lt_mul_of_pos_right (by linarith) hk) _
  have hs : Function.Surjective f := by
    intro y
    by_cases h : y ≤ a
    · exact ⟨y, if_pos h⟩
    have hp : 0 < (y-a)/k := div_pos (by linarith) hk
    refine ⟨a + (y-a)/k, ?_⟩
    rw [show f _ = _ from if_neg (by linarith : ¬ a + (y-a)/k ≤ a),
      add_sub_cancel_left, div_mul_cancel₀ _ hk.ne']
    ring
  refine ⟨hm.orderIsoOfSurjective f hs, ?_, fun x h => if_pos h⟩
  change f u = v
  simp only [f, if_neg hu.not_ge, k]
  rw [mul_div_cancel₀ _ (sub_pos.mpr hu).ne']
  ring

theorem align {n : ℕ} (a b : Fin n → ℚ) (ha : StrictMono a) (hb : StrictMono b) :
    ∃ e : ℚ ≃o ℚ, ∀ i, e (a i) = b i := by
  induction n with
  | zero => exact ⟨OrderIso.refl _, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨e,he⟩ := ih (fun i => a i.castSucc) (fun i => b i.castSucc)
      (fun _ _ h => ha (Fin.castSucc_lt_castSucc_iff.mpr h))
      (fun _ _ h => hb (Fin.castSucc_lt_castSucc_iff.mpr h))
    let l := Fin.last n
    have hcut : ∃ r : ℚ, r < e (a l) ∧ r < b l ∧ ∀ i : Fin n, b i.castSucc ≤ r := by
      cases n with
      | zero => exact ⟨min (e (a l)) (b l) - 1, by linarith [min_le_left (e (a l)) (b l)],
          by linarith [min_le_right (e (a l)) (b l)], fun i => Fin.elim0 i⟩
      | succ m =>
        refine ⟨b (Fin.last m).castSucc, ?_, hb (Fin.castSucc_lt_last _),
          fun i => hb.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))⟩
        rw [← he]
        exact e.strictMono (ha (Fin.castSucc_lt_last _))
    obtain ⟨r,h₁,h₂,h₃⟩ := hcut
    obtain ⟨d,hd,hfix⟩ := bend r _ _ h₁ h₂
    refine ⟨e.trans d, fun i => Fin.lastCases (motive := fun j => d (e (a j)) = b j)
      hd (fun j => ?_) i⟩
    rw [he, hfix _ (h₃ j)]

def lang : FOLang := ⟨fun k => Fin k × Fin k, fun k => Fin k × Fin k, (0,1)⟩

def rel {α : Type} [LinearOrder α] (x y : α × α) : Prop :=
  (y.1 = y.2 ∧ (x.1 ≠ x.2 ∨ x.1 < y.1)) ∨
  (y.1 < y.2 ∧ x.2 = y.2 ∧ y.1 < x.1 ∧ x.1 < x.2)

abbrev model (α : Type) [LinearOrder α] : Structure lang where
  Dom := α × α
  interpFunc := fun f a => ((a f.1).1, (a f.2).1)
  interpRel := fun r a => rel (a r.1) (a r.2)

def diag {α : Type} (x : α) := (x,x)

def pairMap {α β : Type} (e : α → β) (p : α × α) := (e p.1,e p.2)

theorem termMap {α β : Type} [LinearOrder α] [LinearOrder β] {n}
    (e : α → β) (a : Fin n → α × α) (t : Term lang n) :
    evalTerm (model β) (fun i => pairMap e (a i)) t =
      pairMap e (evalTerm (model α) a t) := by
  induction t with
  | var => rfl
  | app f args ih => simp only [evalTerm, ih]; rfl

theorem satMap (e : ℚ ≃o ℚ) {n} (φ : Formula lang n) (a : Fin n → ℚ × ℚ) :
    Satisfies (model ℚ) a φ ↔ Satisfies (model ℚ) (fun i => pairMap e (a i)) φ := by
  induction φ with
  | bot => rfl
  | imp p q hp hq => simp only [Satisfies, ← hp, ← hq]
  | eq t u =>
    simp only [Satisfies, termMap]
    simp [pairMap]
    exact Prod.ext_iff
  | rel r args =>
    simp only [Satisfies, termMap]
    simp [model, rel, pairMap]
  | all p ih =>
    simp only [Satisfies]
    have h : Function.Surjective (pairMap e) :=
      fun x => ⟨(e.symm x.1,e.symm x.2), by simp [pairMap]⟩
    refine (forall_congr' fun x => (ih (consEnv x a)).trans ?_).trans h.forall.symm
    have hc : (fun i => pairMap e (consEnv x a i)) =
        consEnv (pairMap e x) (fun i => pairMap e (a i)) := by
      funext i
      unfold consEnv
      split <;> rfl
    rw [hc]

def blue : EMBlueprint lang where
  witness := model ℚ
  indOrd := NatOrder
  seq := id
  seq_strict := fun _ _ h => h
  indMap := fun n : ℕ => diag (n : ℚ)
  isIndisc := by
    constructor
    · intro x y h
      exact Or.inl ⟨rfl, Or.inr (Nat.cast_lt.mpr (show Nat.lt x y from h))⟩
    intro n φ a b ha hb
    obtain ⟨e,he⟩ := align (fun i => (Nat.cast (a i) : ℚ)) (fun i => (Nat.cast (b i) : ℚ))
      (fun i j h => Nat.cast_lt.mpr (ha i j h)) (fun i j h => Nat.cast_lt.mpr (hb i j h))
    exact (satMap e φ (fun i => diag (Nat.cast (a i) : ℚ))).trans (by simp [pairMap, diag, he])

theorem renamed {L : FOLang} (M : Structure L) {n m} (a : Fin m → M.Dom)
    (s : Fin n → Fin m) (t : Term L n) :
    evalTerm M a (renameTerm s t) = evalTerm M (fun i => a (s i)) t := by
  induction t with
  | var => rfl
  | app f args ih => simp only [renameTerm, evalTerm, ih]

def value (p : PreElem lang NatOrder) : ℕ × ℕ :=
  evalTerm (model ℕ) (fun i => diag (p.tuple i : ℕ)) p.term

theorem readTerm (p : PreElem lang NatOrder) {m} (c : Fin m → ℕ)
    (s : Fin p.n → Fin m) (hs : ∀ i, c (s i) = p.tuple i) :
    evalTerm (model ℚ) (fun i : Fin m => diag (Nat.cast (c i) : ℚ)) (renameTerm s p.term) =
      pairMap (Nat.cast : ℕ → ℚ) (value p) := by
  erw [renamed]
  simp only [hs]
  exact termMap (Nat.cast : ℕ → ℚ) (fun i => diag (p.tuple i : ℕ)) p.term

def rank (x : ℕ × ℕ) : ℕ ×ₗ ℕ :=
  if x.1 = x.2 then toLex (1,x.1) else toLex (0,x.2-x.1)

theorem decrease (x y : ℕ × ℕ) (h : rel x y) : rank x < rank y := by
  unfold rank
  rcases h with ⟨hy,hx⟩ | ⟨hy,h₁,h₂,h₃⟩
  · rw [if_pos hy]
    split
    · exact Prod.Lex.right _ (by omega)
    · exact Prod.Lex.left _ _ (by decide)
  · rw [if_neg h₃.ne, if_neg hy.ne]
    exact Prod.Lex.right _ (by omega)

theorem natWF : WellFounded (emLt blue NatOrder) := by
  apply (InvImage.wf (fun p => rank (value p)) wellFounded_lt).mono
  rintro p q ⟨m,c,hc,s,t,hs,ht,h⟩
  apply decrease
  have H := (blue.isIndisc.2 m _ (fun i => blue.seq i.val) c
    (fun i j hij => blue.seq_strict _ _ hij) hc).mp h
  let a := fun i : Fin m => diag (Nat.cast (c i) : ℚ)
  change rel (evalTerm (model ℚ) a (renameTerm s p.term))
    (evalTerm (model ℚ) a (renameTerm t q.term)) at H
  erw [readTerm p c s hs, readTerm q c t ht] at H
  simpa [rel, pairMap] using H

def binary : Term lang 2 := .app (k := 2) (0,1) (fun i => .var i)

theorem distinct (x y z : ℕ) (h : NatOrder.lt x y) (k : NatOrder.lt x z)
    (l : NatOrder.lt y z) :
    ¬ emEqv blue NatOrder (emEval2 NatOrder binary x y h) (emEval2 NatOrder binary x z k) := by
  rintro ⟨m,c,hc,s,t,hs,ht,H⟩
  change Fin 2 → Fin m at s t
  have E := (blue.isIndisc.2 m _ (fun i => blue.seq i.val) c
    (fun i j hij => blue.seq_strict _ _ hij) hc).mp H
  change ((Nat.cast (c (s 0)) : ℚ), (Nat.cast (c (s 1)) : ℚ)) =
    ((Nat.cast (c (t 0)) : ℚ), (Nat.cast (c (t 1)) : ℚ)) at E
  have e : c (s 1) = c (t 1) := Nat.cast_injective (R := ℚ) (congrArg Prod.snd E)
  exact (show y < z from l).ne ((hs (1 : Fin 2)).symm.trans (e.trans (ht (1 : Fin 2))))

def triple {α : Type} (x y z : α) (i : Fin 3) : α :=
  if i.val = 0 then x else if i.val = 1 then y else z

theorem inc {I : S_mo_377207.LinOrd} {x y z : I.Carrier} (h : I.lt x y) (k : I.lt y z) :
    IsStrictInc I (triple x y z) := by
  intro i j hij
  unfold triple
  split_ifs <;> first | exact h | exact k | exact I.trans h k | omega

theorem bad (I : S_mo_377207.LinOrd) (f : ℕ → I.Carrier) (z : I.Carrier)
    (hf : ∀ n, I.lt (f n) (f (n+1))) (hz : ∀ n, I.lt (f n) z) :
    ¬ WellFounded (emLt blue I) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  intro hw
  apply hw.false
  refine ⟨fun n => emEval2 I binary (f n) z (hz n), fun n =>
    ⟨3, triple (f n) (f (n+1)) z, inc (hf n) (hz (n+1)),
      fun i => if i.val = 0 then 1 else 2, fun i => if i.val = 0 then 0 else 2,
      ?_, ?_, ?_⟩⟩
  · intro i
    change Fin 2 at i
    fin_cases i <;> rfl
  · intro i
    change Fin 2 at i
    fin_cases i <;> rfl
  · change rel ((↑(1 : ℕ) : ℚ), (↑(2 : ℕ) : ℚ)) ((↑(0 : ℕ) : ℚ), (↑(2 : ℕ) : ℚ))
    norm_num [rel]

theorem plusWF : IsWellOrder OmegaPlusOne := by
  let f : Option ℕ → ℕ ×ₗ ℕ
    | none => toLex (1,0)
    | some n => toLex (0,n)
  change WellFounded omegaPlusOneLt
  apply (InvImage.wf f wellFounded_lt).mono
  intro x y h
  cases x with
  | none => exact False.elim h
  | some n =>
    cases y with
    | none => exact Prod.Lex.left _ _ (show (0 : ℕ) < 1 by decide)
    | some m => exact Prod.Lex.right _ (show n < m from h)

theorem below (x y : ℕ) (h : NatOrder.lt x y) :
    emLt blue NatOrder (emEval2 NatOrder binary x y h) (emIndisc lang NatOrder x) := by
  refine ⟨2, _, (emEval2 NatOrder binary x y h).hinc, fun i => i, fun _ => 0,
    fun _ => rfl, fun _ => rfl, ?_⟩
  change rel ((↑(0 : ℕ) : ℚ), (↑(1 : ℕ) : ℚ)) ((↑(0 : ℕ) : ℚ), (↑(0 : ℕ) : ℚ))
  norm_num [rel]

def pick (j : Fin 3) (i : Fin 2) : Fin 3 := if i.val = 0 then 0 else j

theorem test {L : FOLang} (M : Structure L) {I : S_mo_377207.LinOrd} (ι : I.Carrier → M.Dom)
    (t : Term L 2) (x y z : I.Carrier) :
    Satisfies M (fun i => ι (triple x y z i))
      (.eq (renameTerm (pick 1) t) (renameTerm (pick 2) t)) ↔
    evalTerm M (fun i => if i.val = 0 then ι x else ι y) t =
    evalTerm M (fun i => if i.val = 0 then ι x else ι z) t := by
  rw [Satisfies, renamed, renamed]
  have h (j : Fin 3) :
      (fun i => ι (triple x y z (pick j i))) =
      (fun i : Fin 2 => if i.val = 0 then ι x else ι (triple x y z j)) := by
    funext i
    fin_cases i <;> rfl
  rw [h, h]
  rfl

end OMA.Aux_mo_377207

open OMA.S_mo_377207 OMA.Aux_mo_377207

theorem OMA.solution : type_of% @OMA.S_mo_377207.main := by
  refine ⟨transfer, ⟨lang, blue, binary, natWF, ?_, ?_, below, distinct⟩, ?_⟩
  · exact bad OmegaPlusOne some none (fun n => Nat.lt_succ_self n) (fun _ => trivial)
  · intro I hi hw
    exact bad OmegaPlusOne some none (fun n => Nat.lt_succ_self n) (fun _ => trivial)
      (transfer lang blue I hi hw OmegaPlusOne plusWF)
  · rintro L M I ι hi ⟨a, ⟨f,hf⟩,hu⟩ t ht x y z h k
    by_contra hn
    apply hu
    let F (d : {d // I.lt a d}) : {w // structLt M w (ι a)} :=
      ⟨_, ht a d.val d.property⟩
    refine ⟨fun d => f (F d), ?_⟩
    intro b c he
    have eq := congrArg Subtype.val (hf (F b) (F c) he)
    have ne (u v : {d // I.lt a d}) (huv : I.lt u.val v.val) :
        (F u).val ≠ (F v).val := by
      intro e
      apply hn
      apply (test M ι t x y z).mp
      exact (hi.2 3 _ _ _ (inc u.property huv) (inc h k)).mp
        ((test M ι t a u.val v.val).mpr e)
    rcases I.trichot b.val c.val with hbc | hbc | hbc
    · exact (ne b c hbc eq).elim
    · exact Subtype.ext hbc
    · exact (ne c b hbc eq.symm).elim
