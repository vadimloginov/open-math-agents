import OMAStatements.S_mo_456572
import Mathlib

-- ID: mo-456572
-- UTC: 2026-12-25T19:11:41Z
-- Source: ca1be0bb408968fde563e0c103c2ea3c5e1b8563
-- Model: GPT-6
-- A single binary relation forces every dominating structure to have a true
-- sentence without a computable realizer. Incomparability and infinitely
-- many distinct degrees still require separations between such structures.
open OMA.S_mo_456572 Nat.Partrec.Code Denumerable Encodable

theorem OMA.partial_1 (e : ℕ) : Partrec (oracleEval e (fun _ => 0)) := by
  cases e with
  | zero => exact Computable.id
  | succ e =>
    have h : Primrec (fun n : ℕ => List.replicate n (0 : ℕ)) := by
      refine (Primrec.list_map Primrec.list_range (g := fun _ _ => (0 : ℕ))
        (Primrec.const 0)).of_eq ?_
      intro n
      simp
    refine Partrec.of_eq (Partrec.rfindOpt (f := fun x stage => evaln stage.unpair.2 (ofNatCode e) (Nat.pair x (encode (List.replicate stage.unpair.1 (0 : ℕ))))) ?_) ?_
    · exact (primrec_evaln.comp
      (((Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).pair
            (Primrec.const (ofNatCode e))).pair
            (Primrec₂.natPair.comp Primrec.fst (Primrec.encode.comp
              (h.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))))))).to_comp

    · intro x
      simp only [oracleEval, List.ofFn_const]
 
theorem OMA.partial_2 :
    ∃ A : Presentation, ∀ B : Presentation, SKLe A B →
      ∃ q : Formula, q.valid B 0 ∧ q.holds B [] ∧
        ∀ e : ℕ, ¬ q.realizes B (fun _ => 0) [] e := by
  classical
  let R := fun (x t : ℕ) => (evaln t (ofNat Nat.Partrec.Code x) 0).isSome
  have hr : Primrec₂ R := (Primrec.option_isSome.comp
    (primrec_evaln.comp ((Primrec.snd.pair ((Primrec.ofNat _).comp Primrec.fst)).pair
      (Primrec.const 0))))
  let A : Presentation := ⟨[], [2], fun _ _ => 0, fun _ l => R l.headI l.tail.headI,
    Computable.const 0, (hr.comp (Primrec.list_headI.comp Primrec.snd)
      (Primrec.list_headI.comp (Primrec.list_tail.comp Primrec.snd))).to_comp⟩
  let a : Atom := .relation 0 2 ![.var 1, .var 0]
  let p : Formula := .all (.disj (.ex (.atom a)) (.all (.negAtom a)))
  have hv : p.valid A 0 := by
    have ha : a.valid A 2 := by
      refine ⟨rfl, ?_⟩
      intro i
      fin_cases i
      · exact Nat.lt_succ_self 1
      · exact Nat.zero_lt_succ 1
    exact ⟨ha, ha⟩
  have ha (x t : ℕ) : a.holds A [t,x] ↔ R x t = true := by
    simp [a, Atom.holds, List.ofFn_succ, Term.value, A, List.headI]
  have hp : p.holds A [] := by
    simp only [p, Formula.holds]
    intro x
    exact or_iff_not_imp_right.mpr (by simp)
  refine ⟨A, ?_⟩
  rintro B ⟨trn, u, _, h⟩
  obtain ⟨q,hv',_,ht,hr'⟩ := h p hv hp
  refine ⟨q,hv',ht,?_⟩
  intro e he
  obtain ⟨d,_,hd⟩ := hr' (fun _ => 0) e he
  simp only [p, Formula.realizes, ha] at hd
  choose g hg hs using hd
  have cg := (OMA.partial_1 d).of_eq_tot hg
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_iff.mpr ⟨fun c => ((g (encode c)).unpair.1 == 1),
    Primrec.beq.to_comp.comp (Computable.fst.comp (Computable.unpair.comp
      (cg.comp Computable.encode))) (Computable.const 1), ?_⟩
  funext c
  apply propext
  simp only [beq_iff_eq]
  rcases hs (encode c) with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · simp only [R, ofNat_encode, Option.isSome_iff_exists] at h2
    obtain ⟨y,hy⟩ := h2
    exact iff_of_true (evaln_complete.mpr ⟨_,hy⟩).fst h1
  · refine iff_of_false (fun hc => ?_) (by omega)
    obtain ⟨t,ht'⟩ := evaln_complete.mp (Part.get_mem hc)
    obtain ⟨_,_,hn⟩ := h2 t
    apply hn
    simp [R, ofNat_encode, Option.isSome_iff_exists, show ∃ y, evaln t c 0 = some y from ⟨_,ht'⟩]

-- A sufficient condition in terms of unary projections of binary relations.
-- No transitivity theorem for the specific numbering of functionals is needed.
theorem OMA.partial_3 (A : ℕ → Presentation) (f : ℕ → ℕ → ℕ)
    (arity : ∀ i, (A i).relations[0]? = some 2)
    (upper : ∀ i (p : Formula), p.valid (A i) 0 → p.holds (A i) [] →
      ∃ e, p.realizes (A i) (f i) [] e)
    (lower : ∀ i j, i ≠ j → ¬ ∃ d : ℕ, ∀ x : ℕ, ∃ y ∈ oracleEval d (f j) x,
      (y.unpair.1 = 1 ↔ ∃ t, (A i).test 0 [x,t] = true)) :
    type_of% @OMA.S_mo_456572.main := by
  classical
  let S (B : Presentation) (g : ℕ → ℕ) := ∀ p : Formula, p.valid B 0 → p.holds B [] →
    ∃ e, p.realizes B g [] e
  have transfer {B C : Presentation} (h : SKLe B C) {g} (hg : S C g) : S B g := by
    obtain ⟨_,_,_,h⟩ := h
    intro p hv ht
    obtain ⟨q,hq,_,htq,htr⟩ := h p hv ht
    obtain ⟨e,he⟩ := hg q hq htq
    obtain ⟨d,_,hd⟩ := htr g e he
    exact ⟨d,hd⟩
  have sep (i j : ℕ) (h : S (A i) (f j)) : i = j := by
    by_contra hn
    apply lower i j hn
    let a : Atom := .relation 0 2 ![.var 1, .var 0]
    let p : Formula := .all (.disj (.ex (.atom a)) (.all (.negAtom a)))
    have hv : p.valid (A i) 0 := by
      have ha : a.valid (A i) 2 := by
        refine ⟨arity i, ?_⟩
        intro k
        fin_cases k
        · exact Nat.lt_succ_self 1
        · exact Nat.zero_lt_succ 1
      exact ⟨ha, ha⟩
    have hp : p.holds (A i) [] := by
      simp only [p, Formula.holds]
      intro x
      exact or_iff_not_imp_right.mpr (by simp)
    obtain ⟨d,hd⟩ := h p hv hp
    simp only [p, Formula.realizes] at hd
    refine ⟨d, fun x => ?_⟩
    obtain ⟨y,hy,hr⟩ := hd x
    refine ⟨y,hy,?_⟩
    have ha (t : ℕ) : a.holds (A i) [t,x] ↔ (A i).test 0 [x,t] = true := by
      simp [a, Atom.holds, List.ofFn_succ, Term.value]
    rcases hr with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact iff_of_true h1 ⟨_,(ha _).mp h2⟩
    · refine iff_of_false (by omega) ?_
      rintro ⟨t,ht⟩
      obtain ⟨_,_,hh⟩ := h2 t
      exact hh ((ha t).mpr ht)
  refine ⟨⟨A 0,A 1,fun h => Nat.zero_ne_one (sep 0 1 (transfer h (upper 1))),
    fun h => Nat.one_ne_zero (sep 1 0 (transfer h (upper 0)))⟩, ?_⟩
  intro l
  let T (B : Presentation) := {i : ℕ | S B (f i)}
  have unique (i) (B) (h : SKLe (A i) B ∧ SKLe B (A i)) : T B = {i} := by
    ext j
    exact ⟨fun hj => (sep i j (transfer h.1 hj)).symm,
      fun hj => by obtain rfl : j = i := hj; exact transfer h.2 (upper _)⟩
  have hi : Function.Injective (fun i : ℕ => ({i} : Set ℕ)) := by
    intro i j h
    simpa using h
  obtain ⟨i,hi'⟩ := ((l.map T).finite_toSet.preimage hi.injOn).exists_notMem
  exact ⟨A i, fun B hb h => hi' (show ({i} : Set ℕ) ∈ l.map T from
    List.mem_map.mpr ⟨B,hb,unique i B h⟩)⟩
