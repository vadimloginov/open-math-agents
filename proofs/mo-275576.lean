import OMAStatements.S_mo_275576
import Mathlib

-- Problem: mo-275576
-- Upstream: https://mathoverflow.net/questions/275576
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_275576
open OMA.S_mo_275576 Encodable Denumerable Nat.Partrec.Code Primrec

lemma atPR : Primrec₂ atom :=
  .mk (primrec₂_comp.comp ((Primrec.ofNat Fml).comp fst)
    ((Primrec.ofNat Fml).comp (Primrec.encode.comp snd)))

lemma allPR : Primrec₂ all :=
  .mk (primrec₂_prec.comp ((Primrec.ofNat Fml).comp fst) snd)

lemma basePR : Primrec₂ base :=
  .mk (primrec_rfind'.comp (primrec₂_pair.comp ((Primrec.ofNat Fml).comp fst) snd))

lemma impPR : Primrec₂ impl := primrec₂_pair
lemma negPR : Primrec neg := impPR.comp Primrec.id (const bot)
lemma exPR : Primrec₂ ex := .mk (negPR.comp (allPR.comp fst (negPR.comp snd)))
lemma andPR : Primrec₂ conj := .mk (negPR.comp (impPR.comp fst (negPR.comp snd)))
lemma iffPR : Primrec₂ iffF := .mk (andPR.comp (impPR.comp fst snd) (impPR.comp snd fst))
lemma memPR : Primrec₂ mem := .mk (atPR.comp (const 1)
  (list_cons.comp fst (list_cons.comp snd (const []))))
lemma eqPR : Primrec₂ equals := .mk (atPR.comp (const 0)
  (list_cons.comp fst (list_cons.comp snd (const []))))

lemma sepPR : Primrec₂ separation := .mk <|
  exPR.comp (nat_add.comp fst (const 1)) (allPR.comp (const 0)
    (iffPR.comp (memPR.comp (const 0) (nat_add.comp fst (const 1)))
      (andPR.comp (memPR.comp (const 0) fst) (basePR.comp fst snd))))

lemma repPR : Primrec₂ replacement := .mk <|
  impPR.comp (allPR.comp (const 0) (impPR.comp (memPR.comp (const 0) fst)
    (exPR.comp (const 1) (andPR.comp (basePR.comp fst snd)
      (allPR.comp (nat_add.comp fst (const 2))
        (impPR.comp (eqPR.comp (nat_add.comp fst (const 2)) (const 1))
          (allPR.comp (const 1) (impPR.comp (basePR.comp fst snd)
            (eqPR.comp (const 1) (nat_add.comp fst (const 2)))))))))))
    (exPR.comp (nat_add.comp fst (const 1)) (allPR.comp (const 1)
      (iffPR.comp (memPR.comp (const 1) (nat_add.comp fst (const 1)))
        (exPR.comp (const 0) (andPR.comp (memPR.comp (const 0) fst) (basePR.comp fst snd))))))

lemma boolPR : Primrec (fun p : ℕ × ℕ => p.1 == p.2) := by
  have h : (fun p : ℕ × ℕ => p.1 == p.2) = (fun p => decide (p.1 = p.2)) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp
  rw [h]
  exact Primrec.eq.decide

lemma zPR : Primrec zfc :=
  Primrec.cond (boolPR.comp (fst.pair (const 0)))
    ((list_getD (impl bot bot)).comp (const finiteZFC) (fst.comp snd))
    (Primrec.cond (boolPR.comp (fst.pair (const 1)))
      (sepPR.comp (nat_add.comp (fst.comp snd) (const 2)) (snd.comp snd))
      (repPR.comp (nat_add.comp (fst.comp snd) (const 2)) (snd.comp snd)))

lemma skPR : Primrec₂ OMA.S_mo_275576.skolem := by
  have r : Primrec (fun n => (List.range n).map Nat.succ) :=
    list_map (g := fun _ => Nat.succ) list_range (.mk (Primrec.succ.comp snd))
  exact .mk <| impPR.comp (exPR.comp (const 0) (basePR.comp (nat_add.comp fst (const 1)) snd))
    (allPR.comp (const 0) (impPR.comp
      (atPR.comp (nat_add.comp (Primrec.encode.comp snd) (const 2))
        (list_cons.comp (const 0) (r.comp fst)))
      (basePR.comp (nat_add.comp fst (const 1)) snd)))

lemma extPR : Primrec extended :=
  Primrec.cond fst (skPR.comp (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd)))
    (primrec_rfind'.comp (primrec₂_comp.comp (const bot) (zPR.comp snd)))

variable {E : Member} {f : Functions} {ρ : ℕ → ℕ} {i n : ℕ} {p : Fml}

lemma satEx : sat E (ex i p) f ρ ↔ ∃ x, sat E p f (Function.update ρ i x) := by
  simp [ex, neg, impl, bot, all, sat]

lemma satGraph {s : ℕ} {xs : List ℕ} :
    sat E (graph s i xs) f ρ ↔ f (s, xs.map ρ) = ρ i := by
  simp [graph, atom, sat, evalAtom]

def args (n : ℕ) (ρ : ℕ → ℕ) := ((List.range n).map Nat.succ).map ρ

lemma satBase {x : ℕ} :
    sat E (base (n+1) p) f (Function.update ρ 0 x) ↔ setSat E p (x :: args n ρ) := by
  simp only [base, sat, encode_ofNat, setSat]
  apply iff_of_eq
  congr 1
  funext j
  cases j with
  | zero => simp [List.getD]
  | succ j =>
    by_cases h : j < n <;> simp [args, List.getD, h]

lemma satSk :
    sat E (OMA.S_mo_275576.skolem n p) f ρ ↔
    ((∃ x, setSat E p (x :: args n ρ)) →
      setSat E p (f (encode p, args n ρ) :: args n ρ)) := by
  unfold OMA.S_mo_275576.skolem
  simp only [impl, sat, satEx, all, encode_ofNat, satGraph, satBase,
    Function.update_self, List.map_map, Function.comp_def,
    Function.update_of_ne (Nat.succ_ne_zero _)]
  simp [args, Function.comp_def]

lemma expandModel (h : IsZFC E) : ∃ f, SatTheory extended E f := by
  refine ⟨fun q => Classical.epsilon (fun x => setSat E (Denumerable.ofNat Fml q.1)
    (x :: q.2)), ?_⟩
  rintro ⟨b, q⟩ ρ
  cases b
  · simpa only [extended, cond_false, reduct, sat] using h q ρ
  · simp only [extended, cond_true, satSk, ofNat_encode]
    exact fun h => Classical.epsilon_spec h

lemma getZFC (h : SatTheory extended E f) : IsZFC E := by
  intro q ρ
  simpa only [extended, cond_false, reduct, sat] using h (false, q) ρ

lemma getWitness (h : SatTheory extended E f) (xs : List ℕ)
    (hex : sat E (ex i p) (fun _ => 0) (fun j => xs.getD j 0)) :
    witnessAt E f i p xs := by
  let r := fun j => (0 :: xs).getD j 0
  have ha : args xs.length r = xs := by
    apply List.ext_getElem
    · simp [args]
    · intro j _ hj
      simp [args, r, List.getD, hj]
  have hs := satSk.mp (show sat E (OMA.S_mo_275576.skolem xs.length (selectAt i p)) f r from
    h (true, 0, xs.length, selectAt i p) r)
  rw [ha] at hs
  simp only [setSat, selectAt, sat, encode_ofNat, List.getD_eq_getElem?_getD,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at hs
  exact hs (satEx.mp hex)

lemma witnesses (h : SatTheory extended E f) : ComputesWitnesses E f := by
  have z := getZFC h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    apply getWitness h
    have hr : sat E (impl (ex 1 (mem 1 0)) (ex 1 (regularAt 0 1 2))) (fun _ => 0)
        (fun j => [a].getD j 0) := z (0, 6, bot) _
    rw [impl, sat] at hr
    apply hr
    rw [satEx]
    simpa [mem, atom, sat, evalAtom, List.getD] using ha
  · intro a p xs
    apply getWitness h
    exact z (1, xs.length, p) _
  · intro a b
    apply getWitness h
    exact z (0, 2, bot) _
  · intro a
    apply getWitness h
    exact z (0, 3, bot) _
  · intro a
    apply getWitness h
    exact z (0, 4, bot) _
  · intro a
    apply getWitness h
    exact z (0, 7, bot) _

end OMA.Aux_mo_275576

open OMA.S_mo_275576 OMA.Aux_mo_275576

theorem OMA.solution : type_of% @OMA.S_mo_275576.main := by
  rintro ⟨E, h⟩ A hA
  obtain ⟨M, f, ht, hm, hf⟩ := hA extended extPR.to_comp ⟨E, expandModel h⟩
  exact ⟨M, f, getZFC ht, hm, boolPR.to_comp, hf, witnesses ht⟩
