import OMAStatements.S_mo_355859
import Mathlib

-- Problem: mo-355859
-- Upstream: https://mathoverflow.net/questions/355859
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_355859
open OMA.S_mo_355859

variable {m n : ℕ}

lemma ren (t : ArithTerm m) (f : Fin m → Fin n) (e : Fin n → ℕ) :
    evalTerm e (renameTerm f t) = evalTerm (fun i => e (f i)) t := by
  induction t <;> simp [renameTerm, evalTerm, *]

lemma sub (t : ArithTerm m) (s : Fin m → ArithTerm n) (e : Fin n → ℕ) :
    evalTerm e (substTerm s t) = evalTerm (fun i => evalTerm e (s i)) t := by
  induction t <;> simp [substTerm, evalTerm, *]

lemma lifted (s : Fin m → ArithTerm n) (e : Fin n → ℕ) (k : ℕ) :
    (fun i => evalTerm (Fin.cases k e) (liftSubst s i)) =
      Fin.cases k (fun i => evalTerm e (s i)) := by
  funext i
  cases i using Fin.cases <;> simp [liftSubst, evalTerm, ren]

lemma sem (p : ArithForm m) (s : Fin m → ArithTerm n) (e : Fin n → ℕ) :
    evalForm e (substForm s p) ↔ evalForm (fun i => evalTerm e (s i)) p := by
  induction p generalizing n <;> simp [substForm, evalForm, sub, *, lifted]

lemma instanceTruth (p : ArithForm 1) (k : ℕ) :
    evalForm Fin.elim0 (inst0 k p) ↔ evalForm (Fin.cases k Fin.elim0) p := by
  have num : evalTerm Fin.elim0 (numeral k) = k := by
    induction k <;> simp [numeral, evalTerm, *]
  unfold inst0
  rw [sem]
  have h : (fun _ : Fin 1 => evalTerm Fin.elim0 (numeral k)) =
      (Fin.cases k Fin.elim0 : Fin 1 → ℕ) := by
    funext i
    fin_cases i
    exact num
  rw [h]

def depth : {n : ℕ} → ArithForm n → ℕ
  | _, .eq _ _ | _, .neq _ _ => 1
  | _, .and p q | _, .or p q => depth p + depth q + 1
  | _, .all p | _, .ex p => depth p + 1

lemma depthSub (p : ArithForm m) (s : Fin m → ArithTerm n) :
    depth (substForm s p) = depth p := by
  induction p generalizing n <;> simp [substForm, depth, *]

lemma complete (d : ℕ) (p : ArithForm 0) (hd : depth p ≤ d)
    (h : evalForm Fin.elim0 p) : OmegaProof p := by
  induction d generalizing p with
  | zero => cases p <;> simp [depth] at hd
  | succ d ih =>
    cases p <;> simp only [depth] at hd <;> rw [evalForm] at h
    · exact .eq_true _ _ h
    · exact .neq_true _ _ h
    · exact .and_intro (ih _ (by omega) h.1) (ih _ (by omega) h.2)
    · rcases h with a | b
      · exact .or_left (ih _ (by omega) a)
      · exact .or_right (ih _ (by omega) b)
    · apply OmegaProof.omega_rule
      intro k
      exact ih _ (by rw [inst0, depthSub]; omega) ((instanceTruth _ k).mpr (h k))
    · obtain ⟨k, hk⟩ := h
      exact .ex_intro k (ih _ (by rw [inst0, depthSub]; omega) ((instanceTruth _ k).mpr hk))

lemma sound (p : ArithForm 0) (h : OmegaProof p) : evalForm Fin.elim0 p := by
  induction h with
  | eq_true _ _ h | neq_true _ _ h => exact h
  | and_intro _ _ a b => exact ⟨a, b⟩
  | or_left _ a => exact Or.inl a
  | or_right _ b => exact Or.inr b
  | ex_intro k _ a => exact ⟨k, (instanceTruth _ k).mp a⟩
  | omega_rule _ a => exact fun k => (instanceTruth _ k).mp (a k)

end OMA.Aux_mo_355859

theorem OMA.solution : type_of% @OMA.S_mo_355859.main := by
  intro p
  exact ⟨OMA.Aux_mo_355859.sound p, OMA.Aux_mo_355859.complete _ p le_rfl⟩
