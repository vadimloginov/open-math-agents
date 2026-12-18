import OMAStatements.S_mo_450746
import Mathlib

-- Problem: mo-450746
-- Upstream: https://mathoverflow.net/questions/450746
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_450746.main := by
  intro ι ops
  letI := OMA.S_mo_450746.graphStructure ops
  have key : ∀ n (r : ι n) xs y,
      (OMA.S_mo_450746.graphFormula n r).Realize xs (fun _ => y) ↔ ops n r xs = some y := by
    intro n r xs y
    show ops n r _ = some _ ↔ _
    have h1 : (Fin.init fun i => FirstOrder.Language.Term.realize (Sum.elim xs (fun _ => y))
        ((Fin.lastCases (FirstOrder.Language.Term.var (Sum.inr 0))
          (fun i => FirstOrder.Language.Term.var (Sum.inl i)) :
            Fin (n + 2) → (OMA.S_mo_450746.graphLanguage ι).Term (Fin (n + 1) ⊕ Fin 1)) i)) = xs := by
      funext i; simp [Fin.init]
    rw [h1]; simp
  have hcl : ∀ S : Set Ordinal, OMA.S_mo_450746.OpClosed ops S ↔
      ∀ n r xs, (∀ i, xs i ∈ S) → (ops n r xs).getD (xs 0) ∈ S := by
    intro S
    constructor
    · intro h n r xs hx
      cases e : ops n r xs with
      | none => simpa using hx 0
      | some y => simpa using h n r xs y hx e
    · intro h n r xs y hx e
      simpa [e] using h n r xs hx
  refine ⟨fun n r xs => (ops n r xs).getD (xs 0), key, ?_, hcl, ?_⟩
  · intro n r xs h
    rw [FirstOrder.Language.BoundedFormula.realize_ex] at h
    obtain ⟨y, hy⟩ := h
    have hy' : (OMA.S_mo_450746.graphFormula n r).Realize xs (fun _ => y) := by
      convert hy using 2
      rename_i i; fin_cases i; rfl
    have : ops n r xs = some y := (key n r xs y).1 hy'
    rw [key]; simp [this]
  · intro A
    unfold OMA.S_mo_450746.hull
    congr 1; ext S; simp only [Set.mem_ofPred_eq, hcl]
