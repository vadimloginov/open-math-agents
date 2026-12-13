import OMAStatements.S_mo_266636
import Mathlib

-- Problem: mo-266636
-- Upstream: https://mathoverflow.net/questions/266636
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_266636

theorem OMA.solution : type_of% @OMA.S_mo_266636.main := by
  intro k _ n hn
  have contract (p : ℕ) (f : (Fin (p + 1) → ℤ) → k) (e : Fin (p + 1) → ℤ) :
      barDiff n (p + 1) f (Fin.cons n e) +
        barDiff n p (fun x => f (Fin.cons n x)) e = f e := by
    have drop (j : Fin (p + 1)) :
        (Fin.cons n e : Fin (p + 2) → ℤ) ∘ j.succ.succAbove =
          Fin.cons n (e ∘ j.succAbove) := by
      funext i
      cases i using Fin.cases <;> simp
    have tail : (Fin.cons n e : Fin (p + 2) → ℤ) ∘ Fin.succ = e := by
      funext i
      simp
    have init : (Fin.cons n e : Fin (p + 2) → ℤ) ∘ Fin.castSucc =
        Fin.cons n (e ∘ Fin.castSucc) := by
      funext i
      cases i using Fin.cases <;> simp [Fin.castSucc_succ]
    unfold barDiff
    rw [Fin.sum_univ_succ]
    simp only [drop, tail, init, Fin.castSucc_zero, Fin.castSucc_succ, Fin.cons_zero,
      Fin.cons_succ, Fin.succAbove_zero, ← Fin.succ_last, Fin.val_zero, Fin.val_succ,
      if_true, show n = e 0 ↔ e 0 = n from eq_comm]
    simp only [pow_succ, pow_zero, mul_neg_one, neg_mul, Finset.sum_neg_distrib]
    ring
  refine ⟨?_, fun p f => funext (contract p f), ?_⟩
  · intro f hf
    funext x
    have h := congrFun hf (fun _ => n)
    simpa [barDiff, hn, Subsingleton.elim (fun _ : Fin 0 => n) x, Function.comp_def] using h
  · intro p f hf
    refine ⟨fun x => f (Fin.cons n x), ?_⟩
    funext e
    simpa [hf] using contract p f e
