import OMAStatements.S_mo_376654
import Mathlib

-- Problem: mo-376654
-- Upstream: https://mathoverflow.net/questions/376654
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_376654.main := by
  intro E _ _ k r R t lam T dT lapT Q lapNormSq gradNormSq hn hl ht
  have hi : HasDerivAt (fun s => (lam s)⁻¹) ((R - r) * (lam t)⁻¹) t := by
    convert hl.inv hn using 1 <;> try rfl
    field_simp
    ring
  have hp : HasDerivAt (fun s => (lam s)⁻¹ ^ k)
      ((k : ℝ) * (R - r) * (lam t)⁻¹ ^ k) t := by
    convert hi.fun_pow k using 1 <;> try rfl
    cases k with
    | zero => simp
    | succ n => simp only [Nat.succ_sub_one, pow_succ]; ring
  have h := hp.mul (HasDerivAt.inner ℝ ht ht)
  rw [real_inner_comm dT (T t)] at h
  constructor
  · convert h using 1 <;> try rfl
    ring
  · intro hd hb
    rw [hd, inner_add_left, inner_sub_left, real_inner_smul_left] at h
    rw [hb]
    convert h using 1 <;> try rfl
    ring
