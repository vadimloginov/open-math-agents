import OMAStatements.S_mo_126195
import Mathlib

-- Problem: mo-126195
-- Upstream: https://mathoverflow.net/questions/126195
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_126195

namespace OMA.Aux_mo_126195

variable {G : Type} [Group G] {g h : G} {k j : ℕ}

lemma combine (a : IsProdComm k g) (b : IsProdComm j h) :
    IsProdComm (k + j) (g * h) := by
  obtain ⟨l, rfl, rfl⟩ := a
  obtain ⟨m, rfl, rfl⟩ := b
  exact ⟨l ++ m, List.length_append, by rw [List.map_append, List.prod_append]⟩

lemma single (x y : G) : IsProdComm 1 (x * y * x⁻¹ * y⁻¹) :=
  ⟨[(x,y)], rfl, by simp⟩

lemma unitProd : IsProdComm 0 (1 : G) := ⟨[], rfl, rfl⟩

lemma invert (a : IsProdComm k g) : IsProdComm k g⁻¹ := by
  obtain ⟨l, rfl, rfl⟩ := a
  induction l with
  | nil => simpa using (unitProd (G := G))
  | cons p l ih =>
    rw [List.length_cons, List.map_cons, List.prod_cons, mul_inv_rev]
    apply combine ih
    convert single p.2 p.1 using 1
    group

lemma conjProd (x : G) (a : IsProdComm k g) : IsProdComm k (x * g * x⁻¹) := by
  obtain ⟨l, rfl, rfl⟩ := a
  induction l with
  | nil => simpa using (unitProd (G := G))
  | cons p l ih =>
    rw [List.length_cons, Nat.add_comm, List.map_cons, List.prod_cons]
    convert combine (single (x * p.1 * x⁻¹) (x * p.2 * x⁻¹)) ih using 1
    group

lemma minimal (a : ∃ n, IsProdComm n g) : IsProdComm (commLen g) g :=
  Nat.sInf_mem (s := {n | IsProdComm n g}) a

lemma bound (a : IsProdComm k g) : commLen g ≤ k :=
  Nat.sInf_le (s := {n | IsProdComm n g}) a

lemma subadd (a : ∃ n, IsProdComm n g) (b : ∃ n, IsProdComm n h) :
    commLen (g * h) ≤ commLen g + commLen h :=
  bound (combine (minimal a) (minimal b))

end OMA.Aux_mo_126195

open OMA.Aux_mo_126195

theorem OMA.solution : type_of% @OMA.S_mo_126195.main := by
  intro G inst g h a b
  have ag := minimal a
  refine ⟨subadd a b, le_antisymm (bound (invert ag)) ?_, ?_, ?_⟩
  · simpa using bound (invert (minimal ⟨_, invert ag⟩))
  · intro x
    refine le_antisymm (bound (conjProd x ag)) ?_
    have aux := bound (conjProd x⁻¹ (minimal ⟨_, conjProd x ag⟩))
    simpa [mul_assoc] using aux
  · have powers (n : ℕ) : ∃ k, IsProdComm k (g ^ n) := by
      induction n with
      | zero => rw [pow_zero]; exact ⟨_, unitProd⟩
      | succ n ih => rw [pow_succ]; exact ⟨_, combine (minimal ih) ag⟩
    have hs : Subadditive (fun n : ℕ => (commLen (g ^ n) : ℝ)) := by
      intro m n
      dsimp only
      rw [pow_add]
      exact_mod_cast subadd (powers m) (powers n)
    have hb : BddBelow (Set.range fun n : ℕ => (commLen (g ^ n) : ℝ) / n) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨n, rfl⟩
      positivity
    simpa only [Subadditive.lim] using hs.tendsto_lim hb
