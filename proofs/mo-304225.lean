import OMAStatements.S_mo_304225
import Mathlib
-- ID: mo-304225
-- UTC: 2026-12-22T15:08:00Z
-- SHA: b599db6279cc3d269ca80267ed15d0dd83e12396
-- Model: GPT-6

open OMA.S_mo_304225

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304225.main) := by
  intro h
  let A : Fin 3 → Fin 6 → Pt := fun i j =>
    (if i = 1 then (if j = 0 then -2 else if j = 2 then 2 else 0) else 0, 0)
  let C : Fin 3 → Circ := fun k => (if k = 0 then -1 else 1, 0, 1)
  have hc : ∀ i j, On (C ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩) (A i j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [On, C, A, Fin.ext_iff]
  have h0 : ∃ c, ∀ j, On c (A 0 j) := by
    exact ⟨(0,0,0), fun j => by norm_num [On, A]⟩
  have hf : ∀ i j, Face (n := 2) A i j := by
    intro i j
    refine ⟨(if j = 0 then -1 else 1, 0, 1), ?_⟩
    fin_cases i <;> fin_cases j <;> norm_num [On, A, Fin.ext_iff]
  obtain ⟨c, hrow⟩ := (h 2 A C hc h0 hf 1).2
  have ha := hrow 0
  have hb := hrow 1
  have hd := hrow 2
  norm_num [On, A, Fin.ext_iff] at ha hb hd
  linarith
