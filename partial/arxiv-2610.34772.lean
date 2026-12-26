import OMAStatements.S_arxiv_2610_34772
import Mathlib

-- ID: arxiv-2610.34772
-- UTC: 2026-12-26T17:34:38Z
-- SHA: 52e5fda352201ce7817d3cb79b6256a4e22e0e16
-- Model: GPT-6
-- The descent correction never truncates. The power-sum expansion
-- and elementary positivity after plethystic substitution remain open here.

open scoped Classical
open OMA.S_arxiv_2610_34772

theorem OMA.partial_1 {μ : YoungDiagram} (f : Filling μ) :
    OMA.S_arxiv_2610_34772.inv f +
      (∑ u ∈ descents f, (μ.rowLen u.val.1 - u.val.2 - 1)) =
    ((Finset.univ : Finset (Cell μ × Cell μ)).filter
      (fun p : Cell μ × Cell μ => Attacks p.1 p.2 ∧ f p.2 < f p.1)).card := by
  classical
  unfold OMA.S_arxiv_2610_34772.inv
  apply Nat.sub_add_cancel
  let A := (Finset.univ : Finset (Cell μ × Cell μ)).filter
    (fun p : Cell μ × Cell μ => Attacks p.1 p.2 ∧ f p.2 < f p.1)
  let D := (descents f).sigma fun u => Finset.Ico (u.val.2 + 1) (μ.rowLen u.val.1)
  have size : D.card = ∑ u ∈ descents f, (μ.rowLen u.val.1 - u.val.2 - 1) := by
    simp [D, Finset.card_sigma, Nat.card_Ico, Nat.sub_sub]
  rw [← size]
  have step (d : ↥D) : ∃ p : ↥A,
      p.val.1.val.1 = d.val.1.val.1 ∧
      min p.val.1.val.2 p.val.2.val.2 = d.val.1.val.2 ∧
      max p.val.1.val.2 p.val.2.val.2 = d.val.2 := by
    obtain ⟨⟨u,j⟩,hd⟩ := d
    obtain ⟨hu,hj⟩ := Finset.mem_sigma.mp hd
    obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hj
    obtain ⟨v,hv,he,hf⟩ := (Finset.mem_filter.mp hu).2
    let w : Cell μ := ⟨(u.val.1,j), YoungDiagram.mem_iff_lt_rowLen.mpr hr⟩
    have lt : u.val.2 < j := hl
    by_cases h : f w < f u
    · exact ⟨⟨(u,w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨rfl,lt⟩,h⟩⟩,
        rfl, min_eq_left lt.le, max_eq_right lt.le⟩
    · have l : v.val.2 < j := he.trans_lt lt
      refine ⟨⟨(w,v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hv,l⟩,
        lt_of_lt_of_le hf (le_of_not_gt h)⟩⟩, rfl, ?_, max_eq_left l.le⟩
      exact (min_eq_right l.le).trans he
  choose g hg using step
  have inj : Function.Injective g := by
    intro x y h
    obtain ⟨a,b,c⟩ := hg x
    rw [h] at a b c
    exact Subtype.ext (Sigma.ext (Subtype.ext (Prod.ext (a.symm.trans (hg y).1)
      (b.symm.trans (hg y).2.1))) (heq_of_eq (c.symm.trans (hg y).2.2)))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g inj

