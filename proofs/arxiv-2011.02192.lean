import OMAStatements.S_arxiv_2011_02192
import Mathlib
-- ID: arxiv-2011.02192
-- UTC: 2026-12-22T14:30:35Z
-- SHA: 9deb96a7c303f69d4863e60d862f40104e2b9e57
-- Model: unknown

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_02192.main := by
  intro A _ P b h
  have hd := map_dvd (Polynomial.expand A 2) (Polynomial.dvd_iff_isRoot.mpr h)
  simpa only [map_add, map_sub, Polynomial.expand_X, Polynomial.expand_C, map_neg, sub_neg_eq_add] using hd
