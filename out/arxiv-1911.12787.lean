import OMAStatements.S_arxiv_1911_12787

-- ID: arxiv-1911.12787
-- UTC: 2026-12-22T21:05:13Z
-- SHA: 14456ad7bf66bccfcdcbffefc485e457f2746a98
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12787.main := by
  intro N r n _ _ X h i
  apply LinearMap.ext
  intro v
  apply h.1 i
  rw [LinearMap.zero_apply, map_zero]
  exact DFunLike.congr_fun (X.zeroComposition i) v
