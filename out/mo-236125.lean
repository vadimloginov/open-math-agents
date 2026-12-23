import OMAStatements.S_mo_236125
import Mathlib
-- ID: mo-236125
-- UTC: 2026-12-23T06:36:20Z
-- SHA: e93a9269e7103b29b15f1c8fcfaf2d031d51ad84
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_mo_236125.main := by
  intro A Q _ _ G D _ _ t u r p j inj ker lift rat
  have proj (g : G) := (lift (fun i => p i g)).mpr ⟨g, fun _ => rfl⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨kill, clear⟩
    refine ⟨?_, ?_, ?_⟩
    · intro d
      obtain ⟨n, hn, e⟩ := kill (j d) (fun i => by
        rw [(ker _).mpr ⟨d, rfl⟩ i, map_zero])
      exact ⟨n, hn, inj (by rw [map_nsmul, e, map_zero])⟩
    · intro a ha h
      obtain ⟨g, hg⟩ := (lift a).mp ha
      obtain ⟨n, hn, e⟩ := kill g (fun i => by rw [hg i]; exact (rat i _).mpr (h i))
      exact ⟨n, hn, fun i => by rw [← hg i, ← map_nsmul, e, map_zero]⟩
    · intro q hq
      obtain ⟨n, g, hn, h⟩ := clear q hq
      exact ⟨n, _, hn, proj g, h⟩
  · rintro ⟨tors, uniform, clear⟩
    constructor
    · intro g h
      obtain ⟨n, hn, e⟩ := uniform _ (proj g) (fun i => (rat i _).mp (h i))
      obtain ⟨d, hd⟩ := (ker (n • g)).mp (fun i => by rw [map_nsmul]; exact e i)
      obtain ⟨m, hm, f⟩ := tors d
      exact ⟨m * n, Nat.mul_pos hm hn, by rw [mul_smul, ← hd, ← map_nsmul, f, map_zero]⟩
    · intro q hq
      obtain ⟨n, a, hn, ha, e⟩ := clear q hq
      obtain ⟨g, hg⟩ := (lift a).mp ha
      exact ⟨n, g, hn, fun i => by rw [hg i, e i]⟩
  · rintro ⟨n, hn, h⟩
    exact Nat.not_succ_le_self n (Nat.le_of_dvd hn (h n))
