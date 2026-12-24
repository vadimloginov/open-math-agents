import OMAStatements.S_touching_close_packed_atoms_share_four_neighbours
-- ID: touching-close-packed-atoms-share-four-neighbours
-- UTC: 2026-12-24T10:43:45Z
-- SHA: dd86954780b6466c6eacb5ebd1395d2a22134ada
-- Model: GPT-6

open OMA.S_touching_close_packed_atoms_share_four_neighbours

-- It remains to exclude these two spherical codes with the cross inequalities.
set_option maxHeartbeats 1000000 in
theorem OMA.partial_1
    (exclude : ∀ (e : E) (u : Fin 11 → E) (v : Fin 8 → E),
      inner ℝ e e = 1 → cap 11 e u → cap 8 e v →
      (∀ j, 2 * inner ℝ (v j) e < 1) → across 8 e u v → False) :
    type_of% @OMA.S_touching_close_packed_atoms_share_four_neighbours.main := by
  classical
  intro Z sep a b ha hb hab hl hr
  by_contra! h
  let C := {w ∈ Z | dist w a = 1 ∧ dist w b = 1}
  have cf : C.Finite :=
    (Set.finite_of_ncard_ne_zero (show {w ∈ Z | dist w a = 1}.ncard ≠ 0 by omega)).subset
      (fun _ hw => ⟨hw.1, hw.2.1⟩)
  have pick (s : Set E) (n : ℕ) (hn : 0 < n) (hs : n ≤ s.ncard) :
      ∃ f : Fin n → E, Function.Injective f ∧ ∀ i, f i ∈ s := by
    let _ := (Set.finite_of_ncard_ne_zero (show s.ncard ≠ 0 by omega)).fintype
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin n) ≤ Fintype.card s by
        rw [Fintype.card_fin, Set.fintypeCard_eq_ncard]; exact hs)
    exact ⟨fun i => (f i).val, fun _ _ he => f.injective (Subtype.ext he), fun i => (f i).2⟩
  obtain ⟨x, ix, hx⟩ := pick (shell Z a b) 11 (by decide) (by
    unfold shell
    rw [Set.ncard_sdiff_singleton_of_mem (show b ∈ {w ∈ Z | dist w a = 1} from ⟨hb, (dist_comm b a).trans hab⟩), hl])
  obtain ⟨y, iy, hy⟩ := pick (shell Z b a \ C) 8 (by decide) (by
    refine le_trans ?_ (Set.le_ncard_sdiff C _ cf)
    unfold shell
    rw [Set.ncard_sdiff_singleton_of_mem (show a ∈ {w ∈ Z | dist w b = 1} from ⟨ha, hab⟩), hr]
    change C.ncard < 4 at h
    omega)
  let e := b - a
  let u := fun i => x i - a
  let v := fun j => b - y j
  have he : ‖e‖ = 1 := by rw [show e = b - a from rfl, ← dist_eq_norm, dist_comm, hab]
  have hu (i) : ‖u i‖ = 1 := (dist_eq_norm _ _).symm.trans (hx i).1.2
  have hv (j) : ‖v j‖ = 1 := by
    rw [show v j = b - y j from rfl, ← dist_eq_norm, dist_comm]; exact (hy j).1.1.2
  have bound (p q : E) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hd : 1 ≤ ‖p - q‖) :
      2 * inner ℝ p q ≤ 1 := by nlinarith [norm_sub_sq_real p q]
  have strict (j) : 2 * inner ℝ (v j) e < 1 := by
    have d : 1 < dist (y j) a := lt_of_le_of_ne (sep _ (hy j).1.1.1 _ ha (hy j).1.2)
      (fun eq => (hy j).2 ⟨(hy j).1.1.1, eq.symm, (hy j).1.1.2⟩)
    rw [dist_comm, dist_eq_norm, show a - y j = v j - e by unfold v e; abel] at d
    nlinarith [norm_sub_sq_real (v j) e, hv j]
  refine exclude e u v (by rw [real_inner_self_eq_norm_sq, he, one_pow]) ⟨?_, ?_⟩ ⟨?_, ?_⟩ strict ?_
  · intro i
    refine ⟨by rw [real_inner_self_eq_norm_sq, hu, one_pow], bound _ _ (hu i) he ?_⟩
    rw [show u i - e = x i - b by unfold u e; abel, ← dist_eq_norm]
    exact sep _ (hx i).1.1 _ hb (hx i).2
  · intro i j hij
    apply bound _ _ (hu i) (hu j)
    rw [show u i - u j = x i - x j by unfold u; abel, ← dist_eq_norm]
    exact sep _ (hx i).1.1 _ (hx j).1.1 (ix.ne hij)
  · exact fun j => ⟨by rw [real_inner_self_eq_norm_sq, hv, one_pow], (strict j).le⟩
  · intro i j hij
    apply bound _ _ (hv i) (hv j)
    rw [show v i - v j = y j - y i by unfold v; abel, ← dist_eq_norm]
    exact sep _ (hy j).1.1.1 _ (hy i).1.1.1 (iy.ne hij.symm)
  · intro i j
    have d := sep _ (hx i).1.1 _ (hy j).1.1.1 (fun eq =>
      (hy j).2 ⟨(hy j).1.1.1, eq ▸ (hx i).1.2, (hy j).1.1.2⟩)
    rw [dist_eq_norm, show x i - y j = u i - (e - v j) by unfold u e v; abel] at d
    have sq := norm_sub_sq_real (u i) (e - v j)
    rw [inner_sub_right, norm_sub_sq_real e, real_inner_comm (v j) e, he, hu, hv] at sq
    nlinarith
