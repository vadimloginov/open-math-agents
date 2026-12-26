import OMAStatements.S_mo_496290
import Mathlib
-- ID: mo-496290
-- UTC: 2026-12-26T13:23:21Z
-- Source: 14857f0bfe4d5d7c040603a792dc054519c120e3
-- Model: GPT-6
-- The full collineation group must fix a flag. Existence in the remaining
-- case of a plane with a globally fixed flag is unresolved here.

open OMA.S_mo_496290 Configuration Configuration.Nondegenerate

theorem OMA.partial_1 {P L : Type} [Membership P L] {p : P} {A : L}
    (h : IsTransitivePair p A) {s : P ≃ P} {t : L ≃ L} (e : IsCollineation s t) :
    IsTransitivePair (s p) (t A) := by
  have inv (x : P) (M : L) : s.symm x ∈ t.symm M ↔ x ∈ M := by
    simpa using (e (s.symm x) (t.symm M)).symm
  rintro x y hx ax hy ay ⟨M, hp, xm, ym⟩
  obtain ⟨u, v, huv, fixed, lines, move⟩ := h (s.symm x) (s.symm y)
    (fun a => hx (s.symm_apply_eq.mp a)) (fun a => ax (by simpa using (e _ _).mpr a))
    (fun a => hy (s.symm_apply_eq.mp a)) (fun a => ay (by simpa using (e _ _).mpr a))
    ⟨t.symm M, by simpa using (inv _ _).mpr hp, (inv _ _).mpr xm, (inv _ _).mpr ym⟩
  refine ⟨s.symm.trans (u.trans s), t.symm.trans (v.trans t), ?_, ?_, ?_, ?_⟩
  · intro z N
    exact (e _ _).trans ((huv _ _).trans (inv z N))
  · intro z hz
    have hz' : s.symm z ∈ A := by simpa using (inv _ _).mpr hz
    simp [fixed _ hz']
  · intro N hn
    have hn' : p ∈ t.symm N := by simpa using (inv _ _).mpr hn
    simp [lines _ hn']
  · simp [move]

theorem OMA.partial_2 {P L : Type} [Membership P L] [ProjectivePlane P L]
    (h : IsLenzBarlottiTypeI6 P L) :
    ∃ (c : P) (A : L), c ∈ A ∧ ∀ (s : P ≃ P) (t : L ≃ L),
      IsCollineation s t → s c = c ∧ t A = A := by
  obtain ⟨A, c, F, hc, inj, ran, onto, fig⟩ := h
  obtain ⟨z, hz⟩ := exists_point (P := P) A
  obtain ⟨B, ⟨cb, zb⟩, _⟩ := HasLines.existsUnique_line P L c z
    (fun a => hz (a ▸ hc))
  have ba : B ≠ A := fun a => hz (a ▸ zb)
  obtain ⟨p, pa, pc, fp⟩ := onto B cb ba
  have pb : p ∉ B := fun a => pc ((eq_or_eq a cb pa hc).resolve_right ba)
  have ex : ∃ D : L, c ∈ D ∧ D ≠ A ∧ D ≠ B := by
    by_contra hn
    have allB (x : P) (hx : x ∉ A) : x ∈ B := by
      obtain ⟨D, ⟨cd, xd⟩, _⟩ := HasLines.existsUnique_line P L c x
        (fun a => hx (a ▸ hc))
      have db : D = B := by
        by_contra ne
        exact hn ⟨D, cd, fun a => hx (a ▸ xd), ne⟩
      exact db ▸ xd
    have tr : IsTransitivePair p A := by
      rintro x y _ hx _ hy ⟨M, pm, xm, ym⟩
      have xy := (eq_or_eq xm ym (allB x hx) (allB y hy)).resolve_right
        (fun a => pb (a ▸ pm))
      exact ⟨Equiv.refl _, Equiv.refl _, fun _ _ => Iff.rfl,
        fun _ _ => rfl, fun _ _ => rfl, xy⟩
    exact ba (fp.symm.trans ((fig p A).mp tr).2.2.symm)
  obtain ⟨D, cd, da, db⟩ := ex
  obtain ⟨q, qa, qc, fq⟩ := onto D cd da
  have qp : q ≠ p := fun a => db (fq.symm.trans ((congrArg F a).trans fp))
  refine ⟨c, A, hc, ?_⟩
  intro s t e
  have b := (fig _ _).mp (OMA.partial_1 ((fig p B).mpr ⟨pa, pc, fp.symm⟩) e)
  have d := (fig _ _).mp (OMA.partial_1 ((fig q D).mpr ⟨qa, qc, fq.symm⟩) e)
  have cB : c ∈ t B := b.2.2.symm ▸ (ran _ b.1 b.2.1).1
  have cD : c ∈ t D := d.2.2.symm ▸ (ran _ d.1 d.2.1).1
  exact ⟨(eq_or_eq ((e _ _).mpr cd) cD ((e _ _).mpr cb) cB).resolve_right
    (t.injective.ne db), (eq_or_eq ((e _ _).mpr qa) ((e _ _).mpr pa) d.1 b.1).resolve_left
    (s.injective.ne qp)⟩
