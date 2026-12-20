import OMAStatements.S_mo_423203
import Mathlib

-- Problem: mo-423203
-- Upstream: https://mathoverflow.net/questions/423203
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject


namespace OMA.Aux
open CategoryTheory CategoryTheory.Limits OMA.S_mo_423203

theorem vmono {C : Type 1} [Category.{0} C] [Abelian C] (V W : C → Prop) (h : ∀ Z, V Z → W Z) :
    ∀ {Z : C} (p : Row C Z), valid V p → valid W p
  | _, .nil, _ => trivial
  | _, .snoc p _, hv => by
    obtain ⟨h1, h2, h3⟩ := hv
    exact ⟨vmono V W h p h1, h _ h2, h3⟩

theorem step {C D : Type 1} [Category.{0} C] [Abelian C] [Category.{0} D] (n : ℕ)
    (G : Geometry C D n) : ∀ (m i : ℕ), i + m = n → ∀ (X : C) (p : Row C X),
    length p = m + 1 → valid (G.V i) p →
    ∃ K, G.V n K ∧ Nonempty (G.R p ≅ G.R (single K)) := by
  intro m
  induction m with
  | zero =>
    intro i hi X p hl hv
    match p, hl, hv with
    | .snoc .nil d, _, hv =>
      have hin : i = n := by omega
      subst hin
      refine ⟨X, hv.2.1, ?_⟩
      have : d = 0 := Subsingleton.elim _ _
      subst this
      exact ⟨Iso.refl _⟩
  | succ m ih =>
    intro i hi X p hl hv
    match p, hl, hv with
    | .snoc (.snoc r d) e, hl, hv =>
      obtain ⟨⟨hr, hA, hf⟩, hB, hde⟩ := hv
      have hlen : length r = m := by simp [length] at hl; omega
      obtain ⟨T, hT, hdead, u, hu⟩ := G.coordinates i (by omega) _ hB
      have he' : Epi (biprod.desc e u) := epi_of_epi_fac (biprod.inr_desc e u)
      have hde' : d ≫ e = 0 := hde
      let k := kernel.lift (biprod.desc e u) (d ≫ biprod.inl) (by simp [hde'])
      have hv1 : valid (fun _ => True) ((r.snoc d).snoc e) :=
        vmono _ _ (fun _ _ => trivial) _ ⟨⟨hr, hA, hf⟩, hB, hde⟩
      have hfit : fits r k := by
        cases r with
        | nil => trivial
        | snoc q a =>
          have ha : a ≫ d = 0 := hf
          show a ≫ k = 0
          apply (cancel_mono (kernel.ι (biprod.desc e u))).1
          simp [k, reassoc_of% ha]
      have hfit2 : fits r (d ≫ (biprod.inl : _ ⟶ _ ⊞ T)) := by
        cases r with
        | nil => trivial
        | snoc q a =>
          have ha : a ≫ d = 0 := hf
          show a ≫ d ≫ biprod.inl = 0
          simp [reassoc_of% ha]
      have hv2 : valid (fun _ => True) ((r.snoc (d ≫ biprod.inl)).snoc (biprod.desc e u)) :=
        ⟨⟨vmono _ _ (fun _ _ => trivial) _ hr, trivial, hfit2⟩, trivial, by
          show (d ≫ biprod.inl) ≫ biprod.desc e u = 0
          simp [hde']⟩
      obtain ⟨i1⟩ := G.add r d e u hdead hv1
      obtain ⟨i2⟩ := G.truncate r (d ≫ biprod.inl) (biprod.desc e u) k he' hv2 (by simp [k])
      have hvn : valid (G.V (i+1)) (r.snoc k) :=
        ⟨vmono _ _ (G.next i) _ hr,
          G.ker _ _ _ _ (G.sum _ _ _ (G.next _ _ hA) hT) (G.next _ _ hB) he', hfit⟩
      obtain ⟨K, hK, ⟨i3⟩⟩ := ih (i+1) (by omega) _ (r.snoc k) (by simp [length, hlen]) hvn
      exact ⟨K, hK, ⟨i1 ≪≫ i2 ≪≫ i3⟩⟩

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_423203.main := by
  intro C D _ _ _ n G Lines direct hd X p hl hv
  obtain ⟨K, hK, ⟨i⟩⟩ := OMA.Aux.step n G n 0 (by omega) X p hl hv
  obtain ⟨l, ⟨j⟩⟩ := hd K hK
  exact ⟨K, l, hK, ⟨i⟩, ⟨i ≪≫ j⟩⟩
