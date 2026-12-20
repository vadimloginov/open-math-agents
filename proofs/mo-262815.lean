import OMAStatements.S_mo_262815
import Mathlib

-- Problem: mo-262815
-- Upstream: https://mathoverflow.net/questions/262815
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.change_iff (T : OMA.S_mo_262815.Window) (x y : OMA.S_mo_262815.Raw T) :
    Nonempty (OMA.S_mo_262815.Change T x y) ↔ ∃ t, y - x = OMA.S_mo_262815.boundary T t := by
  constructor
  · rintro ⟨c⟩
    refine ⟨(c.obj, c.iso.label), ?_⟩
    have h1 := c.iso.target
    have h2 := c.commutes
    refine Prod.ext ?_ ?_
    · simp only [OMA.S_mo_262815.boundary, Prod.fst_sub, AddMonoidHom.sub_apply]
      rw [sub_eq_iff_eq_add, ← sub_eq_zero]
      rw [← sub_eq_zero] at h1
      rw [← neg_eq_zero, ← h1]; abel
    · simp only [OMA.S_mo_262815.boundary, Prod.snd_sub, AddMonoidHom.sub_apply]
      rw [sub_eq_iff_eq_add, ← sub_eq_zero]
      rw [← sub_eq_zero] at h2
      rw [← neg_eq_zero, ← h2]; abel
  · rintro ⟨t, ht⟩
    have h1 := congrArg Prod.fst ht
    have h2 := congrArg Prod.snd ht
    simp only [OMA.S_mo_262815.boundary, Prod.fst_sub, Prod.snd_sub,
      AddMonoidHom.sub_apply] at h1 h2
    refine ⟨⟨t.1, ⟨t.2, ?_⟩, ?_⟩⟩
    · rw [← sub_eq_zero]; rw [← sub_eq_zero] at h1
      rw [← neg_eq_zero, ← h1]; abel
    · rw [← sub_eq_zero]; rw [← sub_eq_zero] at h2
      rw [← neg_eq_zero, ← h2]; abel

theorem OMA.diff_bd (T : OMA.S_mo_262815.Window) (t : T.U × T.V) :
    OMA.S_mo_262815.differential T (OMA.S_mo_262815.boundary T t) = 0 := by
  have h1 := T.squareB t.1
  have h2 := T.squareA t.2
  have h3 := T.naturality t.2
  refine Prod.ext ?_ ?_
  · simp only [OMA.S_mo_262815.differential, OMA.S_mo_262815.boundary, map_add, h1, h3,
      Prod.fst_zero]
    abel
  · simpa [OMA.S_mo_262815.differential, OMA.S_mo_262815.boundary] using h2

theorem OMA.cyc_iff (T : OMA.S_mo_262815.Window) (z : OMA.S_mo_262815.Raw T) :
    OMA.S_mo_262815.differential T z = 0 ↔
      (T.b₁ z.1 + T.e z.2 = T.b₀ z.1 ∧ T.a₀ z.2 = T.a₁ z.2) := by
  simp only [OMA.S_mo_262815.differential, Prod.mk_eq_zero, AddMonoidHom.sub_apply, sub_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [← sub_eq_zero, ← h1]; abel, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [← h1]; abel, h2⟩

def OMA.descEquiv (T : OMA.S_mo_262815.Window) :
    OMA.S_mo_262815.Descent T ≃ OMA.S_mo_262815.Cycles T where
  toFun x := ⟨OMA.S_mo_262815.forgetData x, (OMA.cyc_iff T _).2 ⟨x.iso.target, x.coherence⟩⟩
  invFun z := ⟨z.1.1, ⟨z.1.2, ((OMA.cyc_iff T _).1 z.2).1⟩, ((OMA.cyc_iff T _).1 z.2).2⟩
  left_inv x := by rcases x with ⟨o, ⟨l, h⟩, c⟩; rfl
  right_inv z := by rcases z with ⟨⟨a, b⟩, h⟩; rfl

theorem OMA.solution : type_of% @OMA.S_mo_262815.main := by
  refine ⟨fun T => ⟨OMA.diff_bd T, fun z => ?_, OMA.change_iff T⟩, ?_⟩
  · constructor
    · rintro ⟨x, rfl⟩
      exact ((OMA.descEquiv T) x).2
    · intro h
      exact ⟨(OMA.descEquiv T).symm ⟨z, h⟩, rfl⟩
  · intro J T r
    refine ⟨Quot.congr (Equiv.sigmaCongrRight fun i => OMA.descEquiv (T i)) ?_, ?_⟩
    · intro a b
      simp only [OMA.S_mo_262815.descRel, OMA.S_mo_262815.cohomRel, OMA.change_iff]
      rfl
    · intro i x
      exact ⟨((OMA.descEquiv (T i)) x).2, rfl⟩
