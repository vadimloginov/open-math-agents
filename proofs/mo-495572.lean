import OMAStatements.S_mo_495572
import Mathlib

-- Problem: mo-495572
-- Upstream: https://mathoverflow.net/questions/495572
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux495572
open OMA.S_mo_495572

abbrev S {D V : Type} (head : D → V) (iota : D → D) :
    Setoid {l : List D // IsPrimeCycle head iota l} :=
  ⟨fun a b => List.IsRotated a.1 b.1,
    ⟨fun a => List.IsRotated.refl a.1, fun h => h.symm, fun h h' => h.trans h'⟩⟩

theorem prime_map {D V : Type} {head : D → V} {iota : D → D} (phi : D ≃ D) (psi : V ≃ V)
    (h1 : ∀ d, head (phi d) = psi (head d)) (h2 : ∀ d, phi (iota d) = iota (phi d))
    {l : List D} (hl : IsPrimeCycle head iota l) : IsPrimeCycle head iota (l.map phi) := by
  obtain ⟨⟨hne, hc⟩, hp⟩ := hl
  refine ⟨⟨by simpa using hne, ?_⟩, ?_⟩
  · intro i j hi hj hij
    simp only [List.length_map] at hi hj hij
    obtain ⟨a, b⟩ := hc i j hi hj hij
    simp only [List.getElem_map]
    refine ⟨?_, ?_⟩
    · rw [h1, a, ← h2, h1]
    · rw [← h2]
      exact fun h => b (phi.injective h)
  · intro k hk hkl
    simp only [List.length_map] at hkl
    rw [← List.map_rotate]
    exact fun h => hp k hk hkl (List.map_injective_iff.mpr phi.injective h)

def mapC {D V : Type} {head : D → V} {iota : D → D} (phi : D ≃ D) (psi : V ≃ V)
    (h1 : ∀ d, head (phi d) = psi (head d)) (h2 : ∀ d, phi (iota d) = iota (phi d)) :
    PrimeCycles head iota → PrimeCycles head iota :=
  Quotient.map' (s₁ := S head iota) (s₂ := S head iota)
    (fun a => ⟨a.1.map phi, prime_map phi psi h1 h2 a.2⟩)
    (fun _ _ h => List.IsRotated.map (f := phi) h)

theorem mapC_mapC {D V : Type} {head : D → V} {iota : D → D} (phi phi' : D ≃ D) (psi psi' : V ≃ V)
    (h1 : ∀ d, head (phi d) = psi (head d)) (h2 : ∀ d, phi (iota d) = iota (phi d))
    (h1' : ∀ d, head (phi' d) = psi' (head d)) (h2' : ∀ d, phi' (iota d) = iota (phi' d))
    (hpp : ∀ d, phi' (phi d) = d) (c : PrimeCycles head iota) :
    mapC phi' psi' h1' h2' (mapC phi psi h1 h2 c) = c := by
  induction c using Quotient.inductionOn with
  | _ a =>
    refine Quotient.sound (s := S head iota) ?_
    show List.IsRotated ((a.1.map phi).map phi') a.1
    have : (a.1.map phi).map phi' = a.1 := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id a.1]
      exact List.map_congr_left (fun d _ => hpp d)
    rw [this]

theorem cycLen_mapC {D V : Type} {head : D → V} {iota : D → D} (phi : D ≃ D) (psi : V ≃ V)
    (h1 : ∀ d, head (phi d) = psi (head d)) (h2 : ∀ d, phi (iota d) = iota (phi d))
    (c : PrimeCycles head iota) : cycLen (mapC phi psi h1 h2 c) = cycLen c := by
  induction c using Quotient.inductionOn with
  | _ a =>
    show ((a.1.map phi)).length = a.1.length
    simp

theorem holonomy_mapC {D V : Type} {head : D → V} {iota : D → D} (phi : D ≃ D) (psi : V ≃ V)
    (h1 : ∀ d, head (phi d) = psi (head d)) (h2 : ∀ d, phi (iota d) = iota (phi d))
    (theta : D → Circle)
    (c : PrimeCycles head iota) :
    holonomy theta (mapC phi psi h1 h2 c) = holonomy (theta ∘ phi) c := by
  induction c using Quotient.inductionOn with
  | _ a =>
    show ((((a.1.map phi).map theta).prod : Circle) : ℂ) = (((a.1.map (theta ∘ phi)).prod : Circle) : ℂ)
    rw [List.map_map]

end OMA.Aux495572

theorem OMA.solution : type_of% @OMA.S_mo_495572.main := by
  intro D V _ head iota _ _ phi psi h1 h2 theta _ N
  have h1' : ∀ d, head (phi.symm d) = psi.symm (head d) := by
    intro d
    rw [Equiv.eq_symm_apply, ← h1, Equiv.apply_symm_apply]
  have h2' : ∀ d, phi.symm (iota d) = iota (phi.symm d) := by
    intro d
    rw [Equiv.symm_apply_eq, h2, Equiv.apply_symm_apply]
  let e : OMA.S_mo_495572.PrimeCycles head iota ≃ OMA.S_mo_495572.PrimeCycles head iota :=
    ⟨OMA.Aux495572.mapC phi psi h1 h2, OMA.Aux495572.mapC phi.symm psi.symm h1' h2',
      OMA.Aux495572.mapC_mapC _ _ _ _ h1 h2 h1' h2' (fun d => phi.symm_apply_apply d),
      OMA.Aux495572.mapC_mapC _ _ _ _ h1' h2' h1 h2 (fun d => phi.apply_symm_apply d)⟩
  unfold OMA.S_mo_495572.zetaTrunc
  symm
  rw [← finprod_comp_equiv e]
  refine finprod_congr (fun c => ?_)
  have hc : OMA.S_mo_495572.cycLen (e c) = OMA.S_mo_495572.cycLen c :=
    OMA.Aux495572.cycLen_mapC phi psi h1 h2 c
  have hh : OMA.S_mo_495572.holonomy theta (e c) = OMA.S_mo_495572.holonomy (theta ∘ phi) c :=
    OMA.Aux495572.holonomy_mapC phi psi h1 h2 theta c
  simp only [Set.mem_ofPred_eq, hc, hh]
