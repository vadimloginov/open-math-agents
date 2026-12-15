import OMAStatements.S_mo_292827
import Mathlib

-- Problem: mo-292827
-- Upstream: https://mathoverflow.net/questions/292827
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_292827
open OMA.S_mo_292827

lemma zeroMap {A B : AbGroup} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have h := f.map_add A.zero A.zero
  rw [A.zero_add] at h
  have e := congrArg (B.add (B.neg (f.toFun A.zero))) h
  rw [← B.add_assoc, B.add_left_neg, B.zero_add] at e
  exact e.symm

lemma negMap {A B : AbGroup} (f : AbHom A B) (x : A.carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have h := f.map_add (A.neg x) x
  rw [A.add_left_neg, zeroMap] at h
  have e := congrArg (fun z => B.add z (B.neg (f.toFun x))) h
  rw [B.zero_add, B.add_assoc, B.add_comm (f.toFun x), B.add_left_neg, B.add_zero] at e
  exact e.symm

lemma transfer {C D : ChainComplex} (f : ChainMap C D) (g : ChainMap D C)
    (H : ChainHomotopy (chainMapComp g f) (chainMapId C)) (q : Int)
    (hd : HomologyZero D q) : HomologyZero C q := by
  obtain ⟨r, rfl⟩ : ∃ r : Int, q = r + 1 := ⟨q - 1, by omega⟩
  intro x hx
  obtain ⟨y, hy⟩ := hd ((f.f (r + 1)).toFun x) (by
    intro s hs
    have : s = r := by omega
    subst s
    change (D.d r).toFun ((f.f (r + 1)).toFun x) = _
    have hc : (C.d r).toFun x = (C.obj r).zero := hx r rfl
    rw [f.comm, hc, zeroMap])
  have e := H.homotopy r x
  dsimp only [chainMapComp, chainMapId] at e
  have h : (C.d r).toFun x = (C.obj r).zero := hx r rfl
  rw [h, zeroMap, (C.obj _).add_zero] at e
  let A := C.obj (r + 1)
  let a := (g.f (r + 1)).toFun ((f.f (r + 1)).toFun x)
  let b := (C.d (r + 1)).toFun ((H.h (r + 1)).toFun x)
  have he : A.add b x = a := by
    rw [← show A.add a (A.neg x) = b from e, A.add_assoc, A.add_left_neg, A.add_zero]
  let B := C.obj (r + 1 + 1)
  refine ⟨B.add (B.neg ((H.h (r + 1)).toFun x)) ((g.f (r + 1 + 1)).toFun y), ?_⟩
  rw [(C.d _).map_add, negMap, g.comm, hy]
  change A.add (A.neg b) a = x
  rw [← he, ← A.add_assoc, A.add_left_neg, A.zero_add]

lemma equiv {C D : ChainComplex} (E : ChainHomotopyEquiv C D) (q : Int) :
    HomologyZero C q ↔ HomologyZero D q :=
  ⟨transfer E.invMap E.toMap E.right_homotopy q,
   transfer E.toMap E.invMap E.left_homotopy q⟩

lemma trivialAt (C : ChainComplex) (q : Int)
    (h : ∀ x : (C.obj q).carrier, x = (C.obj q).zero) : HomologyZero C q := by
  intro x _
  exact ⟨_, (zeroMap (C.d q)).trans (h x).symm⟩

lemma alt (t : Nat) : altSignSum t = if t % 2 = 0 then 1 else 0 := by
  induction t with
  | zero => rfl
  | succ u ih =>
    rw [altSignSum, ih]
    split <;> split <;> omega

lemma weightZero (q : Int) (hq : q ≠ 0) : HomologyZero blochWeight0 q := by
  by_cases hn : q < 0
  · apply trivialAt
    intro x
    exact Subtype.ext (x.property.resolve_left (by omega))
  obtain ⟨r, rfl⟩ : ∃ r : Int, q = r + 1 := ⟨q - 1, by omega⟩
  intro x hx
  by_cases hp : (r + 1).toNat % 2 = 0
  · have hc : blochCoeff r * x.val = 0 :=
      congrArg Subtype.val (hx r rfl)
    rw [blochCoeff, if_pos (by omega), alt, if_pos hp, Int.one_mul] at hc
    exact ⟨_, (zeroMap (blochWeight0.d (r + 1))).trans (Subtype.ext hc.symm)⟩
  · refine ⟨⟨x.val, Or.inl (by omega)⟩, Subtype.ext ?_⟩
    change blochCoeff (r + 1) * x.val = x.val
    rw [blochCoeff, if_pos (by omega), alt, if_pos (by omega), Int.one_mul]

lemma sharpZero : ¬ HomologyZero blochWeight0 0 := by
  intro h
  obtain ⟨y, hy⟩ := h ⟨1, Or.inl (by decide)⟩ (by
    intro r hr
    have : r = -1 := by omega
    subst r
    rfl)
  have he : blochCoeff 0 * y.val = 1 := congrArg Subtype.val hy
  rw [show blochCoeff 0 = 0 from rfl, Int.zero_mul] at he
  contradiction

end OMA.Aux_mo_292827

open OMA.Aux_mo_292827

theorem OMA.solution : type_of% @OMA.S_mo_292827.main := by
  refine ⟨fun _ _ E q => OMA.Aux_mo_292827.equiv E q, ?_, ?_, ?_⟩
  · intro n C D E h i hi
    exact (OMA.Aux_mo_292827.equiv E _).mpr (trivialAt D _ (h _ (by omega)))
  · intro C E
    exact ⟨fun i hi => (OMA.Aux_mo_292827.equiv E _).mpr (weightZero _ (by omega)),
      fun h => sharpZero ((OMA.Aux_mo_292827.equiv E _).mp h)⟩
  · intro G C E
    constructor
    · intro i hi
      apply (OMA.Aux_mo_292827.equiv E _).mpr
      apply trivialAt
      intro x
      exact Subtype.ext (x.property.resolve_left (by omega))
    · rintro ⟨g, hg⟩ h
      obtain ⟨y, hy⟩ := (OMA.Aux_mo_292827.equiv E _).mp h ⟨g, Or.inl rfl⟩ (by
        intro r hr
        rfl)
      exact hg (congrArg Subtype.val hy.symm)
