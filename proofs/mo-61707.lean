import OMAStatements.S_mo_61707
import Mathlib

-- Problem: mo-61707
-- Upstream: https://mathoverflow.net/questions/61707
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_61707
namespace OMA.Aux_mo_61707

variable {n : ℕ} (F : CompleteToricFan n)

lemma trivialDiv : NumEquivDiv F = ⊥ := by
  apply Submodule.ker_liftQ_eq_bot
  intro m hm
  have edge (t : Fin F.numWalls) : m.val (F.wallLeft t) = m.val (F.wallRight t) := by
    apply sub_eq_zero.mp
    apply F.wall_span t
    · intro r hr
      obtain ⟨hl, hr'⟩ := F.wall_subset t r hr
      have e := m.property _ _ r hl hr'
      simpa [dotQ, sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr e
    · have h := DFunLike.congr_fun (LinearMap.mem_ker.mp hm) (fun i => if i = t then 1 else 0)
      simpa [interPair] using h
  have allEq (a b : Fin F.numMaxCones) (h : WallReach F.wallLeft F.wallRight a b) :
      m.val a = m.val b := by
    induction h with
    | refl => rfl
    | step t h _ ih =>
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (edge t).trans ih
      · exact (edge t).symm.trans ih
  exact ⟨m.val ⟨0,F.maxCones_nonempty⟩, fun a => allEq a _ (F.wall_connected _ _)⟩

lemma upper : Function.Bijective (picToN1Upper F) := by
  exact ⟨LinearMap.ker_eq_bot.mp ((Submodule.ker_mkQ _).trans (trivialDiv F)),
    Submodule.mkQ_surjective _⟩

lemma lower : Function.Bijective (n1LowerToPicDual F) := by
  refine ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl), ?_⟩
  have hs : Function.Surjective (picCurvePair F).flip :=
    LinearMap.flip_injective_iff₁.mp (LinearMap.ker_eq_bot.mp (trivialDiv F))
  intro y
  obtain ⟨x,hx⟩ := hs y
  exact ⟨(NumEquivCurve F).mkQ x,hx⟩

lemma compare (R : Submodule ℚ (CurveSpace F)) (h : R ≤ NumEquivCurve F) :
    Function.Bijective (curveQuotToN1Lower F R h) ↔ R = NumEquivCurve F := by
  constructor
  · intro hb
    refine le_antisymm h fun x hx => Submodule.Quotient.mk_eq_zero _ |>.mp ?_
    apply hb.1
    rw [map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hx
  · rintro rfl
    have e : curveQuotToN1Lower F (NumEquivCurve F) h = LinearMap.id := by
      ext x
      rfl
    rw [e]
    exact Function.bijective_id

abbrev fan : CompleteToricFan 2 where
  numRays := 4
  rayGen := ![![1,0], ![0,1], ![-1,0], ![0,-1]]
  numMaxCones := 4
  maxCones_nonempty := by decide
  coneHasRay i r := decide (r = i ∨ r = i + 1)
  numWalls := 4
  wallLeft i := i
  wallRight i := i + 1
  wallHasRay i r := decide (r = i + 1)
  wallStep := ![![-1,0], ![0,-1], ![1,0], ![0,1]]
  wall_subset := by decide
  wall_span := by
    intro i m h e
    fin_cases i
    · specialize h 1 (by decide); funext j; fin_cases j <;> norm_num [dotQ, Fin.sum_univ_two] at * <;> assumption
    · specialize h 2 (by decide); change dotQ m ![-1,0] = 0 at h; funext j; fin_cases j <;> norm_num [dotQ, Fin.sum_univ_two] at * <;> assumption
    · specialize h 3 (by decide); change dotQ m ![0,-1] = 0 at h; funext j; fin_cases j <;> norm_num [dotQ, Fin.sum_univ_two] at * <;> assumption
    · specialize h 0 (by decide); funext j; fin_cases j <;> norm_num [dotQ, Fin.sum_univ_two] at * <;> assumption
  wall_connected := by
    intro a b
    have path (i : Fin 4) : WallReach (fun j : Fin 4 => j) (fun j => j+1) i (i+1) :=
      .step i (.inl ⟨rfl,rfl⟩) (.refl _)
    have go (i j : Fin 4) (h : WallReach (fun k : Fin 4 => k) (fun k => k+1) (i+1) j) :
        WallReach (fun k : Fin 4 => k) (fun k => k+1) i j :=
      .step i (.inl ⟨rfl,rfl⟩) h
    have h : b = a ∨ b = a+1 ∨ b = a+1+1 ∨ b = a+1+1+1 := by
      revert a b
      decide
    rcases h with rfl | rfl | rfl | rfl
    · exact .refl _
    · exact path _
    · exact go _ _ (path _)
    · exact go _ _ (go _ _ (path _))

def diff : CartierData fan →ₗ[ℚ] (Fin 2 → ℚ) where
  toFun m := m.val (0 : Fin 4) - m.val (2 : Fin 4)
  map_add' _ _ := add_sub_add_comm _ _ _ _
  map_smul' c _ := (smul_sub c _ _).symm

lemma ray0 : fan.rayGen (0 : Fin 4) = ![1,0] := rfl
lemma ray1 : fan.rayGen (1 : Fin 4) = ![0,1] := rfl
lemma ray2 : fan.rayGen (2 : Fin 4) = ![-1,0] := rfl
lemma ray3 : fan.rayGen (3 : Fin 4) = ![0,-1] := rfl

lemma onto : Function.Surjective diff := by
  intro v
  refine ⟨⟨![v, ![0,v 1], 0, ![v 0,0]], ?_⟩, sub_zero v⟩
  intro i j r
  change Fin 4 at i j r
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by revert r; decide
  rcases hr with rfl | rfl | rfl | rfl
  all_goals first | rw [ray0] | rw [ray1] | rw [ray2] | rw [ray3]
  all_goals
    fin_cases i <;> fin_cases j <;> intro hi hj <;>
      first | exact absurd hi (by decide) | exact absurd hj (by decide) |
        norm_num [dotQ, Fin.sum_univ_two]

lemma kernel : LinearMap.ker diff = PrincipalData fan := by
  apply le_antisymm
  · intro m hm
    have e : m.val (0 : Fin 4) = m.val (2 : Fin 4) := sub_eq_zero.mp (LinearMap.mem_ker.mp hm)
    have a := m.property (1 : Fin 4) (0 : Fin 4) (1 : Fin 4) (by decide) (by decide)
    have b := m.property (1 : Fin 4) (2 : Fin 4) (2 : Fin 4) (by decide) (by decide)
    have c := m.property (3 : Fin 4) (2 : Fin 4) (3 : Fin 4) (by decide) (by decide)
    have d := m.property (3 : Fin 4) (0 : Fin 4) (0 : Fin 4) (by decide) (by decide)
    rw [e] at a d
    rw [ray1] at a
    rw [ray2] at b
    rw [ray3] at c
    rw [ray0] at d
    norm_num [dotQ, Fin.sum_univ_two] at a b c d
    refine ⟨m.val (2 : Fin 4), fun i => ?_⟩
    change Fin 4 at i
    fin_cases i
    · exact e
    · funext j; fin_cases j
      · exact b
      · exact a
    · rfl
    · funext j; fin_cases j
      · exact d
      · exact c
  · rintro m ⟨v,hv⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr ((hv _).trans (hv _).symm))

lemma examplePic : Nonempty (PicQ fan ≃ₗ[ℚ] (Fin 2 → ℚ)) := by
  unfold PicQ
  rw [← kernel]
  exact ⟨diff.quotKerEquivOfSurjective onto⟩

end OMA.Aux_mo_61707

open OMA.Aux_mo_61707

theorem OMA.solution : type_of% @OMA.S_mo_61707.main := by
  refine ⟨fun F => ⟨trivialDiv F, upper F⟩, fun F => lower F, fun F => compare F, ?_⟩
  obtain ⟨e⟩ := examplePic
  exact ⟨fan, ⟨e⟩, ⟨(LinearEquiv.ofBijective _ (upper fan)).symm.trans e⟩,
    ⟨((LinearEquiv.ofBijective _ (lower fan)).trans e.symm.dualMap).trans
      (Pi.basisFun ℚ (Fin 2)).toDualEquiv.symm⟩⟩
