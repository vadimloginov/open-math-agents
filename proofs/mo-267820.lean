import OMAStatements.S_mo_267820
import Mathlib
-- ID: mo-267820
-- UTC: 2026-12-22T20:10:04Z
-- Source: 581e40e2b250f3119f1892c2a87a09bd6618e718
-- Model: GPT-6

open Topology Set OMA.S_mo_267820

theorem OMA.solution : type_of% @OMA.S_mo_267820.main := by
  let r : Setoid (Bool × ℝ) :=
    { r := GlueRel
      iseqv := by
        refine ⟨fun a => Or.inl rfl, ?_, ?_⟩
        · rintro a b (e | ⟨ha,hb,h⟩)
          · exact Or.inl e.symm
          · exact Or.inr ⟨hb,ha,h.symm⟩
        · rintro a b c (rfl | ⟨ha,hb,h⟩) h'
          · exact h'
          rcases h' with rfl | ⟨_,hc,k⟩
          · exact Or.inr ⟨ha,hb,h⟩
          · exact Or.inr ⟨ha,hc,h.trans k⟩ }
  have rel {a b : Bool} {x y : ℝ} (h : chartInv a x = chartInv b y) :
      GlueRel (a,x) (b,y) :=
    Quotient.exact (s := r) (a := (a,x)) (b := (b,y)) h
  have inj (a : Bool) : Function.Injective (chartInv a) := by
    intro x y h
    rcases rel h with e | ⟨hx,hy,e⟩
    · exact congrArg Prod.snd e
    · cases a <;> simp at hx hy e
      · nlinarith
      · exact e
  have cross (x y : ℝ) : chartInv false x = chartInv true y ↔ 0 < x ∧ y = x ^ 2 := by
    constructor
    · intro h
      rcases rel h with e | ⟨hx,_,he⟩
      · cases e
      · exact ⟨hx,by simpa using he.symm⟩
    · rintro ⟨hx,rfl⟩
      apply Quot.sound
      exact Or.inr ⟨hx, pow_pos hx 2, by simp⟩
  let topology : TopologicalSpace M :=
    TopologicalSpace.coinduced (chartInv false) inferInstance ⊔
    TopologicalSpace.coinduced (chartInv true) inferInstance
  refine ⟨topology, ?_⟩
  have op (U : Set M) : IsOpen U ↔
      IsOpen (chartInv false ⁻¹' U) ∧ IsOpen (chartInv true ⁻¹' U) := Iff.rfl
  have cf : Continuous (chartInv false) := continuous_def.mpr fun U h => ((op U).mp h).1
  have ct : Continuous (chartInv true) := continuous_def.mpr fun U h => ((op U).mp h).2
  have metric (s : ℝ) : ¬ HasMetric s := by
    rintro ⟨g,k,hg,hk,hp,_,h⟩
    have e : EqOn g (fun x => (2 * x) ^ 2 * k (x ^ 2)) (Ioi 0) := by
      intro x hx
      simpa [deriv_pow_field] using h x hx
    have hz := e.closure hg (by fun_prop) (show (0 : ℝ) ∈ closure (Ioi 0) by simp [closure_Ioi])
    simp at hz
    simpa [hz] using hp 0
  refine ⟨.of_continuous_injective_isOpenMap cf (inj false) ?_,
    .of_continuous_injective_isOpenMap ct (inj true) ?_, ?_, cross,
    (contDiff_id.pow 2).contDiffOn, ?_, ?_, metric 1, metric (-1)⟩
  · intro U hU
    rw [op, preimage_image_eq _ (inj false)]
    refine ⟨hU, ?_⟩
    have e : chartInv true ⁻¹' (chartInv false '' U) = Ioi 0 ∩ Real.sqrt ⁻¹' U := by
      ext y
      constructor
      · rintro ⟨x,hx,he⟩
        obtain ⟨hp,rfl⟩ := (cross x y).mp he
        exact ⟨pow_pos hp 2, by simpa [Real.sqrt_sq hp.le] using hx⟩
      · rintro ⟨hy,hU'⟩
        exact ⟨_,hU',(cross _ _).mpr ⟨Real.sqrt_pos_of_pos hy,(Real.sq_sqrt (le_of_lt hy)).symm⟩⟩
    rw [e]
    exact isOpen_Ioi.inter (hU.preimage Real.continuous_sqrt)
  · intro U hU
    rw [op, preimage_image_eq _ (inj true)]
    refine ⟨?_,hU⟩
    have e : chartInv false ⁻¹' (chartInv true '' U) = Ioi 0 ∩ (fun x : ℝ => x ^ 2) ⁻¹' U := by
      ext x
      constructor
      · rintro ⟨y,hy,he⟩
        obtain ⟨hp,rfl⟩ := (cross x y).mp he.symm
        exact ⟨hp,hy⟩
      · rintro ⟨hx,hy⟩
        exact ⟨_,hy,((cross _ _).mpr ⟨hx,rfl⟩).symm⟩
    rw [e]
    exact isOpen_Ioi.inter (hU.preimage (continuous_id.pow 2))
  · apply eq_univ_of_forall
    intro z
    induction z using Quot.inductionOn with
    | _ p =>
      rcases p with ⟨(_|_),x⟩
      · exact Or.inl ⟨x,rfl⟩
      · exact Or.inr ⟨x,rfl⟩
  · intro x hx
    exact (Real.contDiffAt_sqrt (ne_of_gt hx)).contDiffWithinAt
  · intro hT
    have e : EqOn (chartInv false) (fun x => chartInv true (x ^ 2)) (Ioi 0) :=
      fun x hx => (cross _ _).mpr ⟨hx,rfl⟩
    have hz := e.closure cf (ct.comp (continuous_id.pow 2))
      (show (0 : ℝ) ∈ closure (Ioi 0) by simp [closure_Ioi])
    exact (lt_irrefl (0 : ℝ)) ((cross _ _).mp hz).1
