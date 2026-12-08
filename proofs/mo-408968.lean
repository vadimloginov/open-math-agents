import OMAStatements.S_mo_408968
import Mathlib

-- Problem: mo-408968
-- Upstream: https://mathoverflow.net/questions/408968
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux408968

open MeasureTheory Set Filter Topology OMA.S_mo_408968

local notation "E" => EuclideanSpace ℝ (Fin 2)

lemma cut_real (ν : Measure ℝ) [IsFiniteMeasure ν] (h0 : ∀ t, ν {t} = 0) (c : ENNReal)
    (hc0 : 0 < c) (hc : c < ν univ) : ∃ t, ν (Iic t) = c := by
  have hmono : ∀ a b : ℝ, a ≤ b → ν (Iic a) ≤ ν (Iic b) :=
    fun a b h => measure_mono (Iic_subset_Iic.2 h)
  obtain ⟨T1, hT1⟩ : ∃ T, c < ν (Iic T) :=
    ((tendsto_measure_Iic_atTop ν).eventually (lt_mem_nhds hc)).exists
  obtain ⟨T2, hT2⟩ : ∃ T, ν (Iic T) < c := by
    have h : Tendsto (ν ∘ fun n : ℕ => Iic (-(n:ℝ))) atTop (𝓝 (ν (⋂ n : ℕ, Iic (-(n:ℝ))))) :=
      tendsto_measure_iInter_atTop (fun _ => measurableSet_Iic.nullMeasurableSet)
        (fun a b hab => Iic_subset_Iic.2 (by simpa using hab)) ⟨0, measure_ne_top _ _⟩
    have he : (⋂ n : ℕ, Iic (-(n:ℝ))) = ∅ := by
      ext x
      simp only [mem_iInter, mem_Iic, mem_empty_iff_false, iff_false, not_forall, not_le]
      obtain ⟨n, hn⟩ := exists_nat_gt (-x)
      exact ⟨n, by linarith⟩
    rw [he, measure_empty] at h
    obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds hc0)).exists
    exact ⟨_, hn⟩
  set S : Set ℝ := {t | ν (Iic t) ≤ c} with hS
  have hSne : S.Nonempty := ⟨T2, hT2.le⟩
  have hSbdd : BddAbove S := by
    refine ⟨T1, fun s hs => ?_⟩
    by_contra hlt
    push Not at hlt
    exact absurd (lt_of_lt_of_le hT1 ((hmono _ _ hlt.le).trans hs)) (lt_irrefl _)
  refine ⟨sSup S, le_antisymm ?_ ?_⟩
  · -- from the left
    have h : Tendsto (ν ∘ fun n : ℕ => Iic (sSup S - 1 / ((n:ℝ) + 1))) atTop
        (𝓝 (ν (⋃ n : ℕ, Iic (sSup S - 1 / ((n:ℝ) + 1))))) :=
      tendsto_measure_iUnion_atTop (fun a b hab => Iic_subset_Iic.2 (by
        have : (a:ℝ) ≤ b := by exact_mod_cast hab
        have h1 : 1 / ((b:ℝ) + 1) ≤ 1 / ((a:ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith))
    have he : (⋃ n : ℕ, Iic (sSup S - 1 / ((n:ℝ) + 1))) = Iio (sSup S) := by
      ext x
      simp only [mem_iUnion, mem_Iic, mem_Iio]
      constructor
      · rintro ⟨n, hn⟩
        have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
        linarith
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
        exact ⟨n, by linarith⟩
    rw [he] at h
    have hle : ν (Iio (sSup S)) ≤ c := by
      refine le_of_tendsto' h fun n => ?_
      have hpos : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
      obtain ⟨s, hs, hs'⟩ := exists_lt_of_lt_csSup hSne (sub_lt_self (sSup S) hpos)
      exact (hmono _ _ hs'.le).trans hs
    have : Iic (sSup S) = Iio (sSup S) ∪ {sSup S} := by
      ext x; simp [le_iff_lt_or_eq]
    calc ν (Iic (sSup S)) ≤ ν (Iio (sSup S)) + ν {sSup S} := by
          rw [this]; exact measure_union_le _ _
      _ ≤ c := by rw [h0, add_zero]; exact hle
  · have h : Tendsto (ν ∘ fun n : ℕ => Iic (sSup S + 1 / ((n:ℝ) + 1))) atTop
        (𝓝 (ν (⋂ n : ℕ, Iic (sSup S + 1 / ((n:ℝ) + 1))))) :=
      tendsto_measure_iInter_atTop (fun _ => measurableSet_Iic.nullMeasurableSet)
        (fun a b hab => Iic_subset_Iic.2 (by
          have : (a:ℝ) ≤ b := by exact_mod_cast hab
          have h1 : 1 / ((b:ℝ) + 1) ≤ 1 / ((a:ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          linarith)) ⟨0, measure_ne_top _ _⟩
    have he : (⋂ n : ℕ, Iic (sSup S + 1 / ((n:ℝ) + 1))) = Iic (sSup S) := by
      ext x
      simp only [mem_iInter, mem_Iic]
      constructor
      · intro hx
        by_contra hlt
        push Not at hlt
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
        have := hx n
        linarith
      · intro hx n
        have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
        linarith
    rw [he] at h
    refine ge_of_tendsto' h fun n => ?_
    have hpos : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
    have hnot : sSup S + 1 / ((n:ℝ) + 1) ∉ S := fun hmem => by
      have := le_csSup hSbdd hmem
      linarith
    have : c < ν (Iic (sSup S + 1 / ((n:ℝ) + 1))) := by
      simpa [hS] using hnot
    exact this.le

lemma vol_line (t : ℝ) : volume {x : E | x 0 = t} = 0 := by
  let L : E →ₗ[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ).toLinearMap
  have hne : LinearMap.ker L ≠ ⊤ := by
    intro h
    have : EuclideanSpace.single (0 : Fin 2) (1:ℝ) ∈ LinearMap.ker L := h ▸ Submodule.mem_top
    simp [L] at this
  have h := Measure.addHaar_submodule volume (LinearMap.ker L) hne
  have he : {x : E | x 0 = t} =
      (fun x => x + (-(EuclideanSpace.single (0 : Fin 2) t))) ⁻¹' (LinearMap.ker L : Set E) := by
    ext x; simp [L, add_neg_eq_zero]
  rw [he, measure_preimage_add_right]
  exact h

lemma meas_coord : Measurable (fun x : E => x 0) :=
  (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ).continuous.measurable

lemma cut (D : Set E) (hfin : volume D ≠ ⊤) (c : ℝ) (hc0 : 0 < c)
    (hc : c < (volume D).toReal) : ∃ t, (volume (D ∩ {x : E | x 0 ≤ t})).toReal = c := by
  have : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hfin.lt_top⟩
  have key : ∀ s : Set ℝ, MeasurableSet s →
      ((volume.restrict D).map (fun x : E => x 0)) s = volume ((fun x : E => x 0) ⁻¹' s ∩ D) := by
    intro s hs
    rw [Measure.map_apply meas_coord hs, Measure.restrict_apply (meas_coord hs)]
  obtain ⟨t, ht⟩ := cut_real ((volume.restrict D).map (fun x : E => x 0))
    (fun t => by
      rw [key _ (measurableSet_singleton t)]
      exact measure_mono_null inter_subset_left (vol_line t))
    (ENNReal.ofReal c) (by simpa using hc0)
    (by
      rw [key _ MeasurableSet.univ]
      simpa using (ENNReal.ofReal_lt_iff_lt_toReal hc0.le hfin).2 hc)
  refine ⟨t, ?_⟩
  rw [key _ measurableSet_Iic] at ht
  rw [inter_comm]
  have : (fun x : E => x 0) ⁻¹' Iic t = {x : E | x 0 ≤ t} := rfl
  rw [← this, ht, ENNReal.toReal_ofReal hc0.le]

lemma convex_half (t : ℝ) : Convex ℝ {x : E | x 0 ≤ t} :=
  convex_halfSpace_le (f := fun x : E => x 0)
    (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ).toLinearMap.isLinear t

lemma convex_half' (t : ℝ) : Convex ℝ {x : E | t ≤ x 0} :=
  convex_halfSpace_ge (f := fun x : E => x 0)
    (EuclideanSpace.proj (0 : Fin 2) : E →L[ℝ] ℝ).toLinearMap.isLinear t

lemma equi : ∀ k : ℕ, ∀ D : Set E, Convex ℝ D → volume D ≠ ⊤ →
    ∃ P : Fin (k + 1) → Set E, IsDivision D (k + 1) P ∧
      ∀ i, (volume (P i)).toReal = (volume D).toReal / ((k:ℝ) + 1) := by
  intro k
  induction k with
  | zero =>
    intro D hD hfin
    refine ⟨fun _ => D, ⟨fun _ => hD, ?_, ?_⟩, fun _ => by simp⟩
    · exact iUnion_const D
    · intro i j hij; exact absurd (Fin.ext (by omega)) hij
  | succ k ih =>
    intro D hD hfin
    by_cases hz : (volume D).toReal = 0
    · have hz' : volume D = 0 := by
        rcases (ENNReal.toReal_eq_zero_iff _).1 hz with h | h
        · exact h
        · exact absurd h hfin
      refine ⟨fun _ => D, ⟨fun _ => hD, ?_, ?_⟩, fun _ => by simp [hz]⟩
      · exact iUnion_const D
      · intro i j _; exact measure_mono_null inter_subset_left hz'
    · have hpos : 0 < (volume D).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz)
      have hk : (0:ℝ) < (k:ℝ) + 1 := by positivity
      obtain ⟨t, ht⟩ := cut D hfin ((volume D).toReal / (((k + 1 : ℕ) : ℝ) + 1))
        (by positivity) (by
          rw [div_lt_iff₀ (by positivity)]
          push_cast
          nlinarith)
      set D' : Set E := D ∩ {x : E | t ≤ x 0} with hD'
      have hfin' : volume D' ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)
      have hmeas : MeasurableSet {x : E | x 0 ≤ t} := meas_coord measurableSet_Iic
      have hsplit := measure_inter_add_sdiff (μ := volume) D hmeas
      have hdiff : volume (D \ {x : E | x 0 ≤ t}) = volume D' := by
        apply le_antisymm
        · apply measure_mono
          rintro x ⟨hx, hx'⟩
          simp only [mem_ofPred_eq, not_le] at hx'
          exact ⟨hx, hx'.le⟩
        · calc volume D' ≤ volume ((D \ {x : E | x 0 ≤ t}) ∪ {x : E | x 0 = t}) := by
                apply measure_mono
                rintro x ⟨hx, hx'⟩
                simp only [mem_ofPred_eq] at hx'
                rcases hx'.lt_or_eq with h | h
                · left; exact ⟨hx, by simpa using h⟩
                · right; exact h.symm
            _ ≤ volume (D \ {x : E | x 0 ≤ t}) + volume {x : E | x 0 = t} := measure_union_le _ _
            _ = volume (D \ {x : E | x 0 ≤ t}) := by rw [vol_line, add_zero]
      rw [hdiff] at hsplit
      have hreal : (volume (D ∩ {x : E | x 0 ≤ t})).toReal + (volume D').toReal
          = (volume D).toReal := by
        rw [← ENNReal.toReal_add (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)) hfin',
          hsplit]
      obtain ⟨P', hP', hvol'⟩ := ih D' (hD.inter (convex_half' t)) hfin'
      refine ⟨Fin.cons (D ∩ {x : E | x 0 ≤ t}) P', ⟨?_, ?_, ?_⟩, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using hD.inter (convex_half t)
        · simpa using hP'.1 j
      · ext x
        have hu : (∃ i, x ∈ (Fin.cons (D ∩ {x : E | x 0 ≤ t}) P' : Fin (k + 2) → Set E) i) ↔
            x ∈ D ∩ {x : E | x 0 ≤ t} ∨ ∃ j, x ∈ P' j := by
          rw [Fin.exists_fin_succ]; simp
        have hx' : (∃ j, x ∈ P' j) ↔ x ∈ D' := by rw [← hP'.2.1]; simp
        rw [mem_iUnion, hu, hx', hD']
        simp only [mem_inter_iff, mem_ofPred_eq]
        constructor
        · rintro (h | h) <;> exact h.1
        · intro h
          rcases le_total (x 0) t with h' | h'
          · exact Or.inl ⟨h, h'⟩
          · exact Or.inr ⟨h, h'⟩
      · have hsub : ∀ j, P' j ⊆ D' := fun j => by
          rw [← hP'.2.1]; exact subset_iUnion P' j
        have hz0 : ∀ j, volume ((D ∩ {x : E | x 0 ≤ t}) ∩ P' j) = 0 := fun j => by
          refine measure_mono_null ?_ (vol_line t)
          rintro x ⟨⟨_, hx1⟩, hx2⟩
          have := (hsub j hx2).2
          simp only [mem_ofPred_eq] at hx1 this ⊢
          exact le_antisymm hx1 this
        intro i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · intro h; exact absurd rfl h
        · intro _; simpa using hz0 j'
        · intro _; simpa [inter_comm] using hz0 i'
        · intro h
          simpa using hP'.2.2 (fun h' => h (by rw [h']))
      · intro i
        have hv' : (volume D').toReal = (volume D).toReal * ((k:ℝ) + 1) / ((k:ℝ) + 2) := by
          rw [ht] at hreal
          push_cast at hreal
          field_simp at hreal ⊢
          linarith
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.cons_zero]; rw [ht]
        · simp only [Fin.cons_succ]
          rw [hvol' j, hv']
          push_cast
          field_simp
          ring

lemma sum_area {n : ℕ} (C : Set E) (hC : volume C ≠ ⊤) (P : Fin n → Set E)
    (hP : IsDivision C n P) : ∑ i, (volume (P i)).toReal = (volume C).toReal := by
  obtain ⟨hc, rfl, hd⟩ := hP
  rw [measure_iUnion₀ (fun i j h => hd h) (fun i => (hc i).nullMeasurableSet volume), tsum_fintype,
    ENNReal.toReal_sum]
  intro i _
  exact ne_top_of_le_ne_top hC (measure_mono (subset_iUnion P i))

lemma sq_id {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (A : ℝ) (h : ∑ i, a i = A) :
    ∑ i, (a i - A / n) ^ 2 = ∑ i, a i ^ 2 - A ^ 2 / n := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

end OMA.Aux408968

open MeasureTheory OMA.S_mo_408968 OMA.Aux408968 in
theorem OMA.solution : type_of% @OMA.S_mo_408968.main := by
  intro C n hn hC hK hpos
  have hfin : volume C ≠ ⊤ := hK.measure_lt_top.ne
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨P0, hP0, hv0⟩ := equi k C hC hfin
  set A := (volume C).toReal with hA
  have hn' : (0:ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hQ0 : ∑ i, Q (P0 i) = A ^ 2 / ((k + 1 : ℕ) : ℝ) := by
    simp only [Q, hv0]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have hlow : ∀ P' : Fin (k + 1) → Set (EuclideanSpace ℝ (Fin 2)), IsDivision C (k + 1) P' →
      ∑ i, ((volume (P' i)).toReal - A / ((k + 1 : ℕ) : ℝ)) ^ 2
        = ∑ i, Q (P' i) - A ^ 2 / ((k + 1 : ℕ) : ℝ) := fun P' hP' =>
    sq_id hn _ A (sum_area C hfin P' hP')
  refine ⟨⟨P0, hP0, fun P' hP' => ?_⟩, fun P hP hmin i j => ?_⟩
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := hlow P' hP'
    have h2 : 0 ≤ ∑ i, ((volume (P' i)).toReal - A / ((k + 1 : ℕ) : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [hQ0]; linarith
  · have h1 := le_of_mul_le_mul_left (hmin P0 hP0) (by positivity)
    have h2 := hlow P hP
    have h3 : ∑ i, ((volume (P i)).toReal - A / ((k + 1 : ℕ) : ℝ)) ^ 2 = 0 := by
      apply le_antisymm
      · rw [h2, ← hQ0]; linarith
      · exact Finset.sum_nonneg fun i _ => sq_nonneg _
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).1 h3
    have h5 : ∀ i, (volume (P i)).toReal = A / ((k + 1 : ℕ) : ℝ) := fun i => by
      have := h4 i (Finset.mem_univ i)
      nlinarith [sq_nonneg ((volume (P i)).toReal - A / ((k + 1 : ℕ) : ℝ))]
    simp only [Q, h5]
