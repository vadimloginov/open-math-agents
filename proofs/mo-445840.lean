import OMAStatements.S_mo_445840
import Mathlib

-- Problem: mo-445840
-- Upstream: https://mathoverflow.net/questions/445840
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_445840
open OMA.S_mo_445840 Filter Set Topology

theorem approx {X : Type*} [TopologicalSpace X] {A U : Set X} :
    (symmDiff A U)ᶜ ∈ residual X ↔ ∀ᶠ x in residual X, x ∈ A ↔ x ∈ U := by
  change (∀ᶠ x in residual X, x ∉ symmDiff A U) ↔ _
  simp only [mem_symmDiff]
  constructor <;> intro h <;> filter_upwards [h] with x hx <;> tauto

theorem toBaire {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {g : X → Y}
    (h : Measurable g) : S_mo_445840.BaireMeasurable g := by
  intro V hv
  obtain ⟨U, hu, he⟩ := (h hv.measurableSet).residualEq_isOpen
  exact ⟨U, hu, approx.mpr he.mem_iff⟩

theorem inject {X Y : Type*} {E : Setoid X} {F : Setoid Y} {g : X → Y}
    (h : IsReduction E F g) : ∃ φ : Quotient E → Quotient F, Function.Injective φ := by
  refine ⟨fun q => Quotient.mk F (g q.out), fun a b hab => ?_⟩
  have he : Quotient.mk E a.out = Quotient.mk E b.out :=
    Quotient.sound ((h _ _).mpr (Quotient.exact hab))
  simpa only [Quotient.out_eq] using he

abbrev C := ℕ → Bool

def flipBits (m : C) (x : C) : C := fun i => xor (m i) (x i)

theorem invol (m : C) : Function.Involutive (flipBits m) := by
  intro x
  funext i
  simp only [flipBits]
  cases m i <;> cases x i <;> rfl

def flipHome (m : C) : C ≃ₜ C where
  toFun := flipBits m
  invFun := flipBits m
  left_inv := invol m
  right_inv := invol m
  continuous_toFun := continuous_pi fun i =>
    (continuous_of_discreteTopology (f := fun b : Bool => xor (m i) b)).comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i =>
    (continuous_of_discreteTopology (f := fun b : Bool => xor (m i) b)).comp (continuous_apply i)

theorem flipped {P : C → Prop} (h : ∀ᶠ x in residual C, P x) (m : C) :
    ∀ᶠ x in residual C, P (flipHome m x) := by
  rw [← eventually_map, Homeomorph.residual_map_eq]
  exact h

theorem generic (f : C → C) (hf : S_mo_445840.BaireMeasurable f)
    (hi : ∀ x y, E0.r x y → f x = f y) :
    ∃ y : C, {x | f x = y} ∈ residual C := by
  have ha (i : ℕ) (b : Bool) : ∃ U : Set C, IsOpen U ∧
      ∀ᶠ x in residual C, f x i = b ↔ x ∈ U := by
    obtain ⟨U, hu, he⟩ := hf ((fun y : C => y i) ⁻¹' {b})
      ((isOpen_discrete _).preimage (continuous_apply i))
    exact ⟨U, hu, approx.mp he⟩
  choose U hu he using ha
  have hg : ∀ᶠ x in residual C, ∀ i b, f x i = b ↔ x ∈ U i b :=
    eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr (he i)
  obtain ⟨y, hy⟩ := (dense_of_mem_residual hg).nonempty
  refine ⟨f y, ?_⟩
  change ∀ᶠ x in residual C, f x = f y
  filter_upwards [hg] with x hx
  funext i
  let m : ℕ → C := fun n j => if j < n then xor (x j) (y j) else false
  have ht : Tendsto (fun n => flipHome (m n) x) atTop (𝓝 y) := by
    refine tendsto_pi_nhds.mpr fun j => tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_gt_atTop j] with n hn
    change xor (m n j) (x j) = y j
    simp only [m, if_pos hn]
    cases x j <;> cases y j <;> rfl
  obtain ⟨n, hn⟩ := (ht.eventually ((hu i (f y i)).mem_nhds
    ((hy i _).mp rfl))).exists
  obtain ⟨z, ⟨hz, hw⟩, hgz, hgw⟩ :=
    (dense_of_mem_residual (hg.and (flipped hg (m n)))).inter_open_nonempty _
      ((hu i (f x i)).inter ((hu i (f y i)).preimage (flipHome (m n)).continuous))
      ⟨x, (hx i _).mp rfl, hn⟩
  have hr : E0.r z (flipHome (m n) z) := by
    refine ⟨n, fun j hj => ?_⟩
    change z j = xor (m n j) (z j)
    simp [m, Nat.not_lt.mpr hj]
  exact ((hgz i _).mpr hz).symm.trans
    ((congrFun (hi _ _ hr) i).trans ((hgw i _).mpr hw))

theorem noBaire : ¬ BaireReducible E0 (EqSetoid C) := by
  rintro ⟨f, hf, hr⟩
  obtain ⟨y, hy⟩ := generic f hf fun x z => (hr x z).mp
  change ∀ᶠ x in residual C, f x = y at hy
  obtain ⟨x, hx, hz⟩ := (dense_of_mem_residual
    (hy.and (flipped hy (fun _ => true)))).nonempty
  obtain ⟨n, hn⟩ := (hr _ _).mpr (hx.trans hz.symm)
  have he : x n = xor true (x n) := hn n le_rfl
  cases h : x n <;> simp [h] at he

theorem noBorel : ¬ BorelReducible E0 (EqSetoid C) := by
  rintro ⟨f, hf, hr⟩
  exact noBaire ⟨f, toBaire hf, hr⟩

theorem borelZero : BorelEquivRel C E0 := by
  change MeasurableSet {p : C × C | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → p.1 n = p.2 n}
  simp only [Set.ofPred_exists, Set.ofPred_forall]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => measurableSet_eq_fun
      ((measurable_pi_apply n).comp measurable_fst) ((measurable_pi_apply n).comp measurable_snd)

def D : Set C := {x | ∀ n : ℕ, x (2*n) = false}

theorem closedD : IsClosed D := by
  unfold D
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun n => isClosed_eq (continuous_apply (2*n)) continuous_const

theorem smallD : Dᶜ ∈ residual C := by
  refine residual_of_dense_open closedD.isOpen_compl (dense_iff_inter_open.mpr ?_)
  rintro U hu ⟨x, hx⟩
  let z : ℕ → C := fun n i => if i = 2*n then true else x i
  have ht : Tendsto z atTop (𝓝 x) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_gt_atTop i] with n hn
    exact if_neg (by omega)
  obtain ⟨n, hn⟩ := (ht.eventually (hu.mem_nhds hx)).exists
  refine ⟨z n, hn, fun h => ?_⟩
  have he := h n
  simp [z] at he

def oddPart (x : C) : C := fun n => x (2*n+1)

def R : Setoid C where
  r x y := x = y ∨ x ∈ D ∧ y ∈ D ∧ E0.r (oddPart x) (oddPart y)
  iseqv := by
    constructor
    · exact fun _ => Or.inl rfl
    · rintro x y (rfl | ⟨hx, hy, h⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hy, hx, E0.symm h⟩
    · rintro x y z (rfl | ⟨hx, hy, h⟩) h'
      · exact h'
      rcases h' with rfl | ⟨_, hz, h'⟩
      · exact Or.inr ⟨hx, hy, h⟩
      · exact Or.inr ⟨hx, hz, E0.trans h h'⟩

theorem borelR : BorelEquivRel C R := by
  have hm : Measurable oddPart := measurable_pi_lambda _ fun n => measurable_pi_apply (2*n+1)
  have he : MeasurableSet {p : C × C | E0.r p.1 p.2} := borelZero
  exact (measurableSet_eq_fun measurable_fst measurable_snd).union
    ((measurable_fst closedD.measurableSet).inter
      ((measurable_snd closedD.measurableSet).inter
        (he.preimage ((hm.comp measurable_fst).prodMk (hm.comp measurable_snd)))))

theorem reduceR : BaireReducible R (EqSetoid C) := by
  let g : C → C := fun x => (Quotient.mk R x).out
  refine ⟨g, ?_, ?_⟩
  · intro V hv
    refine ⟨V, hv, approx.mpr ?_⟩
    filter_upwards [smallD] with x hx
    have hr : R.r (g x) x := Quotient.exact (Quotient.out_eq (Quotient.mk R x))
    have he : g x = x := hr.resolve_right fun h => hx h.2.1
    change g x ∈ V ↔ x ∈ V
    rw [he]
  · intro x y
    change R.r x y ↔ g x = g y
    constructor
    · intro h
      exact congrArg Quotient.out (Quotient.sound (s := R) h)
    · intro h
      have he := congrArg (Quotient.mk R) h
      unfold g at he
      simp only [Quotient.out_eq] at he
      exact Quotient.exact he

def embed (x : C) : C := fun i => if i % 2 = 0 then false else x (i / 2)

theorem noBorelR : ¬ BorelReducible R (EqSetoid C) := by
  rintro ⟨g, hg, hr⟩
  have hm : Measurable embed := by
    apply measurable_pi_lambda
    intro i
    unfold embed
    by_cases h : i % 2 = 0
    · simp only [if_pos h]
      exact measurable_const
    · simp only [if_neg h]
      exact measurable_pi_apply _
  have hd (x : C) : embed x ∈ D := by
    intro n
    exact if_pos (by omega)
  have ho (x : C) : oddPart (embed x) = x := by
    funext n
    change (if (2*n+1) % 2 = 0 then false else x ((2*n+1)/2)) = x n
    rw [if_neg (by omega), show (2*n+1)/2 = n by omega]
  apply noBorel
  refine ⟨g ∘ embed, hg.comp hm, fun x y => ?_⟩
  simp only [Function.comp_apply]
  rw [← hr (embed x) (embed y)]
  constructor
  · intro h
    exact Or.inr ⟨hd x, hd y, by simpa only [ho] using h⟩
  · rintro (he | ⟨_, _, he⟩)
    · have h := congrArg oddPart he
      simp only [ho] at h
      exact h ▸ E0.refl x
    · simpa only [ho] using he

end OMA.Aux_mo_445840

open OMA.Aux_mo_445840 OMA.S_mo_445840

theorem OMA.solution : type_of% @OMA.S_mo_445840.main := by
  refine ⟨?_, ⟨generic, borelZero, noBaire, noBorel⟩,
    ⟨R, EqSetoid C, borelR, measurableSet_eq_fun measurable_fst measurable_snd,
      reduceR, ?_, noBorelR⟩⟩
  · rintro X Y _ _ _ _ _ _ E F ⟨g, hg, hr⟩
    exact ⟨⟨g, toBaire hg, hr⟩, inject hr⟩
  · obtain ⟨g, _, hr⟩ := reduceR
    exact inject hr
