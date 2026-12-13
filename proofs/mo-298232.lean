import OMAStatements.S_mo_298232
import Mathlib

-- Problem: mo-298232
-- Upstream: https://mathoverflow.net/questions/298232
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Cardinal


namespace OMA.Aux_mo_298232

abbrev W := (aleph.{0} 1).ord.ToType

structure Node where
  key : W × W
  level : W
  bound : level ≤ key.1

instance : PartialOrder Node where
  le x y := x.key = y.key ∧ x.level ≤ y.level
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1, h.2.trans g.2⟩
  le_antisymm x y h g := by
    have e := h.1
    have d := le_antisymm h.2 g.2
    cases x
    cases y
    congr

lemma rising (x y : Node) (h : x < y) : x.level < y.level :=
  lt_of_not_ge fun g => h.not_ge ⟨h.le.1.symm, g⟩

lemma colors (b : W) : ∃ f : W → ℕ, Set.InjOn f (Set.Iic b) := by
  have hc : (Set.Iio b).Countable :=
    le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp (by
      have h := mk_Iio_lt b (by unfold W; rw [mk_ord_toType, Ordinal.type_toType])
      exact h.trans_le (mk_ord_toType _).le))
  have hd : (Set.Iic b).Countable := by
    rw [← Set.Iio_insert]
    exact hc.insert b
  exact Set.countable_iff_exists_injOn.mp hd

end OMA.Aux_mo_298232

open OMA.Aux_mo_298232 OMA.S_mo_298232

theorem OMA.solution : type_of% @OMA.S_mo_298232.main := by
  classical
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro T inst
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨fun n => {x | f x = n}, fun x => ⟨f x, rfl⟩,
        fun _ x hx y hy h => hf x y h (Eq.trans hx (Eq.symm hy))⟩
    · rintro ⟨A, hA, ha⟩
      choose f hf using hA
      exact ⟨f, fun x y h e => ha (f y) x (e ▸ hf x) y (hf y) h⟩
  · rintro T inst ⟨f, hf⟩ ⟨C, hc, hsize⟩
    have hin : Function.Injective (fun x : C => f x.val) := by
      intro x y he
      apply Subtype.ext
      rcases hc x x.property y y.property with h | h
      · exact h.eq_or_lt.resolve_right fun g => hf _ _ g he
      · exact (h.eq_or_lt.resolve_right fun g => hf _ _ g he.symm).symm
    exact aleph0_lt_aleph_one.not_ge (hsize.trans ((mk_le_of_injective hin).trans
      (le_of_eq mk_nat)))
  · refine ⟨Node, inferInstance, Node.level, ?_, ?_, rising, ?_, ?_⟩
    · intro t
      constructor
      · exact (InvImage.wf (fun x : {s : Node // s < t} => x.val.level)
          wellFounded_lt).mono fun _ _ h => rising _ _ h
      · intro a b ha hb
        have e := ha.le.1.trans hb.le.1.symm
        exact (le_total a.level b.level).imp (fun h => ⟨e, h⟩) (fun h => ⟨e.symm, h⟩)
    · choose f hf using colors
      refine ⟨fun x => f x.key.1 x.level, ?_⟩
      rintro ⟨k, a, ha⟩ ⟨l, b, hb⟩ h
      have e : k = l := h.le.1
      subst l
      exact fun he => (rising _ _ h).ne (hf k.1 ha hb he)
    · intro t γ h
      exact ⟨⟨t.key, γ, h.le.trans t.bound⟩,
        lt_of_le_not_ge ⟨rfl, h.le⟩ (fun g => h.not_ge g.2), rfl⟩
    · intro β
      let f : W → {t : Node // t.level = β} := fun i => ⟨⟨(β, i), β, le_rfl⟩, rfl⟩
      have hi : Function.Injective f := fun _ _ h => congrArg (fun t => t.val.key.2) h
      exact (mk_ord_toType (aleph.{0} 1)).ge.trans (mk_le_of_injective hi)
  · intro T inst dec p hp t
    by_cases h : ∃ n, (t, n) ∈ p
    · exact ⟨p, hp, le_rfl, h⟩
    obtain ⟨n, hn⟩ := Finset.exists_nat_subset_range (p.image Prod.snd)
    have fresh : ∀ x : T, (x, n) ∉ p := fun x hx =>
      (lt_irrefl n) (Finset.mem_range.mp (hn (Finset.mem_image_of_mem Prod.snd hx)))
    refine ⟨insert (t, n) p, ?_, Finset.subset_insert _ _, n, Finset.mem_insert_self _ _⟩
    obtain ⟨hf, hs⟩ := hp
    unfold IsBaumgartnerCond
    simp only [Finset.mem_insert, Prod.mk.injEq]
    grind
  · intro T inst dec G hg ht
    choose p hp n hn using ht
    refine ⟨n, fun x y h e => ?_⟩
    exact (hg _ (hp x) _ (hp y)).2 x y (n y)
      (Finset.mem_union_left _ (e ▸ hn x)) (Finset.mem_union_right _ (hn y)) h
  · rintro T inst dec ⟨C, hc, hsize⟩
    let f : C → Finset (T × ℕ) := fun x => {(x.val, 0)}
    refine ⟨Set.range f, ?_, ?_, ?_⟩
    · apply hsize.trans
      apply mk_le_of_injective (f := fun x : C => (⟨f x, x, rfl⟩ : Set.range f))
      intro x y he
      have e : f x = f y := congrArg Subtype.val he
      apply Subtype.ext
      simpa [f] using e
    · rintro _ ⟨x, rfl⟩
      simp [IsBaumgartnerCond, f]
      grind
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ ne h
      have d : x.val ≠ y.val := fun e => ne (congrArg f (Subtype.ext e))
      have hx : (x.val, 0) ∈ f x ∪ f y := Finset.mem_union_left _ (Finset.mem_singleton_self _)
      have hy : (y.val, 0) ∈ f x ∪ f y := Finset.mem_union_right _ (Finset.mem_singleton_self _)
      rcases hc x x.property y y.property with g | g
      · exact h.2 _ _ _ hx hy (lt_of_le_of_ne g d)
      · exact h.2 _ _ _ hy hx (lt_of_le_of_ne g d.symm)
