import OMAStatements.S_mo_255435
import Mathlib

-- Problem: mo-255435
-- Upstream: https://mathoverflow.net/questions/255435
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_255435
open Cardinal Ordinal Set OMA.S_mo_255435

abbrev W := Iio (ω₁ : Ordinal.{0})

lemma cnt (a : W) : Countable (Iio a) := by
  have : Countable (Iio a.val) := by
    rw [← mk_le_aleph0_iff, Cardinal.mk_Iio_ordinal, lift_le_aleph0, ← lt_aleph_one_iff,
      ← lt_ord, ord_aleph]
    exact a.property
  exact Function.Injective.countable (f := fun x : Iio a =>
    (⟨x.val.val, x.property⟩ : Iio a.val)) (fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : Iio a.val => z.val) h)))

def SmallVals (a : W) (f : W → ℚ) :=
  ∀ n : ℕ, {x | x < a ∧ f x ≤ n}.Finite

def Agree (a : W) (f g : W → ℚ) :=
  {x | x < a ∧ f x ≠ g x}.Finite

def Good (a : W) (F : Iio a → W → ℚ) :=
  (∀ b, SmallVals b.val (F b)) ∧
  ∀ b c, b ≤ c → Agree b.val (F b) (F c)

lemma extend (a : W) (F : Iio a → W → ℚ) :
    ∃ f, Good a F → SmallVals a f ∧ ∀ b, Agree b.val (F b) f := by
  classical
  by_cases H : Good a F
  · have := cnt a
    obtain ⟨e, he⟩ := Countable.exists_injective_nat (Iio a)
    have ex (x : Iio a) : ∃ n, ∃ b, x ≤ b ∧ e b = n := ⟨_, x, le_rfl, rfl⟩
    choose p hp ep using fun x => Nat.find_spec (ex x)
    have low (x b : Iio a) (h : x ≤ b) : e (p x) ≤ e b := by
      rw [ep]
      exact Nat.find_min' (ex x) ⟨b, h, rfl⟩
    let f : W → ℚ := fun x => if h : x < a then
      max (F (p ⟨x,h⟩) x) (e (p ⟨x,h⟩) : ℚ) else 0
    have fin (n : ℕ) : (e ⁻¹' Iic n).Finite :=
      (finite_Iic n).preimage he.injOn
    refine ⟨f, fun _ => ⟨?_, ?_⟩⟩
    · intro n
      refine ((fin n).biUnion (t := fun b =>
        insert b.val {x | x < b.val ∧ F b x ≤ (n : ℚ)})
        (fun b _ => (H.1 b n).insert _)).subset ?_
      rintro x ⟨hx, h⟩
      simp only [f, dif_pos hx, max_le_iff] at h
      let y : Iio a := ⟨x,hx⟩
      refine mem_biUnion (show p y ∈ e ⁻¹' Iic n from Nat.cast_le.mp h.2) ?_
      rcases (show x ≤ (p y).val from hp y).eq_or_lt with heq|hlt
      · exact Or.inl heq
      · exact Or.inr ⟨hlt,h.1⟩
    · intro b
      let D := fun c : Iio a => {x | x < b.val ∧ x < c.val ∧ F b x ≠ F c x}
      have hd (c) : (D c).Finite := by
        rcases le_total b c with h|h
        · exact (H.2 b c h).subset fun _ hx => ⟨hx.1,hx.2.2⟩
        · exact (H.2 c b h).subset fun _ hx => ⟨hx.2.1,Ne.symm hx.2.2⟩
      refine ((fin (e b)).biUnion (t := fun c => insert c.val
        (D c ∪ {x | x < c.val ∧ F c x ≤ (e c : ℚ)}))
        (fun c _ => ((hd c).union (H.1 c (e c))).insert _)).subset ?_
      rintro x ⟨hx, hn⟩
      have ha := hx.trans b.property
      let y : Iio a := ⟨x,ha⟩
      refine mem_biUnion (show p y ∈ e ⁻¹' Iic (e b) from low y b hx.le) ?_
      rcases (show x ≤ (p y).val from hp y).eq_or_lt with heq|hlt
      · exact Or.inl heq
      right
      by_cases h : F (p y) x ≤ (e (p y) : ℚ)
      · exact Or.inr ⟨hlt,h⟩
      left
      refine ⟨hx,hlt,?_⟩
      simp only [f, dif_pos ha] at hn
      rw [← max_eq_left (le_of_not_ge h)]
      exact hn
  · exact ⟨0, fun h => (H h).elim⟩

noncomputable def step (a : W) (g : ∀ b : W, b < a → W → ℚ) :=
  (extend a (fun b => g b.val b.property)).choose

noncomputable def family : W → W → ℚ :=
  wellFounded_lt.fix (C := fun _ : W => W → ℚ) step

lemma spec (a : W) : SmallVals a (family a) ∧ ∀ b < a, Agree b (family b) (family a) := by
  apply wellFounded_lt.induction a
  · intro a ih
    have hg : Good a (fun b => family b.val) := by
      refine ⟨fun b => (ih _ b.property).1, ?_⟩
      intro b c h
      rcases h.eq_or_lt with rfl|hlt
      · simp [Agree]
      · exact (ih _ c.property).2 _ hlt
    have eq : family a = (extend a (fun b => family b.val)).choose := by
      unfold family
      rw [WellFounded.fix_eq]
      rfl
    have h := (extend a (fun b => family b.val)).choose_spec hg
    rw [eq]
    exact ⟨h.1, fun b hb => h.2 ⟨b,hb⟩⟩

def tree : Set Node := {t | Agree t.height (family t.height) t.val}

lemma level (a : W) : {t ∈ tree | t.height = a}.Countable := by
  classical
  have := cnt a
  let L := {t ∈ tree | t.height = a}
  let graph (t : L) : Set (Iio a × ℚ) :=
    {p | family a p.1.val ≠ t.val.val p.1.val ∧ t.val.val p.1.val = p.2}
  have fin (t : L) : (graph t).Finite := by
    have ht : Agree a (family a) t.val.val := t.property.2 ▸
      (show Agree t.val.height (family t.val.height) t.val.val from t.property.1)
    refine Set.Finite.of_injOn (f := fun p : Iio a × ℚ => p.1.val)
      ?_ ?_ ht
    · exact fun p hp => ⟨p.1.property,hp.1⟩
    rintro ⟨x,q⟩ ⟨_,hq⟩ ⟨y,r⟩ ⟨_,hr⟩ h
    change t.val.val x.val = q at hq
    change t.val.val y.val = r at hr
    subst q r
    have e : x = y := Subtype.ext h
    subst y
    rfl
  have inj : Function.Injective graph := by
    intro t u h
    have ev : t.val.val = u.val.val := by
      funext x
      by_cases hx : x < a
      · by_contra hn
        let y : Iio a := ⟨x,hx⟩
        by_cases he : family a x = t.val.val x
        · have hm : (y,u.val.val x) ∈ graph u := ⟨he ▸ hn,rfl⟩
          rw [← h] at hm
          exact hn hm.2
        · have hm : (y,t.val.val x) ∈ graph t := ⟨he,rfl⟩
          rw [h] at hm
          exact hn hm.2.symm
      · rw [t.val.zero_of_ge x (t.property.2.trans_le (le_of_not_gt hx)),
          u.val.zero_of_ge x (u.property.2.trans_le (le_of_not_gt hx))]
    have eh := t.property.2.trans u.property.2.symm
    apply Subtype.ext
    generalize t.val = v at ev eh ⊢
    generalize u.val = w at ev eh ⊢
    cases v
    cases w
    congr
  rw [← countable_coe_iff]
  have : Countable {s : Set (Iio a × ℚ) | s.Finite} :=
    countable_coe_iff.mpr Countable.ofPred_finite
  exact Function.Injective.countable (f := fun t : L =>
    (⟨graph t,fin t⟩ : {s : Set (Iio a × ℚ) | s.Finite}))
    fun _ _ h => inj (congrArg Subtype.val h)

def nextW (x : W) : W := ⟨Order.succ x.val, (isSuccLimit_omega 1).succ_lt x.property⟩

lemma above (x : W) : x < nextW x := Order.lt_succ x.val

lemma impossible (g : W → ℚ) (hg : ∀ a, SmallVals a g) : False := by
  have fin (n : ℕ) : {x | g x ≤ n}.Finite := by
    by_contra h
    obtain ⟨s,hs,hc,hi⟩ := Set.Infinite.exists_subset_countable_infinite h
    have := countable_coe_iff.mpr hc
    let f := fun x : s => (nextW x.val).val
    let a : W := ⟨⨆ i, f i, iSup_lt_omega_one (fun i => (nextW i.val).property)⟩
    apply hi
    refine (hg a n).subset fun x hx => ⟨?_, hs hx⟩
    exact (above x).trans_le (show nextW x ≤ a from Ordinal.le_iSup f ⟨x,hx⟩)
  have hc : (univ : Set W).Countable := by
    refine (countable_iUnion (fun n => (fin n).countable)).mono fun x _ => ?_
    obtain ⟨n,hn⟩ := exists_nat_gt (g x)
    exact mem_iUnion.mpr ⟨n,hn.le⟩
  have h := mk_le_aleph0_iff.mpr (countable_univ_iff.mp hc)
  rw [W, Cardinal.mk_Iio_ordinal, lift_le_aleph0, card_omega] at h
  exact aleph0_lt_aleph_one.not_ge h

end OMA.Aux_mo_255435

open OMA.Aux_mo_255435 OMA.S_mo_255435 Set

theorem OMA.solution : type_of% @OMA.S_mo_255435.main := by
  classical
  refine ⟨tree, ?_, ?_, ?_⟩
  · intro s t ht h
    change Agree t.height (family t.height) t.val at ht
    have ha : Agree s.height (family s.height) (family t.height) := by
      rcases h.1.eq_or_lt with he|hl
      · simp [he, Agree]
      · exact (spec _).2 _ hl
    refine (ha.union ht).subset ?_
    rintro x ⟨hx,hn⟩
    by_cases he : family s.height x = family t.height x
    · right
      refine ⟨hx.trans_le h.1, ?_⟩
      rwa [he, h.2 x hx] at hn
    · exact Or.inl ⟨hx,he⟩
  · intro a
    refine ⟨?_,level a⟩
    let t : Node := ⟨a, fun x => if x < a then family a x else 0,
      fun x hx => if_neg (not_lt.mpr hx)⟩
    refine ⟨t, ?_, rfl⟩
    refine (finite_empty.subset ?_)
    rintro x ⟨hx,hn⟩
    exact (hn (if_pos hx).symm).elim
  · rintro ⟨b,hb,hc⟩
    apply impossible (fun x => (b (nextW x)).val x)
    intro a n
    have ht : Agree (b a).height (family (b a).height) (b a).val := (hb a).1
    rw [(hb a).2] at ht
    refine (((spec a).1 n).union ht).subset ?_
    rintro x ⟨hx,hn⟩
    by_cases he : family a x = (b a).val x
    · left
      have hle : nextW x ≤ a := Order.succ_le_of_lt (show x.val < a.val from hx)
      have hh := (hc _ _ hle).2 x (by rw [(hb _).2]; exact above x)
      exact ⟨hx, by rw [he, ← hh]; exact hn⟩
    · exact Or.inr ⟨hx,he⟩
