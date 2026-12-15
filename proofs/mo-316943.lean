import OMAStatements.S_mo_316943
import Mathlib

-- Problem: mo-316943
-- Upstream: https://mathoverflow.net/questions/316943
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_316943
open OMA.S_mo_316943 Cardinal Heyting
abbrev I := OmegaTwo
abbrev X := Set I
abbrev P := OrderDual {s : Set (X × Bool) // #s ≤ #I ∧
  ∀ x b c, (x,b) ∈ s → (x,c) ∈ s → b = c}

lemma large : ℵ₀ ≤ #I := by
  unfold I OmegaTwo
  rw [mk_toType, Ordinal.card_omega]
  exact aleph0_le_aleph _

abbrev B := Regular (LowerSet P)

noncomputable instance alg : CompleteBooleanAlgebra B where
  __ := (inferInstance : BooleanAlgebra B)
  __ := (Regular.gi (α := LowerSet P)).liftCompleteLattice

def cone (p : P) : B := Regular.toRegular (LowerSet.Iic p)

lemma cone_le {p : P} {b : B} : cone p ≤ b ↔ p ∈ b.val :=
  Regular.gi.gc _ _ |>.trans LowerSet.Iic_le

lemma pos (p : P) : ⊥ < cone p := by
  refine lt_of_le_not_ge bot_le ?_
  rw [cone_le]
  exact fun h => h

lemma witness {b : B} (h : ⊥ < b) : ∃ p, cone p ≤ b := by
  by_contra! hn
  apply h.not_ge
  change b.val ≤ (⊥ : LowerSet P)
  intro p hp
  exact (hn p (cone_le.mpr hp)).elim

lemma mono {p q : P} (h : p ≤ q) : cone p ≤ cone q := by
  apply Regular.toRegular.monotone
  exact LowerSet.Iic_le.mpr h

lemma split (p : P) : ∃ q r : P, q ≤ p ∧ r ≤ p ∧ cone q ⊓ cone r = ⊥ := by
  obtain ⟨x,hx⟩ : ∃ x : X, x ∉ Prod.fst '' p.val := by
    by_contra! h
    have e : Prod.fst '' p.val = Set.univ := Set.eq_univ_of_forall h
    have k := (mk_image_le (f := Prod.fst) (s := p.val)).trans p.property.1
    rw [e, mk_univ, mk_set] at k
    exact (cantor _).not_ge k
  have fresh (b : Bool) : (x,b) ∉ p.val := fun h => hx ⟨_,h,rfl⟩
  let f (b : Bool) : P := ⟨insert (x,b) p.val, by
    refine ⟨mk_insert_le.trans ((add_le_add p.property.1 (one_le_aleph0.trans large)).trans_eq
      (add_eq_self large)), ?_⟩
    intro y c d hc hd
    simp only [Set.mem_insert_iff, Prod.mk.injEq] at hc hd
    have old := p.property.2
    grind⟩
  refine ⟨f true, f false, Set.subset_insert .., Set.subset_insert .., ?_⟩
  have e : LowerSet.Iic (f true) ⊓ LowerSet.Iic (f false) = ⊥ := by
    apply eq_bot_iff.mpr
    intro r hr
    have a : (f true).val ⊆ r.val := hr.1
    have b : (f false).val ⊆ r.val := hr.2
    exact Bool.noConfusion (r.property.2 x true false (a (Set.mem_insert ..)) (b (Set.mem_insert ..)))
  apply Regular.coe_injective
  simp only [cone, Regular.coe_inf, Regular.coe_toRegular, ← compl_compl_inf_distrib,
    e, compl_bot, compl_top, Regular.coe_bot]

lemma bound {J : Type} [LinearOrder J] (hj : #J ≤ #I) (p : P) (g : J → P)
    (hp : ∀ j, g j ≤ p) (hg : Antitone g) :
    ∃ r : P, r ≤ p ∧ ∀ j, r ≤ g j := by
  by_cases h : Nonempty J
  · let s := ⋃ j, (g j).val
    have sub (j : J) : (g j).val ⊆ s := Set.subset_iUnion (fun i => (g i).val) j
    have sm : #s ≤ #I :=
      (mk_iUnion_le _).trans ((mul_le_mul' hj (ciSup_le' fun j => (g j).property.1)).trans_eq
        (mul_eq_self large))
    have fn : ∀ x b c, (x,b) ∈ s → (x,c) ∈ s → b = c := by
      intro x b c hb hc
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hb
      obtain ⟨j,hj'⟩ := Set.mem_iUnion.mp hc
      rcases le_total i j with l|l
      · exact (g j).property.2 x b c ((show (g i).val ⊆ (g j).val from hg l) hi) hj'
      · exact (g i).property.2 x b c hi ((show (g j).val ⊆ (g i).val from hg l) hj')
    exact ⟨⟨s,sm,fn⟩, Set.Subset.trans (hp h.some) (sub h.some), sub⟩
  · exact ⟨p,le_rfl,fun j => (h ⟨j⟩).elim⟩

lemma meetAll (p : P) (D : I → P → Prop)
    (dense : ∀ i r, r ≤ p → ∃ t, t ≤ r ∧ D i t) :
    ∃ r : P, r ≤ p ∧ ∀ i, ∃ t, r ≤ t ∧ D i t := by
  classical
  let : Nonempty P := ⟨p⟩
  let good (i : I) (g : ∀ j, j < i → P) (t : P) :=
    t ≤ p ∧ D i t ∧ ∀ j h, t ≤ g j h
  let step (i : I) (g : ∀ j, j < i → P) := Classical.epsilon (good i g)
  let f : I → P := wellFounded_lt.fix (C := fun _ => P) step
  have ok (i : I) : good i (fun j _ => f j) (f i) := by
    apply wellFounded_lt.induction i
    intro i ih
    have e : f i = step i (fun j _ => f j) := WellFounded.fix_eq _ _ _
    rw [e]
    apply Classical.epsilon_spec
    let g : {j // j < i} → P := fun j => f j.val
    have anti : Antitone g := by
      intro a b hab
      rcases hab.eq_or_lt with h|h
      · exact le_of_eq (congrArg g h.symm)
      · exact (ih b.val b.property).2.2 a.val h
    obtain ⟨r,hr,hl⟩ := bound (mk_subtype_le _) p g (fun j => (ih _ j.property).1) anti
    obtain ⟨t,ht,hd⟩ := dense i r hr
    exact ⟨t,ht.trans hr,hd,fun j h => ht.trans (hl ⟨j,h⟩)⟩
  have anti : Antitone f := by
    intro i j h
    rcases h.eq_or_lt with e|e
    · exact le_of_eq (congrArg f e.symm)
    · exact (ok j).2.2 i e
  obtain ⟨r,hr,hl⟩ := bound le_rfl p f (fun i => (ok i).1) anti
  exact ⟨r,hr,fun i => ⟨f i,hl i,(ok i).2.1⟩⟩

end OMA.Aux_mo_316943

open OMA.Aux_mo_316943

theorem OMA.solution : type_of% @OMA.S_mo_316943.main := by
  let z : P := ⟨∅, by simp, by simp⟩
  refine ⟨B, alg, ⟨⊥,cone z,(pos z).ne⟩, ?_, ?_⟩
  · intro b hb
    obtain ⟨p,hp⟩ := witness hb
    obtain ⟨q,r,hq,hr,e⟩ := split p
    refine ⟨cone q,pos q,lt_of_le_not_ge ((mono hq).trans hp) ?_⟩
    intro h
    exact (pos r).not_ge ((le_inf (((mono hr).trans hp).trans h) le_rfl).trans e.le)
  · intro b hb f hf
    obtain ⟨p,hp⟩ := witness hb
    let D (i : I) (t : P) := ∃ n, cone t ≤ f i n
    have dense : ∀ i r, r ≤ p → ∃ t, t ≤ r ∧ D i t := by
      intro i r hr
      have h : ⊥ < ⨆ n, cone r ⊓ f i n := by
        refine lt_of_lt_of_eq (pos r) ?_
        calc
          cone r = cone r ⊓ b := (inf_eq_left.mpr ((mono hr).trans hp)).symm
          _ = cone r ⊓ (⨆ n, f i n) := congrArg (fun x => cone r ⊓ x) (hf i).1.symm
          _ = _ := inf_iSup_eq (cone r) (f i)
      obtain ⟨n,hn⟩ : ∃ n, ⊥ < cone r ⊓ f i n := by
        by_contra! h'
        exact h.not_ge (iSup_le fun n => Classical.byContradiction fun hn => h' n (lt_of_le_not_ge bot_le hn))
      obtain ⟨s,hs⟩ := witness hn
      have hsr : s ∈ (cone r).val := cone_le.mp (hs.trans inf_le_left)
      by_cases ex : ∃ t, t ≤ r ∧ t ≤ s
      · obtain ⟨t,ht,hts⟩ := ex
        exact ⟨t,ht,n,(mono hts).trans (hs.trans inf_le_right)⟩
      have e : LowerSet.Iic s ⊓ LowerSet.Iic r = ⊥ := by
        apply eq_bot_iff.mpr
        exact fun t ht => (ex ⟨t,ht.2,ht.1⟩).elim
      have d : cone s ⊓ cone r = ⊥ := by
        apply Heyting.Regular.coe_injective
        simp only [cone, Heyting.Regular.coe_inf, Heyting.Regular.coe_toRegular,
          ← compl_compl_inf_distrib, e, compl_bot, compl_top, Heyting.Regular.coe_bot]
      exact ((pos s).not_ge ((le_inf le_rfl (cone_le.mpr hsr)).trans d.le)).elim
    obtain ⟨r,hr,h⟩ := meetAll p D dense
    have h' (i : I) : ∃ n, cone r ≤ f i n := by
      obtain ⟨t,ht,n,hn⟩ := h i
      exact ⟨n,(mono ht).trans hn⟩
    choose g hg using h'
    refine ⟨fun i => {g i},cone r,pos r,(mono hr).trans hp,fun i => ?_⟩
    simpa using hg i
