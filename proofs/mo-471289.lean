import OMAStatements.S_mo_471289
import Mathlib

-- Problem: mo-471289
-- Upstream: https://mathoverflow.net/questions/471289
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_471289

open OMA.S_mo_471289 ZFSet Cardinal

private theorem subset_tc (x : ZFSet.{u}) : x ⊆ transitiveClosure x :=
  ZFSet.subset_iUnion (fun n => iterSUnion n x) 0

private theorem singleton_subset_of_mem {y t : ZFSet.{u}} (h : y ∈ t) :
    ({y} : ZFSet.{u}) ⊆ t :=
  fun _ hz => (ZFSet.mem_singleton.mp hz).symm ▸ h

private theorem mk_singleton_toSet (z : ZFSet.{u}) : #({z} : ZFSet.{u}).toSet = 1 := by
  change #(({z} : ZFSet.{u}) : Set ZFSet.{u}) = 1
  rw [ZFSet.coe_singleton, Cardinal.mk_singleton]

private theorem tc_transitive (x : ZFSet.{u}) : (transitiveClosure x).IsTransitive := by
  intro y hy z hz
  obtain ⟨n, hn⟩ := ZFSet.mem_iUnion.mp hy
  exact ZFSet.mem_iUnion.mpr ⟨n + 1, ZFSet.mem_sUnion_of_mem hz hn⟩

private theorem tc_subset {x t : ZFSet.{u}} (h : x ⊆ t) (ht : t.IsTransitive) :
    transitiveClosure x ⊆ t := by
  have levels (n : ℕ) : iterSUnion n x ⊆ t := by
    induction n with
    | zero => exact h
    | succ n ih =>
      intro z hz
      obtain ⟨y, hy, hz⟩ := ZFSet.mem_sUnion.mp hz
      exact ht y (ih hy) hz
  intro z hz
  obtain ⟨n, hn⟩ := ZFSet.mem_iUnion.mp hz
  exact levels n hn

private theorem root_mem (y : ZFSet.{u}) : y ∈ transitiveClosure ({y} : ZFSet.{u}) :=
  subset_tc {y} (ZFSet.mem_singleton.mpr rfl)

private theorem tc_eq_of_transitive {x : ZFSet.{u}} (h : x.IsTransitive) :
    transitiveClosure x = x :=
  le_antisymm (tc_subset (fun _ hx => hx) h) (subset_tc x)

private theorem hStarTC_subset (x : ZFSet.{u}) : HStarTC x ⊆ HStar x := by
  rintro y ⟨e⟩ z hz
  exact ⟨(Set.embeddingOfSubset _ _ (tc_transitive {y} z hz)).trans e⟩

private theorem hStar_subset_tc_of_infinite {x : ZFSet.{u}} (hx : x.toSet.Infinite) :
    HStar x ⊆ HStarTC x := by
  intro y hy
  have hinf : ℵ₀ ≤ #x.toSet := @Cardinal.aleph0_le_mk _ hx.to_subtype
  have small {z : ZFSet.{u}} (hz : z ∈ transitiveClosure ({y} : ZFSet.{u})) :
      #z.toSet ≤ #x.toSet := (Cardinal.le_def _ _).mpr (hy z hz)
  have levels (n : ℕ) : #(iterSUnion n ({y} : ZFSet.{u})).toSet ≤ #x.toSet := by
    induction n with
    | zero =>
      simpa only [iterSUnion, mk_singleton_toSet] using Cardinal.one_le_aleph0.trans hinf
    | succ n ih =>
      let t := iterSUnion n ({y} : ZFSet.{u})
      have hs : (ZFSet.sUnion t).toSet = ⋃ z ∈ t.toSet, ZFSet.toSet z := by
        ext z
        change z ∈ ZFSet.sUnion t ↔ z ∈ ⋃ w ∈ t.toSet, ZFSet.toSet w
        simp only [ZFSet.mem_sUnion, Set.mem_iUnion]
        exact ⟨fun ⟨w, hw, hzw⟩ => ⟨w, hw, hzw⟩,
          fun ⟨w, hw, hzw⟩ => ⟨w, hw, hzw⟩⟩
      change #(ZFSet.sUnion t).toSet ≤ #x.toSet
      rw [hs]
      calc
        _ ≤ #t.toSet * ⨆ z : t.toSet, #(ZFSet.toSet z) := Cardinal.mk_biUnion_le _ _
        _ ≤ #x.toSet * #x.toSet := mul_le_mul' ih (ciSup_le' fun z =>
          small (ZFSet.mem_iUnion.mpr ⟨n, z.property⟩))
        _ = #x.toSet := Cardinal.mul_eq_self hinf
  change Nonempty ((transitiveClosure ({y} : ZFSet.{u})).toSet ↪ x.toSet)
  apply (Cardinal.le_def _ _).mp
  change #((ZFSet.iUnion fun n : ℕ => iterSUnion n ({y} : ZFSet.{u})) : Set ZFSet.{u}) ≤ _
  rw [ZFSet.coe_iUnion]
  calc
    _ ≤ ℵ₀ * ⨆ n : ℕ, #(iterSUnion n ({y} : ZFSet.{u})).toSet := by
      change #(⋃ n : ℕ, (iterSUnion n ({y} : ZFSet.{u})).toSet) ≤ _
      simpa using Cardinal.mk_iUnion_le_lift (fun n : ℕ => (iterSUnion n ({y} : ZFSet.{u})).toSet)
    _ ≤ ℵ₀ * #x.toSet := mul_le_mul' le_rfl (ciSup_le' levels)
    _ = #x.toSet := Cardinal.aleph0_mul_eq hinf

private def pointedCode {α : Type*} {y : ZFSet.{u}}
    (e : (transitiveClosure ({y} : ZFSet.{u})).toSet ↪ α) : Set (Option α × α) :=
  fun p => match p.1 with
    | none => p.2 = e ⟨y, root_mem y⟩
    | some a => ∃ c d : (transitiveClosure ({y} : ZFSet.{u})).toSet,
        e c = a ∧ e d = p.2 ∧ c.val ∈ d.val

private theorem eq_of_pointedCode_eq {α : Type*} {y z : ZFSet.{u}}
    {e : (transitiveClosure ({y} : ZFSet.{u})).toSet ↪ α}
    {f : (transitiveClosure ({z} : ZFSet.{u})).toSet ↪ α}
    (h : pointedCode e = pointedCode f) : y = z := by
  let t := transitiveClosure ({y} : ZFSet.{u})
  let s := transitiveClosure ({z} : ZFSet.{u})
  have ht : t.IsTransitive := tc_transitive _
  have hs : s.IsTransitive := tc_transitive _
  have same (a : ZFSet.{u}) : ∀ (ha : a ∈ t) (b : s.toSet),
      e ⟨a, ha⟩ = f b → a = b.val := by
    induction a using ZFSet.inductionOn with
    | h a ih =>
      intro ha b hab
      apply ZFSet.ext
      intro c
      constructor
      · intro hc
        let c' : t.toSet := ⟨c, ht a ha hc⟩
        have edge : (some (e c'), e ⟨a, ha⟩) ∈ pointedCode e :=
          ⟨c', ⟨a, ha⟩, rfl, rfl, hc⟩
        rw [h, hab] at edge
        obtain ⟨d, b', hd, hb', hdb'⟩ := edge
        have hcd : c = d.val := ih c hc c'.property d hd.symm
        rw [hcd, ← f.injective hb']
        exact hdb'
      · intro hc
        let c' : s.toSet := ⟨c, hs b.val b.property hc⟩
        have edge : (some (f c'), f b) ∈ pointedCode f := ⟨c', b, rfl, rfl, hc⟩
        rw [← h, ← hab] at edge
        obtain ⟨d, a', hd, ha', hda'⟩ := edge
        have hda : d.val ∈ a := by
          rw [← show a'.val = a from congrArg Subtype.val (e.injective ha')]
          exact hda'
        have hdc : d.val = c := ih d.val hda d.property c' hd
        exact hdc ▸ hda
  have root : (none, e ⟨y, root_mem y⟩) ∈ pointedCode e := rfl
  rw [h] at root
  exact same y (root_mem y) ⟨z, root_mem z⟩ root

private theorem cardinal_powerset (x : ZFSet.{u}) : #x.powerset.toSet = 2 ^ #x.toSet :=
  (Cardinal.mk_congr (ZFSet.powersetEquiv x)).trans (Cardinal.mk_powerset x.toSet)

private theorem hStarTC_cardinal_le {x : ZFSet.{u}} (hx : x.toSet.Infinite) :
    #(HStarTC x) ≤ #x.powerset.toSet := by
  have hinf : ℵ₀ ≤ #x.toSet := @Cardinal.aleph0_le_mk _ hx.to_subtype
  let encode : HStarTC x → Set (Option x.toSet × x.toSet) :=
    fun y => pointedCode (Classical.choice y.property)
  have he : Function.Injective encode := fun _ _ h => Subtype.ext (eq_of_pointedCode_eq h)
  calc
    _ ≤ #(Set (Option x.toSet × x.toSet)) := Cardinal.mk_le_of_injective he
    _ = _ := by
      rw [Cardinal.mk_set, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id,
        Cardinal.mk_option, Cardinal.add_eq_left hinf (Cardinal.one_le_aleph0.trans hinf),
        Cardinal.mul_eq_self hinf, cardinal_powerset]

private theorem powerset_cardinal_le_hStar (x : ZFSet.{u}) :
    #x.powerset.toSet ≤ #(HStar x) := by
  let a := x.card.ord.toZFSet
  have ha : a.IsTransitive := (ZFSet.isOrdinal_toZFSet _).isTransitive
  have hc : #a.toSet = #x.toSet := by
    change #a = #x
    simp [ZFSet.cardinalMk_coe_sort, a]
  have hincl : a.powerset.toSet ⊆ HStar x := by
    intro y hy z hz
    have hz' : z ∈ a.powerset := tc_subset (singleton_subset_of_mem hy) ha.powerset hz
    apply (Cardinal.le_def _ _).mp
    rw [← hc]
    exact Cardinal.mk_le_mk_of_subset (ZFSet.mem_powerset.mp hz')
  rw [cardinal_powerset, ← hc, ← cardinal_powerset]
  exact Cardinal.mk_le_mk_of_subset hincl

private theorem tc_singleton_empty :
    transitiveClosure ({∅} : ZFSet.{u}) = {∅} := by
  apply tc_eq_of_transitive
  intro z hz w hw
  rw [ZFSet.mem_singleton.mp hz] at hw
  exact (ZFSet.notMem_empty w hw).elim

private theorem hStar_empty : HStar (∅ : ZFSet.{u}) = {∅} := by
  ext y
  change y ∈ HStar (∅ : ZFSet.{u}) ↔ y = ∅
  constructor
  · intro hy
    obtain ⟨e⟩ := hy y (root_mem y)
    exact (ZFSet.eq_empty y).mpr fun z hz =>
      ZFSet.notMem_empty _ (e ⟨z, hz⟩).property
  · rintro rfl z hz
    rw [tc_singleton_empty] at hz
    rw [ZFSet.mem_singleton.mp hz]
    exact ⟨Function.Embedding.refl _⟩

private theorem hStarTC_empty : HStarTC (∅ : ZFSet.{u}) = ∅ := by
  ext y
  constructor
  · rintro ⟨e⟩
    exact (ZFSet.notMem_empty _ (e ⟨y, root_mem y⟩).property).elim
  · exact False.elim

private theorem hStarTC_singleton_empty : HStarTC ({∅} : ZFSet.{u}) = {∅} := by
  ext y
  change y ∈ HStarTC ({∅} : ZFSet.{u}) ↔ y = ∅
  constructor
  · rintro ⟨e⟩
    apply (ZFSet.eq_empty y).mpr
    intro z hz
    have hz' := tc_transitive {y} y (root_mem y) hz
    have h : e ⟨z, hz'⟩ = e ⟨y, root_mem y⟩ := Subtype.ext
      ((ZFSet.mem_singleton.mp (e ⟨z, hz'⟩).property).trans
        (ZFSet.mem_singleton.mp (e ⟨y, root_mem y⟩).property).symm)
    have heq : z = y := congrArg Subtype.val (e.injective h)
    exact ZFSet.mem_irrefl y (heq ▸ hz)
  · rintro rfl
    change Nonempty ((transitiveClosure ({∅} : ZFSet.{u})).toSet ↪ _)
    rw [tc_singleton_empty]
    exact ⟨Function.Embedding.refl _⟩

private noncomputable def singletonTower : ℕ → ZFSet.{u}
  | 0 => ∅
  | n + 1 => {singletonTower n}

private theorem singleton_ne_empty (z : ZFSet.{u}) : ({z} : ZFSet.{u}) ≠ ∅ :=
  fun h => ZFSet.notMem_empty z (h ▸ ZFSet.mem_singleton.mpr rfl)

private theorem singletonTower_injective : Function.Injective (singletonTower : ℕ → ZFSet.{u}) := by
  intro n
  induction n with
  | zero =>
    intro m h
    cases m with
    | zero => rfl
    | succ m => exact (singleton_ne_empty _ h.symm).elim
  | succ n ih =>
    intro m h
    cases m with
    | zero => exact (singleton_ne_empty _ h).elim
    | succ m => exact congrArg Nat.succ (ih (ZFSet.singleton_inj.mp h))

private theorem hStar_singleton_infinite : (HStar ({∅} : ZFSet.{u})).Infinite := by
  let t := ZFSet.range (singletonTower : ℕ → ZFSet.{u})
  have ht : t.IsTransitive := by
    intro z hz w hw
    obtain ⟨n, rfl⟩ := ZFSet.mem_range.mp hz
    cases n with
    | zero => exact (ZFSet.notMem_empty w hw).elim
    | succ n => exact ZFSet.mem_range.mpr ⟨n, (ZFSet.mem_singleton.mp hw).symm⟩
  apply (Set.infinite_range_of_injective singletonTower_injective).mono
  rintro y ⟨n, rfl⟩ z hz
  have hroot : singletonTower n ∈ t := ZFSet.mem_range.mpr ⟨n, rfl⟩
  have hzt : z ∈ t := tc_subset (singleton_subset_of_mem hroot) ht hz
  obtain ⟨m, rfl⟩ := ZFSet.mem_range.mp hzt
  change Nonempty ((singletonTower m).toSet ↪ ({∅} : ZFSet.{u}).toSet)
  apply (Cardinal.le_def _ _).mp
  cases m with
  | zero =>
    change #((∅ : ZFSet.{u}) : Set ZFSet.{u}) ≤ _
    rw [ZFSet.coe_empty]
    exact Cardinal.mk_le_mk_of_subset (Set.empty_subset _)
  | succ m =>
    change #({singletonTower m} : ZFSet.{u}).toSet ≤ _
    rw [mk_singleton_toSet, mk_singleton_toSet]

end OMA.Aux_mo_471289

open OMA.Aux_mo_471289 in
theorem OMA.solution : type_of% @OMA.S_mo_471289.main := by
  refine ⟨fun x => ⟨subset_tc x, tc_transitive x, fun _ => tc_subset⟩,
    hStarTC_subset, ?_, ⟨hStar_empty, hStarTC_empty⟩,
    ⟨hStar_singleton_infinite, hStarTC_singleton_empty⟩⟩
  intro x hx
  have he := Set.Subset.antisymm (hStar_subset_tc_of_infinite hx) (hStarTC_subset x)
  refine ⟨he, Cardinal.eq.mp (le_antisymm ?_ (powerset_cardinal_le_hStar x))⟩
  rw [he]
  exact hStarTC_cardinal_le hx
