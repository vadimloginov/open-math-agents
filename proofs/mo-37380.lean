import OMAStatements.S_mo_37380
import Mathlib

-- Problem: mo-37380
-- Upstream: https://mathoverflow.net/questions/37380
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Topology


namespace OMA.Aux_mo_37380
open ContinuousMap Filter
universe u

inductive X : Type u
| x | p | q | b (n : ℕ) | c (n : ℕ)

open X

def Good (s : Set X) : Prop :=
  (x ∈ s → ∀ n, b n ∈ s) ∧
  (∀ n, c n ∈ s → b n ∈ s ∧ q ∈ s) ∧
  (p ∈ s → q ∈ s ∧ ∀ᶠ n in atTop, c n ∈ s)

instance : TopologicalSpace X where
  IsOpen := Good
  isOpen_univ := ⟨by simp, by simp, fun _ => ⟨trivial, Eventually.of_forall fun _ => trivial⟩⟩
  isOpen_inter s t h k := by
    refine ⟨fun a n => ⟨h.1 a.1 n, k.1 a.2 n⟩, fun n a => ?_, fun a => ?_⟩
    · obtain ⟨d,e⟩ := h.2.1 n a.1
      obtain ⟨f,g⟩ := k.2.1 n a.2
      exact ⟨⟨d,f⟩,⟨e,g⟩⟩
    · obtain ⟨d,e⟩ := h.2.2 a.1
      obtain ⟨f,g⟩ := k.2.2 a.2
      exact ⟨⟨d,f⟩, e.and g⟩
  isOpen_sUnion S h := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨s,hs,a⟩ n
      exact ⟨s,hs,(h s hs).1 a n⟩
    · rintro n ⟨s,hs,a⟩
      obtain ⟨d,e⟩ := (h s hs).2.1 n a
      exact ⟨⟨s,hs,d⟩,s,hs,e⟩
    · rintro ⟨s,hs,a⟩
      obtain ⟨d,e⟩ := (h s hs).2.2 a
      exact ⟨⟨s,hs,d⟩,e.mono fun _ z => ⟨s,hs,z⟩⟩

lemma jump {s : Set X} (f g : C(s,s))
    (h : ∀ a : s, ∀ t : Set X, IsOpen t → (f a).val ∈ t → (g a).val ∈ t) :
    f.Homotopic g := by
  classical
  refine ⟨⟨fun z => if z.1 = 0 then f z.2 else g z.2, ?_⟩, by simp, by simp⟩
  apply continuous_def.mpr
  intro v hv
  obtain ⟨t,ht,rfl⟩ := isOpen_induced_iff.mp hv
  have H := (f.continuous.comp (continuous_snd (X := unitInterval))).isOpen_preimage _ hv
  have K := (g.continuous.comp (continuous_snd (X := unitInterval))).isOpen_preimage _ hv
  convert H.union ((isOpen_ne_fun continuous_fst (continuous_const (y := (0 : unitInterval)))).inter K) using 1
  ext z
  change (if z.1 = 0 then f z.2 else g z.2).val ∈ t ↔
    (f z.2).val ∈ t ∨ z.1 ≠ 0 ∧ (g z.2).val ∈ t
  split_ifs with a
  · simp [a]
  · simp [a]
    exact h z.2 t ht

def d : X → X
  | b n => c n
  | a => a

lemma move (a : X) (t : Set X) (ht : IsOpen t) (ha : d a ∈ t) : a ∈ t := by
  cases a with
  | b n => exact (show Good t from ht).2.1 n ha |>.1
  | _ => exact ha

def trim (t : Set X) : Set X := {a | a ≠ x ∧ d a ∈ t}

lemma trimmed {t : Set X} (ht : IsOpen t) : IsOpen (trim t) := by
  change Good t at ht
  change Good (trim t)
  exact ⟨fun h => (h.1 rfl).elim, fun n h =>
    ⟨⟨by simp,h.2⟩,by simp,(ht.2.1 n h.2).2⟩, fun h =>
    ⟨⟨by simp,(ht.2.2 h.2).1⟩,(ht.2.2 h.2).2.mono fun _ a => ⟨by simp,a⟩⟩⟩

lemma retract {t : Set X} (hq : q ∈ t) :
    ContractibleSpace (trim t) := by
  let s := trim t
  let Q : s := ⟨q,by simp,hq⟩
  have hd : ∀ a : s, d a.val ∈ s := by
    rintro ⟨a,ha⟩
    cases a with
    | b n => exact ⟨by simp [d],ha.2⟩
    | _ => exact ha
  have hc : Continuous (fun a : s => d a.val) := by
    apply continuous_def.mpr
    intro v hv
    convert (trimmed hv).preimage (continuous_subtype_val (p := fun a => a ∈ s)) using 1
    ext a
    exact ⟨fun h => ⟨a.property.1,h⟩,fun h => h.2⟩
  let f : C(s,s) := ⟨_,hc.subtype_mk hd⟩
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨Q,(jump f (ContinuousMap.id s) (fun a => move a.val)).symm.trans ?_⟩
  apply jump
  rintro ⟨a,ha⟩ v hv h
  change d a ∈ v at h
  change Good v at hv
  change q ∈ v
  cases a with
  | x => exact (ha.1 rfl).elim
  | p => exact (hv.2.2 h).1
  | q => exact h
  | b n | c n => exact (hv.2.1 n h).2

def V : Set X := {a | a = x ∨ ∃ n, a = b n}

lemma vo : IsOpen V := by
  change Good V
  simp [Good,V]

lemma point (s : Set X) (a : s)
    (h : ∀ t : Set X, IsOpen t → a.val ∈ t → s ⊆ t) : ContractibleSpace s := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  exact ⟨a,(jump (ContinuousMap.const s a) (ContinuousMap.id s)
    fun z t ht ha => h t ht ha z.property).symm⟩

instance : StronglyLocallyContractibleSpace X where
  contractible_basis a := by
    rw [Filter.hasBasis_self]
    intro v hv
    obtain ⟨t,ht,ho,ha⟩ := mem_nhds_iff.mp hv
    have H : Good t := ho
    have aux (he : a ≠ x) (hd : d a ∈ t) (hq : q ∈ t) :
        ∃ s ∈ 𝓝 a, ContractibleSpace s ∧ s ⊆ v :=
      ⟨trim t,(trimmed ho).mem_nhds ⟨he,hd⟩,retract hq,
        fun z hz => ht (move z t ho hz.2)⟩
    have sub (w : Set X) (hw : IsOpen w) (hx : x ∈ w) : V ⊆ w := by
      rintro z (rfl | ⟨n,rfl⟩)
      · exact hx
      · exact (show Good w from hw).1 hx n
    cases a with
    | x =>
      have hx : x ∈ V := Or.inl rfl
      exact ⟨V,vo.mem_nhds hx,point V ⟨x,hx⟩ sub,(sub t ho ha).trans ht⟩
    | p => exact aux (by simp) ha (H.2.2 ha).1
    | c n => exact aux (by simp) ha (H.2.1 n ha).2
    | q => exact aux (by simp) ha ha
    | b n =>
      have hb : IsOpen ({b n} : Set X) := by
        change Good _
        simp [Good]
      exact ⟨_,hb.mem_nhds rfl,point _ ⟨b n,rfl⟩ (fun _ _ h => Set.singleton_subset_iff.mpr h),
        Set.singleton_subset_iff.mpr (ht ha)⟩

lemma impossible (h : StronglyLocallyContractibleSpace (closure V)) : False := by
  have hp : p ∈ closure V := by
    apply mem_closure_iff.mpr
    intro t ht ha
    change Good t at ht
    obtain ⟨n,hn⟩ := (ht.2.2 ha).2.exists
    exact ⟨b n,(ht.2.1 n hn).1,Or.inr ⟨n,rfl⟩⟩
  let P : closure V := ⟨p,hp⟩
  let W : Set X := {a | a ≠ x}
  have hw : IsOpen W := by
    change Good W
    simp [Good,W]
  obtain ⟨s,⟨hs,hc⟩,hsub⟩ := (contractible_basis P).mem_iff.mp
    ((hw.preimage continuous_subtype_val).mem_nhds (show P.val ∈ W by simp [P,W]))
  obtain ⟨r,hr,ho,ha⟩ := mem_nhds_iff.mp hs
  obtain ⟨t,ht,rfl⟩ := isOpen_induced_iff.mp ho
  change Good t at ht
  obtain ⟨n,hn⟩ := (ht.2.2 ha).2.exists
  let B : closure V := ⟨b n,subset_closure (show b n ∈ V from Or.inr ⟨n,rfl⟩)⟩
  have hb : B ∈ s := hr (ht.2.1 n hn).1
  let L : Set X := {a | a = c n ∨ a = b n ∨ a = q}
  let R : Set X := {a | a ≠ x ∧ a ≠ b n ∧ a ≠ c n}
  have hl : IsOpen L := by
    change Good L
    simp [Good,L]
  have hr' : IsOpen R := by
    change Good R
    simp [Good,R]
    exact ⟨n+1,by omega⟩
  have hn' : q ∉ closure V := by
    intro e
    have ao : IsOpen ({q} : Set X) := by
      change Good _
      simp [Good]
    obtain ⟨z,hz,hv⟩ := mem_closure_iff.mp e _ ao rfl
    obtain rfl : z = q := hz
    simp [V] at hv
  have conn : IsPreconnected s := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have bad : P.val ∈ L := by
    apply conn.subset_left_of_subset_union (hl.preimage continuous_subtype_val)
      (hr'.preimage continuous_subtype_val) _ _ ⟨B,hb,Or.inr (Or.inl rfl)⟩ (mem_of_mem_nhds hs)
    · rw [Set.disjoint_left]
      intro z hz hzr
      rcases hz with h1 | h2 | h3
      · exact hzr.2.2 h1
      · exact hzr.2.1 h2
      · exact hn' (h3 ▸ z.property)
    · intro z hz
      have ne : z.val ≠ x := hsub hz
      change (_ ∨ _ ∨ _) ∨ _ ∧ _ ∧ _
      tauto
  simp [P,L] at bad

end OMA.Aux_mo_37380

open OMA.Aux_mo_37380

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_37380.main) := by
  intro h
  obtain ⟨s,hx,hs,ho,_,hc⟩ := h X X.x V (vo.mem_nhds (Or.inl rfl))
  have eq : s = V := by
    apply Set.Subset.antisymm hs
    rintro z (rfl | ⟨n,rfl⟩)
    · exact hx
    · exact (show Good s from ho).1 hx n
  subst s
  exact impossible hc
