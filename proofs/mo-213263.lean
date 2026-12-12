import OMAStatements.S_mo_213263
import Mathlib

-- Problem: mo-213263
-- Upstream: https://mathoverflow.net/questions/213263
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_213263

namespace OMA.Aux_mo_213263

variable {d : ℕ}

def entry (d i j : ℕ) : Option (CyclicFacet d) :=
  if h : i + 1 < j ∧ j + 1 < d + 2 then some ⟨i,j,h.1,h.2⟩ else none

lemma coords {i j : ℕ} {f : CyclicFacet d} (h : entry d i j = some f) :
    f.i = i ∧ f.j = j := by
  unfold entry at h
  split at h <;> simp at h
  subst f
  exact ⟨rfl,rfl⟩

lemma nd (d : ℕ) : (allFacets d).Nodup := by
  change List.Pairwise (· ≠ ·) ((List.range (d+2)).flatMap fun i =>
    (List.range (d+2)).filterMap (entry d i))
  refine List.pairwise_flatMap.mpr ⟨?_, List.pairwise_lt_range.imp ?_⟩
  · intro i _
    apply List.Pairwise.filterMap _ _ List.pairwise_lt_range
    rintro a b hab f hf _ hg rfl
    exact hab.ne ((coords hf).2.symm.trans (coords hg).2)
  · rintro i k hik f hf _ hg rfl
    obtain ⟨_,_,ha⟩ := List.mem_filterMap.mp hf
    obtain ⟨_,_,hb⟩ := List.mem_filterMap.mp hg
    exact hik.ne ((coords ha).1.symm.trans (coords hb).1)

lemma mem (f : CyclicFacet d) : f ∈ allFacets d := by
  have := f.hij
  have := f.hj
  refine List.mem_flatMap.mpr ⟨f.i,List.mem_range.mpr (by omega),
    List.mem_filterMap.mpr ⟨f.j,List.mem_range.mpr (by omega),?_⟩⟩
  exact dif_pos ⟨f.hij,f.hj⟩

lemma row (d i n : ℕ) :
    ((List.range n).filterMap (entry d i)).length = min n (d+1) - (i+2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append, List.length_append, ih]
    by_cases h : i + 1 < n ∧ n + 1 < d + 2 <;> simp only [List.filterMap_cons,entry,h,List.filterMap_nil] <;> simp <;> omega

lemma size (d : ℕ) : (allFacets d).length = d * (d-1) / 2 := by
  change ((List.range (d+2)).flatMap fun i =>
    (List.range (d+2)).filterMap (entry d i)).length = _
  rw [List.length_flatMap]
  simp only [row, min_eq_right (show d+1 ≤ d+2 by omega)]
  let s := fun n => ((List.range n).map fun i => d+1-(i+2)).sum
  have step (n : ℕ) : s (n+1) = s n + (d+1-(n+2)) := by
    simp [s,List.range_succ]
  have aux (n : ℕ) (hn : n ≤ d) : 2*s n + n*(n+1) = 2*n*d := by
    induction n with
    | zero => simp [s]
    | succ n ih =>
      rw [step]
      have he : d+1-(n+2) + (n+1) = d := by omega
      nlinarith [ih (by omega)]
  change s (d+2) = _
  rw [step, step]
  have he : d*(d-1) + d = d*d := by
    cases d <;> simp
    ring
  have h := aux d le_rfl
  ring_nf at h he
  omega

abbrev Flag (d : ℕ) := CyclicFacet d × Fin 4

def flags (f : CyclicFacet d) : List (Flag d) :=
  [(f,0),(f,1),(f,2),(f,3)]

def tri (p : Flag d) := faceOf p.1 p.2
def hits (t : Tri2 d) :=
  ((allFacets d).flatMap flags).filter fun p => decide (tri p = t)

lemma clean (t : Tri2 d) : (hits t).Nodup := by
  apply List.Nodup.filter
  apply List.pairwise_flatMap.mpr
  constructor
  · intro f _
    simp [flags]
  · apply (nd d).imp
    rintro f g h p hp _ hq rfl
    have fst (a : CyclicFacet d) (b : Flag d) (hb : b ∈ flags a) : b.1 = a := by
      simp only [flags,List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl|rfl|rfl <;> rfl
    exact h ((fst f p hp).symm.trans (fst g p hq))

lemma hit {p : Flag d} {t : Tri2 d} : p ∈ hits t ↔ tri p = t := by
  have hm : p ∈ flags p.1 := by
    obtain ⟨f,k⟩ := p
    fin_cases k <;> simp [flags]
  exact List.mem_filter.trans (by simp [show p ∈ (allFacets d).flatMap flags from
    List.mem_flatMap.mpr ⟨_,mem _,hm⟩])

lemma count (t : Tri2 d) : incidenceCount d t = (hits t).length := by
  let proj := fun p : Flag d => (tri p,faceSign p.2)
  have he (f : CyclicFacet d) : signedFaces f = (flags f).map proj := rfl
  simp only [incidenceCount,he,List.filter_map,hits,List.filter_flatMap,
    List.length_flatMap,List.length_map]
  rfl

lemma fold (l : List ℤ) : l.foldl (· + ·) 0 = l.sum := by
  have aux (a : ℤ) : l.foldl (· + ·) a = a + l.sum := by
    induction l generalizing a <;> simp_all [add_assoc]
  simpa using aux 0

def wt (c : CyclicFacet d → ℤ) (p : Flag d) := faceSign p.2 * c p.1

lemma bd (t : Tri2 d) (c : CyclicFacet d → ℤ) :
    boundary3 d c t = ((hits t).map (wt c)).sum := by
  let val := fun p : Flag d => if tri p = t then wt c p else 0
  have he (f : CyclicFacet d) :
      ((signedFaces f).map fun p => if p.1 = t then p.2 * c f else 0) =
      (flags f).map val := rfl
  simp only [boundary3,fold,he,hits,← List.map_flatMap]
  generalize (allFacets d).flatMap flags = l
  induction l with
  | nil => rfl
  | cons p l ih =>
    by_cases h : tri p = t <;> simp [val,h] at ih ⊢ <;> exact ih

lemma opposite {p q : Flag d} (hne : p ≠ q) (he : tri p = tri q) :
    faceSign p.2 + faceSign q.2 = 0 := by
  obtain ⟨⟨i,j,hij,hj⟩,k⟩ := p
  obtain ⟨⟨a,b,hab,hb⟩,l⟩ := q
  fin_cases k <;> fin_cases l <;>
    simp [tri,faceOf,faceSign] at he hne ⊢ <;> omega

lemma unitSign (k : Fin 4) : faceSign k ≠ 0 := by
  fin_cases k <;> decide

lemma bound (t : Tri2 d) : incidenceCount d t ≤ 2 := by
  rw [count]
  have hn := clean t
  match hl : hits t with
  | [] | [_] | [_,_] => simp
  | p::q::r::l =>
    rw [hl] at hn
    simp only [List.nodup_cons,List.mem_cons,not_or] at hn
    have hp : tri p = t := hit.mp (by rw [hl]; simp)
    have hq : tri q = t := hit.mp (by rw [hl]; simp)
    have hr : tri r = t := hit.mp (by rw [hl]; simp)
    have := opposite hn.1.1 (hp.trans hq.symm)
    have := opposite hn.1.2.1 (hp.trans hr.symm)
    have := opposite hn.2.1.1 (hq.trans hr.symm)
    have := unitSign p.2
    exfalso
    omega

lemma cycle (m : ℤ) : IsRel3Cycle d (fun _ => m) := by
  intro t ht
  have hb := bound t
  rw [count] at ht hb
  rw [bd]
  have hn := clean t
  match hl : hits t with
  | [] | [_] | _::_::_::_ => rw [hl] at ht hb; simp at ht hb
  | [p,q] =>
    rw [hl] at hn
    simp at hn
    have hp : tri p = t := hit.mp (by rw [hl]; simp)
    have hq : tri q = t := hit.mp (by rw [hl]; simp)
    simp [wt,← add_mul,opposite hn (hp.trans hq.symm)]

lemma adjacent {c : CyclicFacet d → ℤ} (hc : IsRel3Cycle d c)
    (p q : Flag d) (hp : faceSign p.2 = 1) (hq : faceSign q.2 = -1)
    (he : tri p = tri q) : c p.1 = c q.1 := by
  let t := tri q
  have ha : p ∈ hits t := hit.mpr he
  have hb : q ∈ hits t := hit.mpr rfl
  have hn : p ≠ q := by rintro rfl; omega
  have hu := bound t
  rw [count] at hu
  have hz := hc t
  rw [count,bd] at hz
  generalize hits t = l at ha hb hu hz
  match l with
  | [] => contradiction
  | [a] => simp at ha hb; exact (hn (ha.trans hb.symm)).elim
  | [a,b] =>
    specialize hz (by simp)
    simp at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> try contradiction
    all_goals simp [wt,hp,hq] at hz; omega
  | _::_::_::_ => simp at hu

def base (hd : 2 ≤ d) : CyclicFacet d := ⟨0,2,by decide,by omega⟩

lemma constant (hd : 2 ≤ d) {c : CyclicFacet d → ℤ} (hc : IsRel3Cycle d c)
    (f : CyclicFacet d) : c f = c (base hd) := by
  obtain ⟨i,j,hij,hj⟩ := f
  induction i with
  | succ i ih =>
    let g : CyclicFacet d := ⟨i,j,by omega,hj⟩
    exact (adjacent hc (g,0) (⟨i+1,j,hij,hj⟩,1) rfl rfl rfl).symm.trans (ih (by omega))
  | zero =>
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h : j = 1
      · subst j
        rfl
      let g : CyclicFacet d := ⟨0,j,by omega,by omega⟩
      exact (adjacent hc (g,2) (⟨0,j+1,hij,hj⟩,3) rfl rfl rfl).symm.trans
        (ih (by omega) (by omega))

lemma positive (t : ℕ → ℤ) (ht : StrictMono t) (k i : ℕ)
    (h : k ≠ i) (h' : k ≠ i+1) :
    0 < (t k - t i) * (t k - t (i+1)) := by
  rcases lt_or_gt_of_ne h with ha|ha
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (ht ha)) (sub_neg.mpr (ht (by omega)))
  · exact mul_pos (sub_pos.mpr (ht ha)) (sub_pos.mpr (ht (by omega)))

end OMA.Aux_mo_213263

open OMA.Aux_mo_213263

theorem OMA.solution : type_of% @OMA.S_mo_213263.main := by
  intro d hd
  refine ⟨⟨nd d,mem,size d⟩,?_,bound,fun _ => 1,cycle 1,?_,?_⟩
  · intro t h f k _
    have ht : StrictMono t := fun _ _ hab => h _ _ hab
    constructor
    · simp [momentHyperplaneVal,mul_eq_zero,sub_eq_zero,ht.injective.eq_iff,or_assoc]
    · intro a b e g
      unfold momentHyperplaneVal
      rw [mul_assoc _ (t k - t f.j)]
      exact mul_pos (positive t ht k f.i a b) (positive t ht k f.j e g)
  · intro c
    simp only [mul_one]
    constructor
    · intro hc
      exact ⟨c (base hd),constant hd hc,fun _ hm => (hm (base hd)).symm⟩
    · rintro ⟨m,hm,_⟩
      rw [show c = fun _ => m from funext hm]
      exact cycle m
  · rw [pinchDegree,fold,List.map_const',List.sum_replicate,size]
    simp
