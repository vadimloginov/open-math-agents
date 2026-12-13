import OMAStatements.S_mo_253150
import Mathlib

-- Problem: mo-253150
-- Upstream: https://mathoverflow.net/questions/253150
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_253150
open OMA.S_mo_253150
open scoped commutatorElement

structure Maps (G : Type) [Group G] [TopologicalSpace G] : Prop where
  l : ∀ a : G, Continuous (fun x : G => a * x)
  r : ∀ a : G, Continuous (fun x : G => x * a)
  i : Continuous (Inv.inv : G → G)
  c : ∀ a : G, Continuous (fun y : G => a * y * a⁻¹ * y⁻¹)
  d : ∀ a : G, Continuous (fun x : G => x * a * x⁻¹ * a⁻¹)

variable {G : Type} [Group G] [TopologicalSpace G]

omit [Group G] in
lemma twice {s t : Set G} (f : G → G → G)
    (l : ∀ x, Continuous (f x)) (r : ∀ y, Continuous (fun x => f x y))
    (h : ∀ x ∈ s, ∀ y ∈ s, f x y ∈ t) :
    ∀ x ∈ closure s, ∀ y ∈ closure s, f x y ∈ closure t := by
  intro x hx y hy
  exact closure_minimal (s := s) (t := (fun z => f z y) ⁻¹' closure t)
    (fun z hz => (l z).closure_preimage_subset t (closure_mono (h z hz) hy))
    (isClosed_closure.preimage (r y)) hx

def cl (m : Maps G) (H : Subgroup G) : Subgroup G where
  carrier := closure (H : Set G)
  one_mem' := subset_closure H.one_mem
  mul_mem' := fun {x y} hx hy => twice (s := (H : Set G)) (t := (H : Set G))
    (· * ·) m.l m.r (fun _ ha _ hb => H.mul_mem ha hb) x hx y hy
  inv_mem' := fun hx => m.i.closure_preimage_subset (H : Set G)
    (closure_mono (fun _ ha => H.inv_mem ha) hx)

variable [T1Space G]

lemma solv (m : Maps G) (H : Subgroup G) (h : Group.IsSolvable H) :
    Group.IsSolvable (cl m H) := by
  let K := cl m H
  have aux (n : ℕ) : (derivedSeries K n).map K.subtype ≤
      cl m ((derivedSeries H n).map H.subtype) := by
    induction n with
    | zero =>
      have top (L : Subgroup G) : Subgroup.map L.subtype ⊤ = L := by
        ext x
        exact ⟨by rintro ⟨y, _, rfl⟩; exact y.property, fun hx => ⟨⟨x,hx⟩, trivial, rfl⟩⟩
      rw [derivedSeries_zero, derivedSeries_zero, top, top]
    | succ n ih =>
      rw [derivedSeries_succ, derivedSeries_succ, Subgroup.map_commutator,
        Subgroup.map_commutator, Subgroup.commutator_le]
      let D := (derivedSeries H n).map H.subtype
      exact fun x hx y hy => twice (s := (D : Set G)) (t := (↑⁅D,D⁆ : Set G))
        (fun a b => ⁅a,b⁆) m.c m.d
        (fun _ ha _ hb => Subgroup.commutator_mem_commutator ha hb) x (ih hx) y (ih hy)
  obtain ⟨n, hn⟩ := h.solvable
  refine ⟨n, (Subgroup.map_eq_bot_iff_of_injective _ K.subtype_injective).mp
    (eq_bot_iff.mpr ((aux n).trans ?_))⟩
  rw [hn, Subgroup.map_bot]
  change closure ({1} : Set G) ⊆ {1}
  exact closure_minimal (Set.Subset.refl _) isClosed_singleton

lemma maximal (m : Maps G) (B : Subgroup G) :
    IsMaximalConnectedSolvable B ↔ IsMaximalClosedConnectedSolvable B := by
  have le (H : Subgroup G) : H ≤ cl m H := subset_closure
  have closed (H : Subgroup G) : IsClosed (cl m H : Set G) := isClosed_closure
  constructor
  · rintro ⟨c,s,h⟩
    exact ⟨h _ (le B) c.closure (solv m B s) ▸ closed B, c,s,fun H l _ => h H l⟩
  · rintro ⟨_,c,s,h⟩
    refine ⟨c,s,fun H l a b => le_antisymm ?_ l⟩
    exact (le H).trans (h _ (l.trans (le H)) (closed H) a.closure (solv m H b)).le

omit [T1Space G] in
lemma restrictMaps (m : Maps G) (H : Subgroup G) : Maps H where
  l a := continuous_induced_rng.mpr ((m.l a.val).comp continuous_subtype_val)
  r a := continuous_induced_rng.mpr ((m.r a.val).comp continuous_subtype_val)
  i := continuous_induced_rng.mpr (m.i.comp continuous_subtype_val)
  c a := continuous_induced_rng.mpr ((m.c a.val).comp continuous_subtype_val)
  d a := continuous_induced_rng.mpr ((m.d a.val).comp continuous_subtype_val)

open MvPolynomial
variable {n : ℕ} {k : Type} [CommRing k]
abbrev MatGroup := Matrix.GeneralLinearGroup (Fin n) k
abbrev P := MvPolynomial (Bool × Fin n × Fin n) k

def Poly (f : MatGroup (n := n) (k := k) → MatGroup (n := n) (k := k)) : Prop :=
  ∃ q : (Bool × Fin n × Fin n) → P (n := n) (k := k),
    ∀ x i, eval (glCoords x) (q i) = glCoords (f x) i

variable {f g : MatGroup (n := n) (k := k) → MatGroup (n := n) (k := k)}

lemma Poly.mul (a : Poly f) (b : Poly g) : Poly (fun x => f x * g x) := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  refine ⟨fun (t,i,j) => if t then ∑ l, p (true,i,l) * q (true,l,j)
    else ∑ l, q (false,i,l) * p (false,l,j), ?_⟩
  rintro x ⟨t,i,j⟩
  cases t <;> simp only [Bool.false_eq_true, if_false, if_true, map_sum, map_mul, hp, hq]
  · exact Matrix.mul_apply.symm
  · exact Matrix.mul_apply.symm

lemma Poly.inv (a : Poly f) : Poly (fun x => (f x)⁻¹) := by
  obtain ⟨p,hp⟩ := a
  refine ⟨fun (t,i,j) => p (!t,i,j), ?_⟩
  rintro x ⟨t,i,j⟩
  rw [hp]
  cases t <;> rfl

lemma Poly.cont (a : Poly f) :
    let _ := glZariskiTopology n k
    Continuous f := by
  let _ := glZariskiTopology n k
  obtain ⟨q,hq⟩ := a
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨p,rfl⟩
  apply TopologicalSpace.GenerateOpen.basic
  refine ⟨eval₂ C q p, ?_⟩
  ext x
  have e : (eval (glCoords x)).comp C = RingHom.id k := by ext; simp
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, eval_eval₂, e, hq, eval₂_id]

lemma glMaps (n : ℕ) (k : Type) [CommRing k] :
    let _ := glZariskiTopology n k
    Maps (Matrix.GeneralLinearGroup (Fin n) k) := by
  let _ := glZariskiTopology n k
  have u : Poly (fun x : Matrix.GeneralLinearGroup (Fin n) k => x) :=
    ⟨X, fun _ _ => eval_X _⟩
  have v (a : Matrix.GeneralLinearGroup (Fin n) k) : Poly (fun _ => a) :=
    ⟨fun i => C (glCoords a i), fun _ _ => eval_C _⟩
  exact ⟨fun a => ((v a).mul u).cont, fun a => (u.mul (v a)).cont, u.inv.cont,
    fun a => ((((v a).mul u).mul (v a⁻¹)).mul u.inv).cont,
    fun a => (((u.mul (v a)).mul u.inv).mul (v a⁻¹)).cont⟩

lemma sep (n : ℕ) (k : Type) [CommRing k] :
    let _ := glZariskiTopology n k
    T1Space (Matrix.GeneralLinearGroup (Fin n) k) := by
  let _ := glZariskiTopology n k
  apply t1Space_iff_exists_open.mpr
  intro x y h
  have ne : ∃ i j, x.val i j ≠ y.val i j := by
    by_contra! e
    exact h (Units.ext (Matrix.ext e))
  obtain ⟨i,j,hij⟩ := ne
  let p : P (n := n) (k := k) := X (true,i,j) - C (y.val i j)
  refine ⟨{z | eval (glCoords z) p ≠ 0},
    TopologicalSpace.GenerateOpen.basic _ ⟨p,rfl⟩, ?_, ?_⟩ <;>
    simp [p, glCoords, sub_eq_zero, hij]

end OMA.Aux_mo_253150

open OMA.Aux_mo_253150 OMA.S_mo_253150

theorem OMA.solution : type_of% @OMA.S_mo_253150.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ _ _ l r i c d
    let m : Maps G := ⟨l,r,i,c,d⟩
    exact ⟨fun H => ⟨cl m H, rfl, fun a => a.closure, solv m H⟩, maximal m⟩
  · intro G _ _ _ _ B
    apply maximal
    constructor <;> intros <;> fun_prop
  · intro n k _
    let _ := glZariskiTopology n k
    have _ := sep n k
    exact ⟨sep n k, fun H _ => maximal (restrictMaps (glMaps n k) H)⟩
  · let _ : TopologicalSpace (Equiv.Perm (Fin 5)) := ⊤
    refine ⟨?_, ?_, ?_, closure_indiscrete ⟨1, Subgroup.one_mem _⟩, ?_⟩
    · constructor
    · rw [Subgroup.coe_bot]
      exact isConnected_singleton
    · exact Group.isSolvable_of_comm (fun _ _ => Subsingleton.elim _ _)
    · intro h
      exact Equiv.Perm.not_isSolvable_fin_5
        (Group.isSolvable_of_surjective (f := (⊤ : Subgroup (Equiv.Perm (Fin 5))).subtype)
          (fun x => ⟨⟨x, trivial⟩, rfl⟩))
