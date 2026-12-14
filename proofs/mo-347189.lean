import OMAStatements.S_mo_347189
import Mathlib

-- Problem: mo-347189
-- Upstream: https://mathoverflow.net/questions/347189
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_347189
namespace OMA.Aux_mo_347189

variable {L M : Type} [AddCommGroup L] [Module ℚ L] [AddCommGroup M] [Module ℚ M]
  {d s : L →ₗ[ℚ] L} {b : L →ₗ[ℚ] L →ₗ[ℚ] L}
  {e t : M →ₗ[ℚ] M} {c : M →ₗ[ℚ] M →ₗ[ℚ] M}

lemma closed (h : IsDGLA d s b) (x y : d.ker) : b x y ∈ d.ker := by
  simp [LinearMap.mem_ker, h.2.2.2, LinearMap.mem_ker.mp x.property,
    LinearMap.mem_ker.mp y.property]

noncomputable def bracket (h : IsDGLA d s b) :
    Homology d →ₗ[ℚ] Homology d →ₗ[ℚ] Homology d := by
  let B := d.range.comap d.ker.subtype
  let f : d.ker →ₗ[ℚ] d.ker →ₗ[ℚ] Homology d :=
    { toFun := fun x => B.mkQ.comp (((b x).comp d.ker.subtype).codRestrict d.ker (closed h x))
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro z
        change B.mkQ ⟨b (x.val + y.val) z, _⟩ = B.mkQ ⟨b x z, _⟩ + B.mkQ ⟨b y z, _⟩
        rw [← map_add]
        congr 1
        exact Subtype.ext (by simp)
      map_smul' := by
        intro a x
        apply LinearMap.ext
        intro z
        change B.mkQ ⟨b (a • x.val) z, _⟩ = a • B.mkQ ⟨b x z, _⟩
        rw [← map_smul]
        congr 1
        exact Subtype.ext (by simp) }
  refine f.liftQ₂ B B ?_ ?_
  · rintro x ⟨u, hu⟩
    change d u = x.val at hu
    apply LinearMap.ext
    intro y
    change Submodule.Quotient.mk (p := B) ⟨b x y, closed h x y⟩ = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨b u y, ?_⟩
    change d (b u y) = b x y
    simp [h.2.2.2, hu, LinearMap.mem_ker.mp y.property]
  · rintro y ⟨u, hu⟩
    change d u = y.val at hu
    apply LinearMap.ext
    intro x
    change Submodule.Quotient.mk (p := B) ⟨b x y, closed h x y⟩ = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨b (s x) u, ?_⟩
    change d (b (s x) u) = b x y
    have hs : d (s x) = 0 := by
      simpa [LinearMap.mem_ker.mp x.property] using (h.2.2.1 x).symm
    simp [h.2.2.2, hu, hs, h.2.1]

lemma vanishes (h : IsDGLA d s b) :
    HomologyAbelian d b ↔ ∀ x y, bracket h x y = 0 := by
  constructor
  · intro ha x y
    induction x using Submodule.Quotient.induction_on
    induction y using Submodule.Quotient.induction_on
    rename_i u v
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (show (⟨b u v, closed h u v⟩ : d.ker) ∈ d.range.comap d.ker.subtype from
        ha u v u.property v.property)
  · intro ha x y hx hy
    let u : d.ker := ⟨x, hx⟩
    let v : d.ker := ⟨y, hy⟩
    have hh := ha (Submodule.Quotient.mk u) (Submodule.Quotient.mk v)
    change Submodule.Quotient.mk (p := d.range.comap d.ker.subtype) ⟨b u v, closed h u v⟩ = 0 at hh
    rw [Submodule.Quotient.mk_eq_zero] at hh
    exact hh

lemma invariance (h : IsDGLA d s b) (g : IsDGLA e t c)
    (f : L →ₗ[ℚ] M) (hf : IsQuasiIso d b e c f) :
    HomologyAbelian d b ↔ HomologyAbelian e c := by
  obtain ⟨hm, hi, hs⟩ := hf
  let F := inducedHomology f hm.1
  have nat (x y) : F (bracket h x y) = bracket g (F x) (F y) := by
    induction x using Submodule.Quotient.induction_on
    induction y using Submodule.Quotient.induction_on
    rename_i u v
    apply congrArg (Submodule.Quotient.mk (p := e.range.comap e.ker.subtype))
    exact Subtype.ext (hm.2 u v)
  rw [vanishes h, vanishes g]
  constructor
  · intro ha x y
    obtain ⟨u, rfl⟩ := hs x
    obtain ⟨v, rfl⟩ := hs y
    rw [← nat, ha, map_zero]
  · intro ha x y
    apply hi
    rw [nat, ha, map_zero]

lemma step (h : IsDGLA d s b) (g : IsDGLA e t c) (q : QuasiIsoStep d b e c) :
    HomologyAbelian d b ↔ HomologyAbelian e c := by
  rcases q with ⟨f, hf⟩ | ⟨f, hf⟩
  · exact invariance h g f hf
  · exact (invariance g h f hf).symm

lemma zig (h : IsDGLA d s b) (z : ZigZagAbelian d b) : HomologyAbelian d b := by
  obtain ⟨k, V, A, P, D, S, B, H, q, r, _, hb⟩ := z
  let : ∀ i, AddCommGroup (V i) := A
  let : ∀ i, Module ℚ (V i) := P
  have aux (i : Fin (k+1)) : HomologyAbelian d b ↔ HomologyAbelian (D i) (B i) := by
    induction i using Fin.induction with
    | zero => exact step h (H 0) q
    | succ i ih => exact ih.trans (step (H _) (H _) (r i))
  apply (aux (Fin.last k)).mpr
  rw [hb]
  intro x y _ _
  simp

lemma direct (M : Type) [AddCommGroup M] [Module ℚ M]
    (q : QuasiIsoStep d b (0 : M →ₗ[ℚ] M) 0) : ZigZagAbelian d b := by
  refine ⟨0, fun _ => M, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => 0, fun _ => LinearMap.id, fun _ => 0, ?_, q, ?_, rfl, rfl⟩
  · intro i
    simp [IsDGLA]
  · intro i
    exact Fin.elim0 i

lemma trivialDiff (h : IsDGLA 0 s b) : ZigZagAbelian 0 b ↔ b = 0 := by
  constructor
  · intro z
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    obtain ⟨u, hu⟩ := zig h z x y rfl rfl
    exact hu.symm
  · rintro rfl
    apply direct L
    refine Or.inl ⟨LinearMap.id, ⟨fun _ => rfl, fun _ _ => rfl⟩, ?_⟩
    have he : inducedHomology (d₁ := (0 : L →ₗ[ℚ] L)) (d₂ := 0)
        LinearMap.id (fun _ => rfl) = LinearMap.id := by
      apply LinearMap.ext
      intro x
      induction x using Submodule.Quotient.induction_on
      rfl
    rw [he]
    exact Function.bijective_id

variable (G : Type) [LieRing G] [LieAlgebra ℚ G]

lemma loops : IsDGLA 0 (posLoopParity G) (posLoopBracket G) ∧
    (ZigZagAbelian 0 (posLoopBracket G) ↔ ∀ x y : G, ⁅x, y⁆ = 0) := by
  have hp : (posLoopParity G).comp (posLoopParity G) = LinearMap.id := by
    ext a x
    simp [posLoopParity, smul_smul, ← mul_pow]
  have h : IsDGLA 0 (posLoopParity G) (posLoopBracket G) := by
    refine ⟨fun _ => rfl, fun x => DFunLike.congr_fun hp x, ?_, ?_⟩ <;> simp
  refine ⟨h, (trivialDiff h).trans ?_⟩
  constructor
  · intro hb x y
    have hh := DFunLike.congr_fun (DFunLike.congr_fun hb (Finsupp.single 0 x))
      (Finsupp.single 0 y)
    simpa [posLoopBracket] using hh
  · intro ha
    ext a x b y
    simp [posLoopBracket, ha]

lemma acyclic : Subsingleton (Homology (coneDiff G)) := by
  have hz (x : Homology (coneDiff G)) : x = 0 := by
    induction x using Submodule.Quotient.induction_on
    rename_i u
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨(0, u.val.1), ?_⟩
    exact Prod.ext rfl (congrArg Prod.fst (LinearMap.mem_ker.mp u.property)).symm
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

lemma contract (hd : Subsingleton (Homology d)) : ZigZagAbelian d b := by
  apply direct (Fin 0 → ℚ)
  refine Or.inl ⟨0, ⟨?_, ?_⟩, ?_⟩
  · simp
  · simp
  · exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

end OMA.Aux_mo_347189
open OMA.Aux_mo_347189 LieAlgebra.SpecialLinear

theorem OMA.solution : type_of% @OMA.S_mo_347189.main := by
  have hn : ¬ (∀ x y : sl (Fin 2) ℚ, ⁅x, y⁆ = 0) := by
    intro h
    exact sl_non_abelian (Fin 2) ℚ (by simp) ⟨h⟩
  refine ⟨⟨?_, fun _ _ _ _ _ _ => zig⟩, ⟨fun _ _ _ _ _ => trivialDiff, loops, ?_⟩,
    ?_, ?_, ?_⟩
  · intro L _ _ d s b h
    exact ⟨bracket h, fun _ _ => rfl⟩
  · exact fun hz => hn ((loops _).2.mp hz)
  · intro G _ _
    refine ⟨?_, acyclic G, contract (acyclic G)⟩
    simp [IsDGLA, coneDiff, coneParity, coneBracket, neg_lie, add_comm]
    intro x y
    rw [← lie_skew y x, add_neg_cancel]
  · intro hb
    apply hn
    intro x y
    have he := DFunLike.congr_fun (DFunLike.congr_fun hb (x, 0)) (y, 0)
    exact congrArg Prod.fst he
  · intro G _ _
    constructor
    · intro h x y
      exact (Module.forall_dual_apply_eq_zero_iff ℚ _).mp fun f => neg_eq_zero.mp (h f x y)
    · intro h
      simp [h]
