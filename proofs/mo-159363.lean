import OMAStatements.S_mo_159363
import Mathlib

-- Problem: mo-159363
-- Upstream: https://mathoverflow.net/questions/159363
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_159363
open OMA.S_mo_159363
variable (K : Type) [Field K] {n : ℕ}

abbrev L (i : Fin n) := upperTri K n ⧸ diagIdeal K n i
def u (i : Fin n) : L K i := Submodule.Quotient.mk (1 : upperTri K n)

lemma diag (i : Fin n) (a : upperTri K n) :
    (Submodule.Quotient.mk a : L K i) = a.val i i • u K i := by
  change _ = Submodule.Quotient.mk (a.val i i • (1 : upperTri K n))
  apply (Submodule.Quotient.eq _).mpr
  change a.val i i - a.val i i * (1 : Matrix (Fin n) (Fin n) K) i i = 0
  simp

lemma nz (i : Fin n) : u K i ≠ 0 := by
  intro h
  have hh := (Submodule.Quotient.mk_eq_zero (diagIdeal K n i)).mp h
  change (1 : Matrix (Fin n) (Fin n) K) i i = 0 at hh
  simp at hh

lemma gen (i : Fin n) (x : L K i) : ∃ c : K, c • u K i = x := by
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective (diagIdeal K n i) x
  exact ⟨_, (diag K i a).symm⟩

noncomputable def coord (i : Fin n) : K ≃ₗ[K] L K i :=
  LinearEquiv.ofBijective ((LinearMap.id : K →ₗ[K] K).smulRight (u K i))
    ⟨by
      intro a b h
      change a • u K i = b • u K i at h
      exact smul_left_injective K (nz K i) h, gen K i⟩

lemma simple (i : Fin n) : IsSimpleMod (upperTri K n) (L K i) := by
  refine ⟨⟨u K i, 0, nz K i⟩, fun U => ?_⟩
  by_cases h : U = ⊥
  · exact Or.inl h
  right
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨c,rfl⟩ := gen K i x
  have hc : c ≠ 0 := by intro e; simp [e] at hne
  apply top_unique
  intro y _
  obtain ⟨d,rfl⟩ := gen K i y
  have hm := U.smul_mem (algebraMap K (upperTri K n) (d / c)) hx
  rwa [IsScalarTower.algebraMap_smul, smul_smul, div_mul_cancel₀ _ hc] at hm

def unitMat (i j : Fin n) (h : i ≤ j) : upperTri K n :=
  ⟨Matrix.single i j 1, by
    intro a b hab
    simp only [Matrix.single_apply]
    split
    · grind
    · rfl⟩

local instance ls (i : Fin n) : SMul (upperTri K n) (L K i) :=
  (inferInstance : Module (upperTri K n) (L K i)).toSMul

local instance lc (i : Fin n) : SMulCommClass (upperTri K n) K (L K i) := by
  constructor
  intro a c x
  obtain ⟨m,rfl⟩ := Submodule.Quotient.mk_surjective (diagIdeal K n i) x
  change Submodule.Quotient.mk (a * (c • m)) = Submodule.Quotient.mk (c • (a * m))
  rw [mul_smul_comm]
lemma act (i : Fin n) (a : upperTri K n) (x : L K i) :
    (a • x : L K i) = a.val i i • x := by
  obtain ⟨c,rfl⟩ := gen K i x
  rw [smul_comm a c, show a • u K i = a.val i i • u K i from by
    change Submodule.Quotient.mk (a * 1) = _
    rw [mul_one, diag], smul_comm]

variable (hn : 0 < n)
def last : Fin n := ⟨n-1, Nat.sub_lt hn Nat.one_pos⟩
lemma maximal (k : Fin n) : k ≤ last hn := by change k.val ≤ n-1; omega
abbrev I (k : Fin n) := upperTri K n ⧸ colIdeal K hn k
abbrev T := ∀ k : Fin n, I K hn k
local instance tm : Module (upperTri K n) (T K hn) := inferInstance
local instance ts : SMul (upperTri K n) (T K hn) := (inferInstance : Module (upperTri K n) (T K hn)).toSMul
def v (k : Fin n) : T K hn := Pi.single k (Submodule.Quotient.mk (1 : upperTri K n))

lemma extT (i : Fin n) (f g : T K hn →ₗ[upperTri K n] L K i)
    (h : ∀ k, f (v K hn k) = g (v K hn k)) : f = g := by
  apply LinearMap.ext
  intro x
  rw [← Finset.univ_sum_single x]
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  obtain ⟨a,ha⟩ := Submodule.Quotient.mk_surjective (colIdeal K hn k) (x k)
  have he : x k = a • (Submodule.Quotient.mk (1 : upperTri K n) : I K hn k) := by
    change _ = Submodule.Quotient.mk (a * 1)
    rw [mul_one, ha]
  rw [he, Pi.single_smul (f := I K hn) k a, map_smul, map_smul]
  exact congrArg (fun z : L K i => a • z) (h k)

noncomputable def p (k : Fin n) : T K hn →ₗ[upperTri K n] L K (last hn) :=
  ((colIdeal K hn k).mapQ (diagIdeal K n (last hn)) LinearMap.id
    (fun _ h => h _ (maximal hn k))).comp (LinearMap.proj k)

lemma pv (k : Fin n) : p K hn k (v K hn k) = u K (last hn) := by
  unfold p v
  rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same]
  rfl

noncomputable def ev :
    (T K hn →ₗ[upperTri K n] L K (last hn)) →ₗ[K] (Fin n → K) where
  toFun f k := (coord K (last hn)).symm (f (v K hn k))
  map_add' f g := by ext; simp
  map_smul' c f := by ext; simp

local instance lm (i : Fin n) : Module K (T K hn →ₗ[upperTri K n] L K i) := inferInstance

lemma onto {V : Type} [AddCommGroup V] [Module K V] (f : V →ₗ[K] (Fin n → K))
    (w : Fin n → V) (hw : ∀ i j, f (w i) j = if i = j then 1 else 0) : Function.Surjective f := by
  intro c
  refine ⟨∑ i, c i • w i, ?_⟩
  ext j
  simp [map_sum, Finset.sum_apply, hw]

lemma rankT : Module.finrank K (T K hn →ₗ[upperTri K n] L K (last hn)) = n := by
  have hb : Function.Bijective (ev K hn) := by
    constructor
    · intro f g h
      exact extT K hn _ f g fun k => (coord K (last hn)).symm.injective (congrFun h k)
    apply onto K _ (p K hn)
    intro i j
    change (coord K (last hn)).symm (p K hn i (v K hn j)) = _
    by_cases h : i = j
    · subst j
      rw [pv, if_pos rfl, LinearEquiv.symm_apply_eq]
      change _ = (1 : K) • u K (last hn)
      rw [one_smul]
    · rw [if_neg h, LinearEquiv.symm_apply_eq]
      change _ = (0 : K) • u K (last hn)
      rw [zero_smul]
      unfold p v
      rw [LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne h, LinearMap.map_zero]
  rw [(LinearEquiv.ofBijective _ hb).finrank_eq, Module.finrank_pi, Fintype.card_fin]

lemma kill (i : Fin n) (hi : i.val + 1 < n) :
    Subsingleton (T K hn →ₗ[upperTri K n] L K i) := by
  let a := unitMat K i i le_rfl
  have ne : i ≠ last hn := by intro e; have h : i.val = n-1 := congrArg Fin.val e; omega
  have hv (k : Fin n) : a • v K hn k = 0 := by
    unfold v
    rw [← Pi.single_smul (f := I K hn) k a]
    have hz : (a • (Submodule.Quotient.mk (1 : upperTri K n) : I K hn k) : I K hn k) = 0 := by
      change Submodule.Quotient.mk (a * 1) = _
      rw [mul_one, Submodule.Quotient.mk_eq_zero]
      intro r _
      change Matrix.single i i (1 : K) r (last hn) = 0
      simp [ne]
    rw [hz, Pi.single_zero]
  have hf (f : T K hn →ₗ[upperTri K n] L K i) (k : Fin n) : f (v K hn k) = 0 := by
    have e := f.map_smul a (v K hn k)
    rw [hv, map_zero, act] at e
    simpa [a, unitMat] using e.symm
  exact ⟨fun f g => extT K hn i f g fun k => (hf f k).trans (hf g k).symm⟩

lemma invariant {A M N : Type} [Ring A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [Module K N] [SMulCommClass A K N]
    (a : A) (f g : M →ₗ[A] N) (x y : M)
    (hf : ∀ z, a • z = 0 → f z = 0) (hx : f x ≠ 0)
    (hy : a • y = 0) (hg : g y ≠ 0) :
    ∃ W : Submodule K (M →ₗ[A] N), W ≠ ⊥ ∧ W ≠ ⊤ ∧
      ∀ (b : M →ₗ[A] M), ∀ l ∈ W, l.comp b ∈ W := by
  let W : Submodule K (M →ₗ[A] N) :=
    { carrier := {l | ∀ z, a • z = 0 → l z = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {l m} hl hm z h => by simp [hl z h, hm z h]
      smul_mem' := fun c l hl z h => by simp [hl z h] }
  refine ⟨W, ?_, ?_, fun b l hl z h => hl (b z) (by rw [← map_smul, h, map_zero])⟩
  · intro e
    have hm : f ∈ W := hf
    rw [e, Submodule.mem_bot] at hm
    exact hx (by rw [hm]; rfl)
  · intro e
    have hm : g ∈ W := by rw [e]; trivial
    exact hg (hm y hy)

lemma witness (b : Fin n) (hb : b < last hn) :
    ∃ W : Submodule K (T K hn →ₗ[upperTri K n] L K (last hn)), W ≠ ⊥ ∧ W ≠ ⊤ ∧
      ∀ (g : T K hn →ₗ[upperTri K n] T K hn), ∀ f ∈ W, f.comp g ∈ W := by
  let t := last hn
  let a := unitMat K b t hb.le
  apply invariant K a (p K hn b) (p K hn t) (v K hn b) (v K hn t)
  · intro z hz
    have e : a • z b = (0 : I K hn b) := congrFun hz b
    obtain ⟨m,hm⟩ := Submodule.Quotient.mk_surjective (colIdeal K hn b) (z b)
    rw [← hm] at e
    change (Submodule.Quotient.mk (a * m) : I K hn b) = 0 at e
    rw [Submodule.Quotient.mk_eq_zero] at e
    have hh := e b le_rfl
    change (Matrix.single b t (1 : K) * m.val) b t = 0 at hh
    unfold p
    rw [LinearMap.comp_apply, LinearMap.proj_apply, ← hm]
    change (Submodule.Quotient.mk m : L K t) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    change m.val t t = 0
    simpa [Matrix.mul_apply, Matrix.single_apply] using hh
  · rw [pv]; exact nz K _
  · unfold v
    rw [← Pi.single_smul (f := I K hn) t a]
    have hz : (a • (Submodule.Quotient.mk (1 : upperTri K n) : I K hn t) : I K hn t) = 0 := by
      change Submodule.Quotient.mk (a * 1) = _
      rw [mul_one, Submodule.Quotient.mk_eq_zero]
      intro r hr
      have ne : b ≠ r := (lt_of_lt_of_le hb hr).ne
      change Matrix.single b t (1 : K) r t = 0
      simp [ne]
    rw [hz, Pi.single_zero]
  · rw [pv]; exact nz K _

lemma distinct (i j : Fin n) (h : i ≠ j) :
    ¬ Nonempty (L K i ≃ₗ[upperTri K n] L K j) := by
  rintro ⟨e⟩
  let a := unitMat K i i le_rfl
  have he := e.map_smul a (u K i)
  rw [act, act] at he
  have ha : a.val i i = 1 := by simp [a, unitMat]
  have hb : a.val j j = 0 := by simp [a, unitMat, h]
  rw [ha, hb, one_smul, zero_smul] at he
  exact nz K i (e.injective (he.trans e.toLinearMap.map_zero.symm))

lemma rankL (i : Fin n) :
    Module.finrank K (upperTri K n →ₗ[upperTri K n] L K i) = 1 := by
  rw [(LinearMap.ringLmapEquivSelf (upperTri K n) K (L K i)).finrank_eq,
    ← (coord K i).finrank_eq, Module.finrank_self]

end OMA.Aux_mo_159363

open OMA.Aux_mo_159363

theorem OMA.solution : type_of% @OMA.S_mo_159363.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A T L _ _ _ _ _ h
    let _ := h.1
    constructor
    · intro ht
      obtain ⟨f,hf⟩ := exists_ne (0 : T →ₗ[A] L)
      exact ⟨f, LinearMap.range_eq_top.mp ((h.2 f.range).resolve_left
        (fun e => hf (LinearMap.range_eq_bot.mp e)))⟩
    · rintro ⟨f,hf⟩
      obtain ⟨x,hx⟩ := exists_ne (0 : L)
      obtain ⟨t,rfl⟩ := hf x
      exact ⟨f, 0, fun e => hx (LinearMap.congr_fun e t)⟩
  · intro A T M₁ M₂ M₃ _ _ _ _ _ _ _ _ _ ι π hi he
    refine ⟨fun f g h => LinearMap.ext fun x => hi (LinearMap.congr_fun h x), ?_⟩
    intro g
    constructor
    · intro h
      have hm (x : T) : g x ∈ ι.range := by
        rw [he]
        exact LinearMap.congr_fun h x
      let e := LinearEquiv.ofInjective ι hi
      refine ⟨e.symm.toLinearMap.comp (g.codRestrict _ hm), LinearMap.ext fun x => ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨g x, hm x⟩)
    · rintro ⟨f,rfl⟩
      apply LinearMap.ext
      intro x
      have h : ι (f x) ∈ π.ker := by rw [← he]; exact ⟨_,rfl⟩
      exact h
  · intro K _ n hn
    have hp : 0 < n := by omega
    exact ⟨simple K, distinct K, rankL K, kill K hp, rankT K hp,
      witness K hp ⟨0,hp⟩ (by change 0 < n - 1; omega)⟩
