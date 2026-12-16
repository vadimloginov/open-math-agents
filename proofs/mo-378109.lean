import OMAStatements.S_mo_378109
import Mathlib

-- Problem: mo-378109
-- Upstream: https://mathoverflow.net/questions/378109
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P378109
open OMA.S_mo_378109

theorem grp1 {G : Type} [AddCommGroup G] {u a d c b v : G} (h : u + (a + d) = (c + b) + v) :
    u + (a + -b) = (c + -d) + v := by
  have h2 : u = c + b + v - (a + d) := eq_sub_of_add_eq h
  subst h2; abel

theorem grp2 {G : Type} [AddCommGroup G] {u u' v v' a b p q r s : G}
    (h : u + a = (p + q) + u') (h' : v + b = (r + s) + v') :
    (u + -v) + (a + -b) = ((p + -r) + (q + -s)) + (u' + -v') := by
  have h2 : u = p + q + u' - a := eq_sub_of_add_eq h
  have h3 : v = r + s + v' - b := eq_sub_of_add_eq h'
  subst h2; subst h3; abel

theorem mgrp1 {G : Type} [CommGroup G] {u a d c b v : G} (h : u * (a * d) = (c * b) * v) :
    u * (a * b⁻¹) = (c * d⁻¹) * v := grp1 (G := Additive G) h

theorem mgrp2 {G : Type} [CommGroup G] {u u' v v' a b p q r s : G}
    (h : u * a = (p * q) * u') (h' : v * b = (r * s) * v') :
    (u * v⁻¹) * (a * b⁻¹) = ((p * r⁻¹) * (q * s⁻¹)) * (u' * v'⁻¹) :=
  grp2 (G := Additive G) h h'

theorem sch1 {R F E₀ E₁' E₀' : Type} [CommRing R] [AddCommGroup F] [Module R F]
    [AddCommGroup E₀] [Module R E₀] [AddCommGroup E₁'] [Module R E₁']
    [AddCommGroup E₀'] [Module R E₀']
    (p : E₀ →ₗ[R] F) (i' : E₁' →ₗ[R] E₀') (p' : E₀' →ₗ[R] F)
    (hi : Function.Injective i') (hex : LinearMap.range i' = LinearMap.ker p')
    (s : E₀ →ₗ[R] E₀') (hs : p'.comp s = p) :
    ∃ f : (E₀ × E₁') →ₗ[R] (E₀ × E₀'), Function.Injective f ∧
      ∀ z, z ∈ LinearMap.range f ↔ p z.1 = p' z.2 := by
  have hs' : ∀ x, p' (s x) = p x := fun x => LinearMap.congr_fun hs x
  have hi' : ∀ e, p' (i' e) = 0 := fun e => by
    have : i' e ∈ LinearMap.ker p' := hex ▸ LinearMap.mem_range_self i' e
    exact this
  refine ⟨(LinearMap.fst R E₀ E₁').prod
    (s.comp (LinearMap.fst R E₀ E₁') + i'.comp (LinearMap.snd R E₀ E₁')), ?_, ?_⟩
  · rintro ⟨x, e⟩ ⟨y, e'⟩ h
    have h1 : x = y := congrArg Prod.fst h
    have h2 : s x + i' e = s y + i' e' := congrArg Prod.snd h
    subst h1
    rw [hi (add_left_cancel h2)]
  · rintro ⟨x, y⟩
    constructor
    · rintro ⟨⟨a, e⟩, h⟩
      have h1 : a = x := congrArg Prod.fst h
      have h2 : s a + i' e = y := congrArg Prod.snd h
      subst h1; subst h2
      change p a = p' (s a + i' e)
      rw [map_add, hs', hi', add_zero]
    · intro h
      change p x = p' y at h
      have : y - s x ∈ LinearMap.range i' := by
        rw [hex, LinearMap.mem_ker, map_sub, hs', h, sub_self]
      obtain ⟨e, he⟩ := this
      refine ⟨(x, e), ?_⟩
      change (x, s x + i' e) = (x, y)
      rw [he, add_sub_cancel]

theorem sch {R F E₁ E₀ E₁' E₀' : Type} [CommRing R] [AddCommGroup F] [Module R F]
    [AddCommGroup E₁] [Module R E₁]
    [AddCommGroup E₀] [Module R E₀] [AddCommGroup E₁'] [Module R E₁']
    [AddCommGroup E₀'] [Module R E₀']
    (a : ExactTwoTermMod R F E₁ E₀) (b : ExactTwoTermMod R F E₁' E₀') :
    Nonempty ((E₀ × E₁') ≃ₗ[R] (E₀' × E₁)) := by
  obtain ⟨s, hs⟩ := a.proj E₀' b.p b.p_surj
  obtain ⟨t, ht⟩ := b.proj E₀ a.p a.p_surj
  obtain ⟨f, hf, hf'⟩ := sch1 a.p b.i b.p b.i_inj b.exact s hs
  obtain ⟨g, hg, hg'⟩ := sch1 b.p a.i a.p a.i_inj a.exact t ht
  let sw := LinearEquiv.prodComm R E₀' E₀
  have hr : LinearMap.range f = LinearMap.range (sw.toLinearMap.comp g) := by
    ext ⟨x, y⟩
    rw [hf']
    constructor
    · intro h
      obtain ⟨w, hw⟩ := (hg' (y, x)).2 h.symm
      exact ⟨w, by change sw (g w) = _; rw [hw]; rfl⟩
    · rintro ⟨w, hw⟩
      have h1 := (hg' (g w)).1 ⟨w, rfl⟩
      have h2 : ((g w).2, (g w).1) = (x, y) := hw
      have h3 : (g w).2 = x := congrArg Prod.fst h2
      have h4 : (g w).1 = y := congrArg Prod.snd h2
      rw [h3, h4] at h1
      exact h1.symm
  have hgi : Function.Injective (sw.toLinearMap.comp g) := sw.injective.comp hg
  exact ⟨(LinearEquiv.ofInjective f hf).trans
    ((LinearEquiv.ofEq _ _ hr).trans (LinearEquiv.ofInjective _ hgi).symm)⟩

section
variable {I : Type}
    {R : I → Type} [∀ i, CommRing (R i)]
    {R₂ : I → I → Type} [∀ i j, CommRing (R₂ i j)]
    {R₃ : I → I → I → Type} [∀ i j k, CommRing (R₃ i j k)]
    {C : CechRingSystem I R R₂ R₃}

theorem lb_ext {L M : LineBundleCocycle C}
    (h : ∀ i j, (L.val i j : R₂ i j) = (M.val i j : R₂ i j)) : L = M := by
  obtain ⟨l, hl⟩ := L
  obtain ⟨m, hm⟩ := M
  have : l = m := by
    funext i j; exact Units.ext (h i j)
  subst this; rfl

theorem iso_rank {E F : VectorBundle C} (e : VBIso E F) : E.rank = F.rank := by
  obtain ⟨i, hi⟩ := C.nonempty_nontrivial
  have l := Matrix.toLin'OfInv (e.right_inv i) (e.left_inv i)
  have := card_eq_of_linearEquiv (R i) l
  simpa using this.symm

theorem iso_det {E F : VectorBundle C} (e : VBIso E F) :
    LineBundleEquiv (vbDetCocycle E) (vbDetCocycle F) := by
  have hr := iso_rank e
  obtain ⟨n, g, g', h1, h2, h3⟩ := E
  obtain ⟨m, k, k', h1', h2', h3'⟩ := F
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hl, hr'⟩ := e
  dsimp only at hr
  subst hr
  dsimp only at a b ha hb hl hr'
  refine ⟨fun i => ⟨(a i).det, (b i).det, ?_, ?_⟩, fun i j => ?_⟩
  · rw [← Matrix.det_mul, hr', Matrix.det_one]
  · rw [← Matrix.det_mul, hl, Matrix.det_one]
  · apply Units.ext
    change C.resL i j (a i).det * (g i j).det = (k i j).det * C.resR i j (a j).det
    rw [RingHom.map_det, RingHom.map_det, ← Matrix.det_mul, ← Matrix.det_mul]
    exact congrArg Matrix.det (ha i j)

theorem det_sum (E F : VectorBundle C) :
    vbDetCocycle (vbDirectSum E F) = (vbDetCocycle E).mul (vbDetCocycle F) := by
  apply lb_ext
  intro i j
  change (Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (E.g i j) 0 0 (F.g i j))).det = (E.g i j).det * (F.g i j).det
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

theorem det_ext (E F : VectorBundle C) (x) (hx) :
    vbDetCocycle (vbExtension E F x hx) = (vbDetCocycle E).mul (vbDetCocycle F) := by
  apply lb_ext
  intro i j
  change (Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (E.g i j) (x i j) 0 (F.g i j))).det = (E.g i j).det * (F.g i j).det
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]

theorem schan (r s : TwoTermResolution C) (h : SchanuelRelated r s) : kmClass r = kmClass s := by
  obtain ⟨e⟩ := h
  have hk := iso_rank e
  have hd := iso_det e
  rw [det_sum, det_sum] at hd
  obtain ⟨u, hu⟩ := hd
  refine Prod.ext ?_ ?_
  · exact Quotient.sound ⟨u, fun i j => mgrp1 (hu i j)⟩
  · change r.E₀.rank + s.E₁.rank = s.E₀.rank + r.E₁.rank at hk
    change (r.E₀.rank : ℤ) - r.E₁.rank = (s.E₀.rank : ℤ) - s.E₁.rank
    omega

theorem addi (r' r r'' : TwoTermResolution C) (h : ResShortExact r' r r'') :
    kmDet r = picMul (kmDet r') (kmDet r'') ∧ kmRank r = kmRank r' + kmRank r'' := by
  obtain ⟨x, hx, e, y, hy, f⟩ := h
  have he := iso_rank e
  have hf := iso_rank f
  have hd := iso_det e
  have hd' := iso_det f
  rw [det_ext] at hd hd'
  obtain ⟨v, hv⟩ := hd
  obtain ⟨u, hu⟩ := hd'
  constructor
  · refine Quotient.sound ⟨fun i => u i * (v i)⁻¹, fun i j => ?_⟩
    rw [map_mul, map_mul, map_inv, map_inv]
    exact mgrp2 (hu i j) (hv i j)
  · change r.E₁.rank = r'.E₁.rank + r''.E₁.rank at he
    change r.E₀.rank = r'.E₀.rank + r''.E₀.rank at hf
    change (r.E₀.rank : ℤ) - r.E₁.rank =
      ((r'.E₀.rank : ℤ) - r'.E₁.rank) + ((r''.E₀.rank : ℤ) - r''.E₁.rank)
    omega

/-- diagonal bundle -/
def V (L : LineBundleCocycle C) (k : ℕ) : VectorBundle C where
  rank := k + 1
  g i j := Matrix.diagonal (fun x => if x = 0 then (L.val i j : R₂ i j) else 1)
  gInv i j := Matrix.diagonal (fun x => if x = 0 then ((L.val i j)⁻¹ : (R₂ i j)ˣ).val else 1)
  g_mul_gInv i j := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext x; split_ifs <;> simp
  gInv_mul_g i j := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext x; split_ifs <;> simp
  cocycle i j k := by
    have hc : C.res₁₂ i j k (L.val i j : R₂ i j) * C.res₂₃ i j k (L.val j k : R₂ j k) =
        C.res₁₃ i j k (L.val i k : R₂ i k) := congrArg Units.val (L.cocycle i j k)
    simp only [RingHom.mapMatrix_apply]
    rw [Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _),
      Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul_diagonal]
    congr 1; funext x
    by_cases h : x = 0
    · simp [h, hc]
    · simp [h]

/-- trivial bundle -/
def T (C : CechRingSystem I R R₂ R₃) (k : ℕ) : VectorBundle C where
  rank := k
  g i j := 1
  gInv i j := 1
  g_mul_gInv i j := one_mul 1
  gInv_mul_g i j := one_mul 1
  cocycle i j k := by rw [map_one, map_one, map_one, one_mul]

theorem surj (L : PicGroup C) (n : ℤ) :
    ∃ res : TwoTermResolution C,
        kmClass res = (L, n) ∧ (0 ≤ n → res.E₁.rank ≤ res.E₀.rank) := by
  obtain ⟨L, rfl⟩ := Quotient.exists_rep L
  refine ⟨⟨T C (1 + (-n).toNat), V L n.toNat, ⟨fun i => 0, fun i j => ?_⟩⟩, Prod.ext ?_ ?_, ?_⟩
  · rw [Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _), Matrix.zero_mul,
      Matrix.mul_zero]
  · change picClass _ = picClass L
    refine congrArg picClass (lb_ext fun i j => ?_)
    change (Matrix.diagonal (fun x : Fin (n.toNat + 1) =>
      if x = 0 then (L.val i j : R₂ i j) else 1)).det *
      (1 : Matrix (Fin (1 + (-n).toNat)) (Fin (1 + (-n).toNat)) (R₂ i j)).det = _
    rw [Matrix.det_one, mul_one, Matrix.det_diagonal]
    simp
  · change ((n.toNat + 1 : ℕ) : ℤ) - ((1 + (-n).toNat : ℕ) : ℤ) = n
    omega
  · intro h
    change 1 + (-n).toNat ≤ n.toNat + 1
    omega

theorem pid (L : PicGroup C) : picPullback (CechRingHom.id C) L = L := by
  obtain ⟨L, rfl⟩ := Quotient.exists_rep L
  exact congrArg picClass (lb_ext fun i j => rfl)

variable {S : I → Type} [∀ i, CommRing (S i)]
    {S₂ : I → I → Type} [∀ i j, CommRing (S₂ i j)]
    {S₃ : I → I → I → Type} [∀ i j k, CommRing (S₃ i j k)]
    {D : CechRingSystem I S S₂ S₃}

theorem pb (φ : CechRingHom C D) (res : TwoTermResolution C) :
    kmClass (resPullback φ res) = (picPullback φ (kmDet res), kmRank res) := by
  have key : ∀ E : VectorBundle C,
      vbDetCocycle (vbPullback φ E) = (vbDetCocycle E).pullback φ := fun E =>
    lb_ext fun i j => (RingHom.map_det (φ.f₂ i j) (E.g i j)).symm
  refine Prod.ext ?_ rfl
  change picClass ((vbDetCocycle (vbPullback φ res.E₀)).mul
    (vbDetCocycle (vbPullback φ res.E₁)).inv) =
    picClass (((vbDetCocycle res.E₀).mul (vbDetCocycle res.E₁).inv).pullback φ)
  rw [key, key]
  refine congrArg picClass (lb_ext fun i j => congrArg Units.val ?_)
  change Units.map (φ.f₂ i j).toMonoidHom ((vbDetCocycle res.E₀).val i j) *
      (Units.map (φ.f₂ i j).toMonoidHom ((vbDetCocycle res.E₁).val i j))⁻¹ =
    Units.map (φ.f₂ i j).toMonoidHom
      ((vbDetCocycle res.E₀).val i j * ((vbDetCocycle res.E₁).val i j)⁻¹)
  rw [map_mul, map_inv]

variable {T : I → Type} [∀ i, CommRing (T i)]
    {T₂ : I → I → Type} [∀ i j, CommRing (T₂ i j)]
    {T₃ : I → I → I → Type} [∀ i j k, CommRing (T₃ i j k)]
    {E : CechRingSystem I T T₂ T₃}

theorem pcomp (φ : CechRingHom C D) (ψ : CechRingHom D E) (L : PicGroup C) :
    picPullback (CechRingHom.comp ψ φ) L = picPullback ψ (picPullback φ L) := by
  obtain ⟨L, rfl⟩ := Quotient.exists_rep L
  exact congrArg picClass (lb_ext fun i j => rfl)

end
end OMA.P378109

theorem OMA.solution : type_of% @OMA.S_mo_378109.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ F _ _ E₁ E₀ E₁' E₀' _ _ _ _ _ _ _ _ a b
    exact OMA.P378109.sch a b
  · intro I R _ R₂ _ R₃ _ C r s h
    exact OMA.P378109.schan r s h
  · intro I R _ R₂ _ R₃ _ C r s t h
    exact OMA.P378109.addi r s t h
  · intro I R _ R₂ _ R₃ _ S _ S₂ _ S₃ _ C D φ res
    exact OMA.P378109.pb φ res
  · intro I R _ R₂ _ R₃ _ S _ S₂ _ S₃ _ T _ T₂ _ T₃ _ C D E φ ψ L res
    refine ⟨OMA.P378109.pid L, OMA.P378109.pcomp φ ψ L, ?_, ?_⟩
    · rw [OMA.P378109.pb, OMA.P378109.pid]; rfl
    · rw [OMA.P378109.pb, OMA.P378109.pb, OMA.P378109.pcomp]
      have h1 : OMA.S_mo_378109.kmDet (OMA.S_mo_378109.resPullback φ res) = _ :=
        congrArg Prod.fst (OMA.P378109.pb φ res)
      rw [h1]; rfl
  · intro I R _ R₂ _ R₃ _ C L n
    exact OMA.P378109.surj L n
