import OMAStatements.S_mo_283624
import Mathlib

-- Problem: mo-283624
-- Upstream: https://mathoverflow.net/questions/283624
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_283624 Matrix

namespace OMA.Aux_mo_283624
noncomputable section
variable {G : Type*} [Group G] {k : Type*} [Field k]
  {M : Type*} [AddCommGroup M] [Module k M] {n : ℕ}

def C (a : G) (x : Fin n → G) : Fin (n+1) → G := Fin.cons a x

lemma transC (g a : G) (x : Fin n → G) :
    (fun i => g * C a x i) = C (g*a) (fun i => g*x i) := by
  funext i
  cases i using Fin.cases <;> simp [C]

def D (k : Type*) [Field k] [Module k M] (f : (Fin n → G) → M)
    (x : Fin (n+1) → G) : M :=
  ∑ i : Fin (n+1), ((-1 : k) ^ i.val) • f (x ∘ i.succAbove)

omit [Group G] in
lemma dc (f : (Fin n → G) → M) (a : G) (x : Fin n → G) :
    D k f (C a x) = f x - ∑ i : Fin n, ((-1 : k) ^ i.val) •
      f (C a x ∘ i.succ.succAbove) := by
  have e : C a x ∘ Fin.succ = x := by ext; simp [C]
  simp [D, Fin.sum_univ_succ, e, pow_succ, sub_eq_add_neg]

omit [Group G] in
lemma ds (f : (Fin (n+1) → G) → M) (a : G) (x : Fin (n+1) → G) :
    D k f (C a x) = f x - D k (f ∘ C a) x := by
  rw [dc]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have e : C a x ∘ i.succ.succAbove = C a (x ∘ i.succAbove) := by
    funext j
    cases j using Fin.cases <;> simp [C, Fin.succ_succAbove_succ]
  rw [e]; rfl

def H (z : G) : (n : ℕ) → ((Fin (n+1) → G) → M) → (Fin n → G) → M
  | 0, _, _ => 0
  | n+1, f, x => f (C (x 0) (fun i => z * x i)) - H z n (f ∘ C (x 0)) (Fin.tail x)

lemma hc (z : G) (f : (Fin (n+2) → G) → M) (a : G) (x : Fin n → G) :
    H z (n+1) f (C a x) =
    f (C a (fun i => z * C a x i)) - H z n (f ∘ C a) x := by
  rw [H]; simp [C]

lemma hsub (z : G) (f g : (Fin (n+1) → G) → M) :
    H z n (f - g) = H z n f - H z n g := by
  induction n with
  | zero => funext x; simp [H]
  | succ n ih =>
    funext x
    rw [Pi.sub_apply, H, H, H, Pi.sub_apply]
    rw [show (f-g) ∘ C (x 0) = f ∘ C (x 0) - g ∘ C (x 0) from rfl, ih, Pi.sub_apply]
    abel

lemma prism (z : G) (f : (Fin (n+1) → G) → M) (x : Fin (n+1) → G) :
    D k (H z n f) x + H z (n+1) (D k f) x = f (fun i => z*x i) - f x := by
  induction n with
  | zero =>
    cases x using Fin.consCases with
    | cons a x =>
      change D k _ (C a x) + H _ _ _ (C a x) = _
      rw [hc, ds, dc]
      rw [transC, dc, Subsingleton.elim (fun i : Fin 0 => z * x i) x]
      simp [H, C]
      congr 1
      funext i
      fin_cases i
      simp
  | succ n ih =>
    cases x using Fin.consCases with
    | cons a x =>
      change D k _ (C a x) + H _ _ _ (C a x) = _
      have e : D k f ∘ C a = f - D k (f ∘ C a) := funext (ds f a)
      have b : H z (n+1) f ∘ C a =
          (fun y => f (C a (fun i => z * C a y i))) - H z n (f ∘ C a) := funext (hc z f a)
      rw [ds, hc, ds, e, hsub, Pi.sub_apply, b]
      have sub (u v : (Fin n → G) → M) : D k (u-v) x = D k u x - D k v x := by
        simp [D, smul_sub, Finset.sum_sub_distrib]
      rw [sub]
      have t : D k (f ∘ C a) (fun i => z * C a x i) =
          f (C a (fun i => z*x i)) -
          D k (fun y : Fin n → G => f (C a (fun i => z * C a y i))) x := by
        rw [transC, ds]
        simp only [transC]; rfl
      rw [t]
      have h := ih (f ∘ C a) x
      simp only [Function.comp_apply] at h
      rw [eq_sub_iff_add_eq.mp h |>.symm]
      abel

lemma heq (z g : G) (hz : z*g = g*z) (L : M →ₗ[k] M)
    (f f' : (Fin (n+1) → G) → M)
    (hf : ∀ x, f' (fun i => g*x i) = L (f x)) (x : Fin n → G) :
    H z n f' (fun i => g*x i) = L (H z n f x) := by
  induction n with
  | zero => simp [H]
  | succ n ih =>
    cases x using Fin.consCases with
    | cons a x =>
      change H _ _ _ (fun i => g*C a x i) = L (H _ _ _ (C a x))
      rw [transC, hc, hc, map_sub, ih (f ∘ C a) _ (by
        intro y
        simpa only [transC, Function.comp_apply] using hf (C a y))]
      congr 1
      simpa only [transC, ← mul_assoc, hz] using hf (C a (fun i => z*C a x i))

lemma center (ρ : G →* (M →ₗ[k] M)) (z : G) (l : k)
    (hz : ∀ g, z*g = g*z) (hl : ∀ m, ρ z m = l • m) (hne : l ≠ 1)
    (q : ℕ) : VanishingCohomology ρ q := by
  have key {r : ℕ} (f : (Fin (r+1) → G) → M) (he : IsEquivariantCochain ρ f)
      (hd : D k f = 0) (x : Fin (r+1) → G) :
      D k (H z r f) x = (l-1) • f x := by
    have h := prism (k := k) z f x
    have e := hsub z (D k f) (D k f)
    rw [sub_self, sub_self] at e
    rw [hd, e, Pi.zero_apply, add_zero, he, hl] at h
    simpa [sub_smul] using h
  have hn := sub_ne_zero.mpr hne
  cases q with
  | zero =>
    rw [VanishingCohomology]
    intro f he hd
    funext x
    have h := key f he hd x
    simpa [D, H, smul_eq_zero, hn] using h.symm
  | succ q =>
    rw [VanishingCohomology]
    intro f he hd
    refine ⟨fun x => (l-1)⁻¹ • H z (q+1) f x, ?_, ?_⟩
    · intro g x
      dsimp only
      rw [heq z g (hz g) (ρ g) f f (he g), map_smul]
    · funext x
      rw [← inv_smul_smul₀ hn (f x), ← key f he hd x]
      simp only [barDiff, D, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

lemma scale (t : kˣ) (n m d : ℕ)
    (p : MvPolynomial.homogeneousSubmodule (Fin m × Fin n) k d) :
    tautHomRep n m d (scalarGL n t) p = (t : k)^d • p := by
  apply Subtype.ext
  change tautPolyAction (scalarGL n t) p.val = (t : k)^d • p.val
  have hx (i : Fin m × Fin n) :
      tautPolyAction (scalarGL n t) (MvPolynomial.X i) = (t : k) • MvPolynomial.X i := by
    simp [tautPolyAction, scalarGL, Matrix.one_apply]
  rw [p.val.as_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : ∑ i ∈ s.support, s i = d := by
    change s.degree = d
    by_contra hn
    exact (MvPolynomial.mem_support_iff.mp hs) (p.property.coeff_eq_zero hn)
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
  simp only [map_pow, hx, smul_pow, Finset.prod_smul, Finset.prod_pow_eq_pow_sum, hdeg]
  simp [tautPolyAction]

lemma poly [Infinite k] (n m d : ℕ) (hd : 0 < d) :
    ∀ q, VanishingCohomology (tautHomRep (k := k) n m d) q := by
  have ht : ∃ t : k, t ≠ 0 ∧ t^d ≠ 1 := by
    by_contra! h
    apply mul_ne_zero (Polynomial.X_ne_zero (R := k)) (Polynomial.X_pow_sub_C_ne_zero hd (1 : k))
    apply Polynomial.funext
    intro r
    by_cases hr : r = 0
    · subst r
      simp [zero_pow hd.ne']
    simp [h r hr]
  obtain ⟨t, h, ht⟩ := ht
  apply center _ (scalarGL n (Units.mk0 t h)) (t^d) _ (scale _ n m d) ht
  intro g
  apply Units.ext
  simp [scalarGL]

variable [CharP k 2]

def F (g : GL (Fin 2) k) : k × k :=
  let A := g.val
  let u : k := ↑(GeneralLinearGroup.det g)⁻¹
  (u * (A 0 0 * A 0 1), u * (A 1 0 * A 1 1))

lemma calcF (a b c d x y u v : k) (h : u * (a*d-b*c) = 1) :
    v*u*((x*a+y*c)*(x*b+y*d)) =
    v*(x^2*(u*(a*b))+y^2*(u*(c*d))) + v*(x*y) := by
  have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
  linear_combination v*x*y*h + v*u*x*y*b*c*h2

lemma coc (g h : GL (Fin 2) k) :
    F (g*h) = frobTwistRep k g (F h) + F g := by
  have he := (GeneralLinearGroup.det h).inv_mul
  simp only [GeneralLinearGroup.val_det_apply, det_fin_two] at he
  apply Prod.ext <;>
    simp only [F, frobTwistRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, Prod.fst_add, Prod.snd_add, map_mul, mul_inv, Units.val_mul,
      Matrix.mul_apply, Fin.sum_univ_two] <;> exact calcF _ _ _ _ _ _ _ _ he

lemma scalF (t : kˣ) : frobTwistRep k (scalarGL 2 t) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  apply Prod.ext <;>
    simp [frobTwistRep, scalarGL]

def U (s : k) : GL (Fin 2) k :=
  GeneralLinearGroup.mkOfDetNeZero !![1, s; 0, 1] (by simp [det_fin_two])

lemma testU (s : k) (v : k × k)
    (h : frobTwistRep k (U s) v - v = F (U s) - F 1) :
    s^2 * v.2 = s := by
  have e := congrArg Prod.fst h
  simp [frobTwistRep, F, Units.val_inv_eq_inv_val, GeneralLinearGroup.val_det_apply,
    U, GeneralLinearGroup.mkOfDetNeZero, det_fin_two] at e
  exact e

lemma obstruction (t : k) (ht : t ≠ 0) (ht' : t ≠ 1) :
    ¬ VanishingCohomology (frobTwistRep k) 1 := by
  let f : (Fin 2 → GL (Fin 2) k) → k × k := fun x => F (x 1) - F (x 0)
  have he : IsEquivariantCochain (frobTwistRep k) f := by
    intro g x
    simp [f, coc, map_sub]
  have hd : barDiff (k := k) f = 0 := by
    funext x
    simp [barDiff, Fin.sum_univ_succ, f]
  intro hv
  rw [VanishingCohomology] at hv
  obtain ⟨b, hb, db⟩ := hv f he hd
  let v := b (fun _ => 1)
  have h (s : k) : s^2 * v.2 = s := by
    apply testU
    have e := congrFun db ![1, U s]
    have a := hb (U s) (fun _ => 1)
    simp only [mul_one] at a
    rw [show frobTwistRep k (U s) v = b (fun _ => U s) from a.symm]
    simp [barDiff, f, Fin.sum_univ_two] at e
    rw [← sub_eq_add_neg] at e
    refine Eq.trans ?_ e
    unfold v
    congr 2 <;> funext i <;> fin_cases i <;> rfl
  have one := h 1
  simp at one
  have e := h t
  rw [one, mul_one, sq] at e
  exact ht' (mul_left_cancel₀ ht (e.trans (mul_one t).symm))

end
end OMA.Aux_mo_283624

open OMA.Aux_mo_283624

theorem OMA.solution : type_of% @OMA.S_mo_283624.main := by
  refine ⟨fun ρ z l => center ρ z l, ?_, ?_⟩
  · intro k _ _ n m
    exact ⟨fun g c => by simp [tautPolyAction], poly n m⟩
  · intro k _ _ h
    obtain ⟨t, ht, ht'⟩ := h
    exact ⟨scalF, obstruction t ht ht'⟩
