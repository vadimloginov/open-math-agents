import OMAStatements.S_mo_372985
import Mathlib

-- Problem: mo-372985
-- Upstream: https://mathoverflow.net/questions/372985
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_372985
namespace OMA.Aux_mo_372985

variable {d r m : ℕ} {R : RootDatum d r} {I : Fin r → Bool}

lemma affine (x y z : Fin d → ℤ) (a : ℤ) :
    pairZ (fun k => x k + a * y k) z = pairZ x z + a * pairZ y z := by
  induction d with
  | zero => simp [pairZ]
  | succ d ih => simp only [pairZ, ih]; ring

lemma sums (f : Fin m → ℚ) : sumQ f = ∑ i, f i := by
  induction m with
  | zero => simp [sumQ]
  | succ m ih => rw [sumQ, ih, Fin.sum_univ_succ]

lemma comp (A B : Fin m → Fin m → ℚ) (v : Fin m → ℚ) (p : Fin m) :
    matVec A (matVec B v) p = ∑ q, matMul A B p q * v q := by
  simp only [matVec, matMul, sums, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

lemma comm (V : FinLeviMod R I m) (i : Fin r) (hi : I i = true)
    (v : Fin m → ℚ) (p : Fin m) :
    matVec (V.E i) (matVec (V.F i) v) p - matVec (V.F i) (matVec (V.E i) v) p =
    (pairZ (V.wt p) (R.coroot i) : ℚ) * v p := by
  rw [comp, comp, ← Finset.sum_sub_distrib]
  simp only [← sub_mul]
  simp only [sub_eq_add_neg, V.comm_EF i hi, ite_mul, zero_mul]
  simp

lemma scale (A : Fin m → Fin m → ℚ) (v : Fin m → ℚ) (a : ℚ) (p : Fin m) :
    matVec A (fun q => a * v q) p = a * matVec A v p := by
  simp only [matVec, sums, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma dom (V : FinLeviMod R I m) (l : Fin d → ℤ) (v : Fin m → ℚ)
    (hv : IsHighestWeightVec V l v) : IsLeviDominant R I l := by
  intro i hi
  by_contra! h
  let w := fun p => pairZ (V.wt p) (R.coroot i)
  let t := pairZ l (R.coroot i)
  have descend (n : ℕ) : ∃ (u : Fin m → ℚ) (a : ℚ), IsNonzeroVec u ∧ a ≤ 0 ∧
      (∀ p, u p ≠ 0 → w p = t - 2 * n) ∧
      ∀ p, matVec (V.F i) (matVec (V.E i) u) p = a * u p := by
    induction n with
    | zero =>
      refine ⟨v, 0, hv.1, le_rfl, ?_, ?_⟩
      · intro p hp
        simp [w, hv.2.1 p hp, t]
      · have hz : matVec (V.E i) v = fun _ => 0 := funext (hv.2.2 i hi)
        rw [hz]
        simp [matVec, sums]
    | succ n ih =>
      obtain ⟨u,a,⟨j,hj⟩,ha,hw,he⟩ := ih
      let b : ℚ := a + ((t - 2 * (n : ℤ) : ℤ) : ℚ)
      have hb : b < 0 := add_neg_of_nonpos_of_neg ha (by exact_mod_cast (show t - 2 * (n : ℤ) < 0 by unfold t; omega))
      have eq : matVec (V.E i) (matVec (V.F i) u) = fun p => b * u p := by
        funext p
        have hc := comm V i hi u p
        rw [he] at hc
        change _ = (w p : ℚ) * u p at hc
        by_cases hp : u p = 0
        · rw [hp] at hc ⊢
          simpa using hc
        rw [hw p hp] at hc
        unfold b
        linarith
      refine ⟨matVec (V.F i) u,b,?_,hb.le,?_,?_⟩
      · by_contra hn
        unfold IsNonzeroVec at hn
        push Not at hn
        have hh := congrFun eq j
        rw [funext hn] at hh
        simp [matVec, sums, hb.ne, hj] at hh
      · intro p hp
        obtain ⟨q,hq⟩ : ∃ q, V.F i p q * u q ≠ 0 := by
          by_contra! hn
          exact hp (by simp [matVec, sums, hn])
        have hs : V.wt q = fun k => V.wt p k + 1 * R.alpha i k := by
          funext k
          simpa using (V.F_shift i hi p q (left_ne_zero_of_mul hq) k).symm
        have hh := hw q (right_ne_zero_of_mul hq)
        unfold w at *
        rw [hs, affine, R.diag_two] at hh
        omega
      · rw [eq]
        exact scale _ _ _
  obtain ⟨j,_⟩ := hv.1
  obtain ⟨p,_,hp⟩ := Finset.exists_min_image Finset.univ w ⟨j, Finset.mem_univ _⟩
  obtain ⟨u,_,⟨q,hq⟩,_,hw,_⟩ := descend (t - w p + 1).toNat
  have := hp q (Finset.mem_univ _)
  have := hw q hq
  omega

def unitV (j : Fin m) : Fin m → ℚ := fun p => if p = j then 1 else 0

lemma column (A : Fin m → Fin m → ℚ) (j p : Fin m) :
    matVec A (unitV j) p = A p j := by simp [matVec, sums, unitV]

lemma topVec (V : FinLeviMod R I m) (hm : 0 < m) (rho : Fin d → ℤ)
    (hr : ∀ i, I i = true → 0 < pairZ (R.alpha i) rho) :
    ∃ l v, IsHighestWeightVec V l v ∧ IsLeviDominant R I l := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun p => pairZ (V.wt p) rho)
    ⟨⟨0,hm⟩, Finset.mem_univ _⟩
  suffices hh : IsHighestWeightVec V (V.wt j) (unitV j) from ⟨_,_,hh,dom V _ _ hh⟩
  refine ⟨⟨j,by simp [unitV]⟩,?_,?_⟩
  · intro p hp
    by_cases h : p = j
    · rw [h]
    simp [unitV,h] at hp
  intro i hi p
  rw [column]
  by_contra hn
  have he : V.wt p = fun k => V.wt j k + 1 * R.alpha i k := by
    funext k
    simpa using V.E_shift i hi p j hn k
  have hh := hj p (Finset.mem_univ _)
  rw [he, affine] at hh
  have := hr i hi
  omega

lemma reducible (R : RootDatum d r) (I : Fin r → Bool) (hm : 2 ≤ m) :
    ∃ W : FinLeviMod R I m, ¬IsIrreducible W := by
  have hz (x : Fin d → ℤ) : pairZ (fun _ => 0) x = 0 := by
    simpa using affine (fun _ => 0) (fun _ => 0) x 1
  let W : FinLeviMod R I m := {
    wt := fun _ _ => 0
    E := fun _ _ _ => 0
    F := fun _ _ _ => 0
    E_shift := by simp
    F_shift := by simp
    comm_EF := by simp [matMul, sums, hz] }
  let j : Fin m := ⟨0, by omega⟩
  let k : Fin m := ⟨1, by omega⟩
  let U : LeviSubmodule W := {
    mem := fun v => v j = 0
    zero_mem := rfl
    add_mem := by intro u v hu hv; simp [hu,hv]
    smul_mem := by intro c u hu; simp [hu]
    E_mem := by simp [W, matVec, sums]
    F_mem := by simp [W, matVec, sums] }
  refine ⟨W, fun h => ?_⟩
  rcases h.2 U with h0|hall
  · have hj : j ≠ k := by simp [j,k]
    have := h0 (unitV k) (by change unitV k j = 0; simp [unitV,hj]) k
    simp [unitV] at this
  · have : unitV j j = 0 := hall _
    simp [unitV] at this

variable {n : ℕ}

def up (p q : Fin (n+1)) : ℚ := if p.val + 1 = q.val then 1 else 0
def coeff (n j : ℕ) : ℚ := j * ((n : ℚ) + 1 - j)
def down (p q : Fin (n+1)) : ℚ := if q.val + 1 = p.val then coeff n p.val else 0

lemma raiseAt (v : Fin (n+1) → ℚ) (p : Fin (n+1)) (h : p.val < n) :
    matVec up v p = v ⟨p.val+1,by omega⟩ := by
  rw [matVec, sums, Finset.sum_eq_single (⟨p.val+1,by omega⟩ : Fin (n+1))]
  · simp [up]
  · intro q _ hn
    simp only [Ne, Fin.ext_iff] at hn
    simp [up, show p.val + 1 ≠ q.val by omega]
  · simp

lemma brackets (p q : Fin (n+1)) :
    matMul up down p q - matMul down up p q =
    if p = q then (n : ℚ) - 2 * p.val else 0 := by
  by_cases he : p = q
  · subst q
    rw [if_pos rfl]
    have a : matMul up down p p = coeff n (p.val+1) := by
      by_cases h : p.val < n
      · change matVec up (fun k => down k p) p = _
        rw [raiseAt _ _ h]
        simp [down]
      have hp : p.val = n := by omega
      simp [matMul, sums, up, coeff, hp, show ∀ k : Fin (n+1), n+1 ≠ k.val by intro k; omega]
    have b : matMul down up p p = coeff n p.val := by
      by_cases h : p.val = 0
      · simp [matMul, sums, down, h, coeff]
      rw [matMul, sums, Finset.sum_eq_single (⟨p.val-1,by omega⟩ : Fin (n+1))]
      · simp [down,up,show p.val-1+1 = p.val by omega]
      · intro k _ hk
        simp only [Ne, Fin.ext_iff] at hk
        simp [down,show k.val+1 ≠ p.val by omega]
      · simp
    rw [a,b]
    unfold coeff
    push_cast
    ring
  rw [if_neg he, matMul, matMul, sums, sums, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro k _
  unfold up down
  split_ifs <;> first | omega | ring

lemma simple (V : FinLeviMod gl3Datum gl2x1Subset (n+1))
    (he : V.E 0 = up) (hf : V.F 0 = down) : IsIrreducible V := by
  refine ⟨by omega, fun U => ?_⟩
  by_cases hz : ∀ u, U.mem u → ∀ p, u p = 0
  · exact Or.inl hz
  right
  push Not at hz
  obtain ⟨v,hv,j,hj⟩ := hz
  have get (b : ℕ) (u : Fin (n+1) → ℚ) (hu : U.mem u) (hn : IsNonzeroVec u)
      (hb : ∀ p, u p ≠ 0 → p.val ≤ b) : U.mem (unitV 0) := by
    induction b generalizing u with
    | zero =>
      obtain ⟨k,hk⟩ := hn
      have hk0 : k = 0 := Fin.ext (Nat.eq_zero_of_le_zero (hb k hk))
      subst k
      have eq : unitV 0 = fun p => (u 0)⁻¹ * u p := by
        funext p
        by_cases hp : p = 0
        · simp [hp,unitV,hk]
        have h : u p = 0 := by
          by_contra ht
          exact hp (Fin.ext (Nat.eq_zero_of_le_zero (hb p ht)))
        simp [unitV,hp,h]
      rw [eq]
      exact U.smul_mem _ _ hu
    | succ b ih =>
      by_cases h : ∀ p, u p ≠ 0 → p.val ≤ b
      · exact ih u hu hn h
      push Not at h
      obtain ⟨k,hk,hb'⟩ := h
      apply ih (matVec up u)
      · rw [← he]
        exact U.E_mem 0 rfl u hu
      · let p : Fin (n+1) := ⟨k.val-1,by omega⟩
        have hp : p.val+1 = k.val := by dsimp [p]; omega
        refine ⟨p,?_⟩
        rw [raiseAt _ _ (by omega), show (⟨p.val+1,by omega⟩ : Fin (n+1)) = k from Fin.ext hp]
        exact hk
      intro p hp
      by_cases ht : p.val < n
      · rw [raiseAt _ _ ht] at hp
        exact Nat.le_of_succ_le_succ (hb _ hp)
      exact False.elim (hp (by simp [matVec, sums, up,
        show ∀ k : Fin (n+1), p.val+1 ≠ k.val by intro k; omega]))
  have base := get n v hv ⟨j,hj⟩ (by intro p _; omega)
  have allU (p : Fin (n+1)) : U.mem (unitV p) := by
    induction p using Fin.induction with
    | zero => exact base
    | succ k ih =>
      have h := U.F_mem 0 rfl _ ih
      rw [hf] at h
      have hc : coeff n k.succ.val ≠ 0 := by
        have hlt : (k.succ.val : ℚ) < n + 1 := by exact_mod_cast k.succ.isLt
        exact mul_ne_zero (by rw [Fin.val_succ]; positivity) (sub_pos.mpr hlt).ne'
      have eq : unitV k.succ = fun p => (coeff n k.succ.val)⁻¹ * matVec down (unitV k.castSucc) p := by
        funext p
        rw [column]
        by_cases hp : p = k.succ
        · subst p
          rw [show down k.succ k.castSucc = coeff n k.succ.val from if_pos rfl]
          rw [inv_mul_cancel₀ hc]; simp [unitV]
        have hn : k.castSucc.val + 1 ≠ p.val := fun e => hp (Fin.ext e.symm)
        simp only [unitV,if_neg hp,down,if_neg hn,mul_zero]
      rw [eq]
      exact U.smul_mem _ _ h
  intro u
  have hs (s : Finset (Fin (n+1))) : U.mem (fun p => ∑ j ∈ s, u j * unitV j p) := by
    induction s using Finset.induction_on with
    | empty => simpa using U.zero_mem
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact U.add_mem _ _ (U.smul_mem _ _ (allU a)) ih
  simpa [unitV] using hs Finset.univ

lemma pairing (l : Fin 3 → ℤ) : pairZ l (gl3Datum.coroot 0) = l 0 - l 1 := by
  change l 0 * 1 + (l 1 * (-1) + (l 2 * 0 + 0)) = _
  ring

lemma onlyZero (i : Fin 2) (h : gl2x1Subset i = true) : i = 0 := by
  fin_cases i
  · rfl
  · contradiction

lemma build (l : Fin 3 → ℤ) (hn : (n : ℤ) = l 0 - l 1) :
    ∃ V : FinLeviMod gl3Datum gl2x1Subset (n+1), IsIrreducible V ∧
      ∃ v, IsHighestWeightVec V l v := by
  let w := fun (p : Fin (n+1)) (k : Fin 3) => l k + (-(p.val : ℤ)) * gl3Datum.alpha 0 k
  let V : FinLeviMod gl3Datum gl2x1Subset (n+1) := {
    wt := w
    E := fun _ => up
    F := fun _ => down
    E_shift := by
      intro i hi p q h k
      rw [onlyZero i hi]
      have he : p.val+1 = q.val := by by_contra hh; simp [up,hh] at h
      dsimp [w]
      rw [← he]
      push_cast
      ring
    F_shift := by
      intro i hi p q h k
      rw [onlyZero i hi]
      have he : q.val+1 = p.val := by by_contra hh; simp [down,hh] at h
      dsimp [w]
      rw [← he]
      push_cast
      ring
    comm_EF := by
      intro i hi p q
      rw [onlyZero i hi, ← sub_eq_add_neg, brackets]
      unfold w
      rw [affine, gl3Datum.diag_two, pairing, ← hn]
      push_cast
      split <;> ring }
  refine ⟨V,simple V rfl rfl,unitV 0,⟨0,by simp [unitV]⟩,?_,?_⟩
  · intro p hp
    by_cases h : p = 0
    · subst p
      change w 0 = l
      funext k
      simp [w]
    simp [unitV,h] at hp
  · intro i _ p
    rw [column]
    change up p 0 = 0
    simp [up]

end OMA.Aux_mo_372985

open OMA.Aux_mo_372985

theorem OMA.solution : type_of% @OMA.S_mo_372985.main := by
  refine ⟨?_,?_,?_,?_,?_,reducible _ _ (by decide)⟩
  · intro d r R
    refine ⟨?_,fun _ _ h i _ => h i rfl,by simp [IsLeviDominant]⟩
    intro i l
    have eq : simpleRefl R i l = fun k => l k + (-pairZ l (R.coroot i)) * R.alpha i k := by
      funext k
      simp [simpleRefl,sub_eq_add_neg]
    funext k
    rw [eq]
    unfold simpleRefl
    rw [affine,R.diag_two]
    ring
  · intro d r m R I V
    refine ⟨dom V,?_⟩
    rintro hm ⟨rho,hr⟩
    exact topVec V hm rho hr
  · intro d r m1 m2 R I _ _ h1 h2
    exact reducible R I (by omega)
  · let l : Fin 3 → ℤ := ![1,1,2]
    refine ⟨l,?_,?_⟩
    · intro i hi
      rw [onlyZero i hi,pairing]
      decide
    · intro h
      have hh := h 1 rfl
      exact (by decide : ¬ 0 ≤ pairZ (![1,1,2] : Fin 3 → ℤ) (gl3Datum.coroot 1)) hh
  · intro l hl
    have h := hl 0 rfl
    rw [pairing] at h
    obtain ⟨V,hs,hv⟩ := build l (Int.toNat_of_nonneg h)
    exact ⟨_,V,by omega,hs,hv⟩
