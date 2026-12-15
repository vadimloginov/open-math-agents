import OMAStatements.S_mo_268591
import Mathlib

-- Problem: mo-268591
-- Upstream: https://mathoverflow.net/questions/268591
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open OMA.S_mo_268591
namespace OMA.Aux_mo_268591

lemma dot (a b c d m : ℤ) :
    (a % m * (b % m) + c % m * (d % m)) % m = (a*b+c*d) % m := by
  rw [Int.add_emod, ← Int.mul_emod, ← Int.mul_emod, ← Int.add_emod]

lemma det (a b c d m : ℤ) :
    (a % m * (b % m) - c % m * (d % m)) % m = (a*b-c*d) % m := by
  rw [Int.sub_emod, ← Int.mul_emod, ← Int.mul_emod, ← Int.sub_emod]

lemma step (p k : ℕ) (a b c d x y z w : ℤ)
    (h : mat2Pow p (mat2Mod p (a,b,c,d)) k = mat2Mod p (x,y,z,w)) :
    mat2Pow p (mat2Mod p (a,b,c,d)) (k+1) =
      mat2Mod p (a*x+b*z,a*y+b*w,c*x+d*z,c*y+d*w) := by
  rw [mat2Pow,h]
  simp only [mat2Mul,mat2Mod,dot]

lemma upow (p : ℕ) (n : ℤ) (k : ℕ) :
    mat2Pow p (unipMat p n) k = unipMat p ((k : ℤ)*n) := by
  unfold unipMat
  induction k with
  | zero => simp [mat2Pow,mat2Id]
  | succ k ih => rw [step p k _ _ _ _ _ _ _ _ ih]; simp [add_mul]

lemma uid (p : ℕ) (n : ℤ) : unipMat p n = mat2Id p ↔ (p : ℤ) ∣ n := by
  simp [unipMat, mat2Id, mat2Mod]

lemma uni (p : ℕ) (n : ℤ) (hp : IsPrimeNat p) :
    mat2Det p (unipMat p n) = 1 ∧
    (∀ k : ℕ, mat2Pow p (unipMat p n) k = unipMat p ((k : ℤ)*n)) ∧
    ((p : ℤ) ∣ n → HasExactOrder p (unipMat p n) 1) ∧
    (¬ (p : ℤ) ∣ n → HasExactOrder p (unipMat p n) p) := by
  have P := Nat.prime_def.mpr hp
  refine ⟨?_, upow p n, ?_, ?_⟩
  · simp only [mat2Det, unipMat, mat2Mod, det]
    simp [Int.one_emod, P.ne_one]
  · intro hn
    exact ⟨by decide, by simpa only [upow,uid,Nat.cast_one,one_mul] using hn,
      fun k hk hk' => by omega⟩
  · intro hn
    refine ⟨P.pos, by rw [upow, uid]; exact dvd_mul_right _ _, ?_⟩
    intro k hk hkp he
    rw [upow,uid] at he
    have hd := ((Nat.prime_iff_prime_int.mp P).dvd_or_dvd he).resolve_right hn
    have h : p ∣ k := by exact_mod_cast hd
    exact hkp.not_ge (Nat.le_of_dvd hk h)

lemma index (v e : ℕ) : 12 ∣ e*v ↔ minGoodRedIndex v ∣ e := by
  have hg : 0 < Nat.gcd 12 v := Nat.gcd_pos_of_pos_left _ (by decide)
  have hc := Nat.coprime_div_gcd_div_gcd hg
  unfold minGoodRedIndex
  have heq : 12 ∣ e*v ↔ 12 / Nat.gcd 12 v ∣ e * (v / Nat.gcd 12 v) := by
    conv => rhs; rw [← Nat.mul_dvd_mul_iff_left hg, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
      mul_left_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  exact heq.trans ⟨hc.dvd_of_dvd_mul_right, fun h => dvd_mul_of_dvd_left h _⟩

lemma restricted (v : ℕ) (h : 2 ∣ v ∨ 3 ∣ v) :
    minGoodRedIndex v = 1 ∨ minGoodRedIndex v = 2 ∨ minGoodRedIndex v = 3 ∨
    minGoodRedIndex v = 4 ∨ minGoodRedIndex v = 6 := by
  unfold minGoodRedIndex
  rw [Nat.gcd_rec]
  have hm : v % 12 = 0 ∨ v % 12 = 2 ∨ v % 12 = 3 ∨ v % 12 = 4 ∨
      v % 12 = 6 ∨ v % 12 = 8 ∨ v % 12 = 9 ∨ v % 12 = 10 := by omega
  rcases hm with h|h|h|h|h|h|h|h <;> rw [h] <;> decide

lemma valuation (l v : ℕ) (A B : ℤ) (hp : IsPrimeNat l) (hl : 5 ≤ l)
    (hv : IsValAt l v (weierstrassD A B)) (ha : (l : ℤ)^v ∣ A*A*A) :
    2 ∣ v ∨ 3 ∣ v := by
  have P := Nat.prime_def.mpr hp
  let : Fact l.Prime := ⟨P⟩
  have exactVal (x : ℤ) (h : (l : ℤ)^v ∣ x) (hn : ¬ (l : ℤ)^(v+1) ∣ x) :
      padicValInt l x = v := by
    rw [padicValInt_dvd_iff] at h hn
    omega
  unfold IsValAt weierstrassD at hv
  have hA : (l : ℤ)^v ∣ 4*A*A*A := by
    rw [mul_assoc, mul_assoc, ← mul_assoc A]
    exact dvd_mul_of_dvd_right ha _
  by_cases hn : (l : ℤ)^(v+1) ∣ 4*A*A*A
  · have hB := (dvd_add_right hA).mp hv.2.1
    have hb : ¬ (l : ℤ)^(v+1) ∣ 27*B*B := fun h => hv.2.2 (dvd_add hn h)
    have b : B ≠ 0 := by intro h; simp [h] at hb
    have h3 : ¬ l ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
    have h27 : ¬ (l : ℤ) ∣ 27 := by
      have hh : ¬ l ∣ 27 := fun h => h3 (P.dvd_of_dvd_pow (show l ∣ 3^3 from h))
      exact_mod_cast hh
    have he := exactVal _ hB hb
    rw [padicValInt.mul (by simp [b]) b, padicValInt.mul (by decide) b,
      padicValInt.eq_zero_of_not_dvd h27] at he
    omega
  · have a : A ≠ 0 := by intro h; simp [h] at hn
    have h4 : ¬ (l : ℤ) ∣ 4 := by
      have hh : ¬ l ∣ 4 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 4) h; omega
      exact_mod_cast hh
    have he := exactVal _ hA hn
    rw [padicValInt.mul (by simp [a]) a, padicValInt.mul (by simp [a]) a,
      padicValInt.mul (by decide) a, padicValInt.eq_zero_of_not_dvd h4] at he
    omega

lemma tame2 (p : ℕ) (hp : 3 ≤ p) :
    mat2Det p (tameMat2 p) = 1 ∧ HasExactOrder p (tameMat2 p) 2 := by
  have one : (1 : ℤ) % p = 1 := Int.emod_eq_of_lt (by decide) (by omega)
  have neg : (-1 : ℤ) % p = p - 1 := by
    rw [Int.neg_emod_eq_sub_emod, Int.emod_eq_of_lt (by omega) (by omega)]
  unfold tameMat2
  have h0 : mat2Pow p (mat2Mod p (-1,0,0,-1)) 0 = mat2Mod p (1,0,0,1) := rfl
  have h1 := step p 0 _ _ _ _ _ _ _ _ h0
  norm_num at h1
  have h2 := step p 1 _ _ _ _ _ _ _ _ h1
  norm_num at h2
  refine ⟨?_, by decide, h2, ?_⟩
  · simp only [mat2Det,mat2Mod,det]
    norm_num
    all_goals exact one
  · intro k hk hk'
    interval_cases k
    simp only [h1]
    simp only [mat2Id, mat2Mod, ne_eq, Prod.mk.injEq, one, neg, Int.zero_emod]
    clear neg
    omega

lemma tame3 (p : ℕ) (hp : 3 ≤ p) :
    mat2Det p (tameMat3 p) = 1 ∧ HasExactOrder p (tameMat3 p) 3 := by
  have one : (1 : ℤ) % p = 1 := Int.emod_eq_of_lt (by decide) (by omega)
  have neg : (-1 : ℤ) % p = p - 1 := by
    rw [Int.neg_emod_eq_sub_emod, Int.emod_eq_of_lt (by omega) (by omega)]
  unfold tameMat3
  have h0 : mat2Pow p (mat2Mod p (0,-1,1,-1)) 0 = mat2Mod p (1,0,0,1) := rfl
  have h1 := step p 0 _ _ _ _ _ _ _ _ h0
  norm_num at h1
  have h2 := step p 1 _ _ _ _ _ _ _ _ h1
  norm_num at h2
  have h3 := step p 2 _ _ _ _ _ _ _ _ h2
  norm_num at h3
  refine ⟨?_, by decide, h3, ?_⟩
  · simp only [mat2Det,mat2Mod,det]
    norm_num
    all_goals exact one
  · intro k hk hk'
    interval_cases k <;> simp only [h1,h2] <;> simp only [mat2Id, mat2Mod, ne_eq, Prod.mk.injEq, one, neg, Int.zero_emod] <;> clear neg <;> omega

lemma tame4 (p : ℕ) (hp : 3 ≤ p) :
    mat2Det p (tameMat4 p) = 1 ∧ HasExactOrder p (tameMat4 p) 4 := by
  have one : (1 : ℤ) % p = 1 := Int.emod_eq_of_lt (by decide) (by omega)
  have neg : (-1 : ℤ) % p = p - 1 := by
    rw [Int.neg_emod_eq_sub_emod, Int.emod_eq_of_lt (by omega) (by omega)]
  unfold tameMat4
  have h0 : mat2Pow p (mat2Mod p (0,-1,1,0)) 0 = mat2Mod p (1,0,0,1) := rfl
  have h1 := step p 0 _ _ _ _ _ _ _ _ h0
  norm_num at h1
  have h2 := step p 1 _ _ _ _ _ _ _ _ h1
  norm_num at h2
  have h3 := step p 2 _ _ _ _ _ _ _ _ h2
  norm_num at h3
  have h4 := step p 3 _ _ _ _ _ _ _ _ h3
  norm_num at h4
  refine ⟨?_, by decide, h4, ?_⟩
  · simp only [mat2Det,mat2Mod,det]
    norm_num
    all_goals exact one
  · intro k hk hk'
    interval_cases k <;> simp only [h1,h2,h3] <;> simp only [mat2Id, mat2Mod, ne_eq, Prod.mk.injEq, one, neg, Int.zero_emod] <;> clear neg <;> omega

lemma tame6 (p : ℕ) (hp : 3 ≤ p) :
    mat2Det p (tameMat6 p) = 1 ∧ HasExactOrder p (tameMat6 p) 6 := by
  have one : (1 : ℤ) % p = 1 := Int.emod_eq_of_lt (by decide) (by omega)
  have neg : (-1 : ℤ) % p = p - 1 := by
    rw [Int.neg_emod_eq_sub_emod, Int.emod_eq_of_lt (by omega) (by omega)]
  unfold tameMat6
  have h0 : mat2Pow p (mat2Mod p (0,-1,1,1)) 0 = mat2Mod p (1,0,0,1) := rfl
  have h1 := step p 0 _ _ _ _ _ _ _ _ h0
  norm_num at h1
  have h2 := step p 1 _ _ _ _ _ _ _ _ h1
  norm_num at h2
  have h3 := step p 2 _ _ _ _ _ _ _ _ h2
  norm_num at h3
  have h4 := step p 3 _ _ _ _ _ _ _ _ h3
  norm_num at h4
  have h5 := step p 4 _ _ _ _ _ _ _ _ h4
  norm_num at h5
  have h6 := step p 5 _ _ _ _ _ _ _ _ h5
  norm_num at h6
  refine ⟨?_, by decide, h6, ?_⟩
  · simp only [mat2Det,mat2Mod,det]
    norm_num
    all_goals exact one
  · intro k hk hk'
    interval_cases k <;> simp only [h1,h2,h3,h4,h5] <;> simp only [mat2Id, mat2Mod, ne_eq, Prod.mk.injEq, one, neg, Int.zero_emod] <;> clear neg <;> omega

end OMA.Aux_mo_268591
open OMA.Aux_mo_268591

theorem OMA.solution : type_of% @OMA.S_mo_268591.main := by
  refine ⟨uni, index, ?_, ?_, ?_⟩
  · intro l v A B hp hl hv ha
    have h := valuation l v A B hp hl hv ha
    exact ⟨h, restricted v h⟩
  · intro p _ hp
    exact ⟨tame2 p hp, tame3 p hp, tame4 p hp, tame6 p hp⟩
  · refine ⟨?_, ?_, (uni 3 3 (Nat.prime_def.mp (by decide))).2.2.1 (by decide),
      (uni 7 3 (Nat.prime_def.mp (by decide))).2.2.2 (by decide), ?_⟩ <;>
      (try unfold IsValAt weierstrassD) <;> decide
