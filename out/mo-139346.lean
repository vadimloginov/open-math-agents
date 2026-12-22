import OMAStatements.S_mo_139346
import Mathlib
-- ID: mo-139346
-- UTC: 2026-12-22T12:09:10Z
-- SHA: ee3ac23cb2110d4650b8ac0c567cb3041132235e
-- Model: GPT-6

open OMA.S_mo_139346 Finset
set_option maxHeartbeats 16000000 in
theorem OMA.solution : type_of% @OMA.S_mo_139346.main := by
  have mulE {r} (x y : Fin r → ℤ) : expWt x * expWt y = expWt (x+y) := by
    simp [expWt, AddMonoidAlgebra.single_mul_single]
  have refE (R : RootPairing) i μ : reflOp R i (expWt μ) = expWt (reflWt R i μ) := by
    simp [reflOp, expWt, reflAddHom]
  have demE (R : RootPairing) i μ : demazureOp R i (expWt μ) = demazureBasis R i μ := by
    simp [demazureOp, expWt]
  have nz {r} (x : Fin r → ℤ) (hx : x ≠ 0) : 1 - expWt x ≠ 0 := by
    intro h
    have e : expWt (0 : Fin r → ℤ) = expWt x := sub_eq_zero.mp h
    have := congrArg (fun z : WeightRing r => z.coeff 0) e
    simp [expWt, Ne.symm hx] at this
  have formula (R : RootPairing) i (f : WeightRing R.r) :
      (1 - expWt (-R.α i)) * demazureOp R i f =
        f - expWt (-R.α i) * reflOp R i f := by
    induction f using AddMonoidAlgebra.induction_on with
    | add x y hx hy => rw [map_add, mul_add, hx, hy, map_add, mul_add]; abel
    | smul c x hx => rw [map_smul, mul_smul_comm, hx, map_zsmul, mul_smul_comm, smul_sub]
    | of μ =>
      change (1 - expWt (-R.α i)) * demazureOp R i (expWt μ) =
        expWt μ - expWt (-R.α i) * reflOp R i (expWt μ)
      rw [demE, refE, mulE]
      unfold reflWt demazureBasis
      dsimp only
      split
      · rw [mul_sum]
        let F := fun k : ℕ => expWt (μ - (k : ℤ) • R.α i)
        have tel (k : ℕ) : (1 - expWt (-R.α i)) * F k = F k - F (k+1) := by
          rw [sub_mul, one_mul]
          unfold F
          rw [mulE]
          congr 2
          push_cast
          rw [add_smul, one_smul]
          abel
        change ∑ k ∈ range ((R.pair i μ).toNat + 1), (1 - expWt (-R.α i)) * F k = _
        simp_rw [tel]
        rw [sum_range_sub']
        simp only [F, Nat.cast_zero, zero_smul, sub_zero, add_zero, Nat.cast_add, Nat.cast_one, one_smul, neg_smul, Int.toNat_of_nonneg (show 0 ≤ R.pair i μ by assumption), add_smul]
        congr 1 <;> abel
      · split
        · rename_i h
          rw [h]; simp
        · rw [mul_neg, mul_sum]
          let F := fun k : ℕ => expWt (μ + (k : ℤ) • R.α i)
          have tel (k : ℕ) : (1 - expWt (-R.α i)) * F (k+1) = F (k+1) - F k := by
            rw [sub_mul, one_mul]
            unfold F
            rw [mulE]
            congr 2
            push_cast
            rw [add_smul, one_smul]
            abel
          change -(∑ k ∈ range ((-R.pair i μ - 1).toNat), (1 - expWt (-R.α i)) * F (k+1)) = _
          simp_rw [tel]
          rw [sum_range_sub, neg_sub]
          simp only [F, Nat.cast_zero, zero_smul, sub_zero, add_zero, Nat.cast_add, Nat.cast_one, one_smul, neg_smul, Int.toNat_of_nonneg (show 0 ≤ -R.pair i μ - 1 by omega), sub_smul]
          congr 1 <;> abel
  have pairSub (R : RootPairing) i x y :
      R.pair i (x-y) = R.pair i x - R.pair i y := by
    rw [sub_eq_add_neg, ← neg_one_zsmul y, R.h_pair_add, R.h_pair_smul]; ring
  have inv (R : RootPairing) i (f : WeightRing R.r) : reflOp R i (reflOp R i f) = f := by
    induction f using AddMonoidAlgebra.induction_on with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | smul c x hx => rw [map_zsmul, map_zsmul, hx]
    | of μ =>
      change reflOp R i (reflOp R i (expWt μ)) = expWt μ
      rw [refE, refE]
      unfold reflWt
      rw [pairSub, R.h_pair_smul, R.h_pair_self, show R.pair i μ - R.pair i μ * 2 = -R.pair i μ by ring, neg_smul]
      simp
  have fixed (R : RootPairing) i (f : WeightRing R.r) :
      reflOp R i (demazureOp R i f) = demazureOp R i f := by
    have e := congrArg (reflOp R i) (formula R i f)
    rw [map_mul, map_sub, map_one, refE, map_sub, map_mul, refE, inv] at e
    have h : reflWt R i (-R.α i) = R.α i := by
      unfold reflWt
      rw [← neg_one_zsmul (R.α i), R.h_pair_smul, R.h_pair_self]
      module
    rw [h] at e
    have z : expWt (-R.α i) * expWt (R.α i) = 1 := by rw [mulE, neg_add_cancel]; rfl
    apply mul_left_cancel₀ (nz _ (neg_ne_zero.mpr (R.h_α_ne i)))
    rw [formula]
    linear_combination -expWt (-R.α i) * e + (f - reflOp R i (demazureOp R i f)) * z
  have idem (R : RootPairing) i (f : WeightRing R.r) :
      demazureOp R i (demazureOp R i f) = demazureOp R i f := by
    apply mul_left_cancel₀ (nz _ (neg_ne_zero.mpr (R.h_α_ne i)))
    rw [formula, fixed]; ring
  have proj (R : RootPairing) i (f g : WeightRing R.r) (h : reflOp R i f = f) :
      demazureOp R i (f*g) = f * demazureOp R i g := by
    apply mul_left_cancel₀ (nz _ (neg_ne_zero.mpr (R.h_α_ne i)))
    rw [formula, map_mul, h, mul_left_comm (1 - _) f, formula]; ring
  have cross (R : RootPairing) i j (h : R.pair i (R.α j) = -1) :
      reflOp R i (expWt (-R.α j)) = expWt (-R.α i) * expWt (-R.α j) := by
    rw [refE, mulE]
    unfold reflWt
    rw [← neg_one_zsmul (R.α j), R.h_pair_smul, h]
    congr 1; module
  have num (R : RootPairing) i j (f : WeightRing R.r)
      (h : R.pair j (R.α i) = -1) (k : R.pair i (R.α j) = -1) :
      ((1 - expWt (-R.α i)) * (1 - expWt (-R.α j)) * (1 - expWt (-R.α i - R.α j))) *
          demazureOp R i (demazureOp R j (demazureOp R i f)) = weylSumA2 R i j f := by
    let a := expWt (-R.α i)
    let b := expWt (-R.α j)
    let g := demazureOp R i f
    have e : reflOp R i (a*b) = b := by
      rw [show a*b = reflOp R i b from (cross R i j k).symm, inv]
    have p : reflOp R i ((1-b)*(1-a*b)) = (1-b)*(1-a*b) := by
      rw [map_mul, map_sub, map_one, map_sub, map_one, e, show reflOp R i b = a*b from cross R i j k, mul_comm]
    have u := formula R i f
    have v := congrArg (reflOp R j) u
    rw [map_mul, map_sub, map_one, cross R j i h, map_sub, map_mul, cross R j i h,
      mul_comm (expWt (-R.α j)) (expWt (-R.α i))] at v
    have w := congrArg (reflOp R i) v
    rw [map_mul, map_sub, map_one, e, map_sub, map_mul, e] at w
    have t : expWt (-R.α i - R.α j) = a*b := by rw [sub_eq_add_neg]; exact (mulE _ _).symm
    rw [t, mul_assoc (1 - expWt (-R.α i)), mul_assoc, ← proj R i _ _ p,
      mul_comm (1-b), mul_assoc, formula R j, formula R i, map_mul, map_sub, map_one, e,
      map_sub, fixed, map_mul, cross R i j k]
    unfold weylSumA2
    dsimp only [a,b,g] at *
    linear_combination u - expWt (-R.α j) * v + expWt (-R.α i)^2 * expWt (-R.α j) * w
  have braid (R : RootPairing) i j (f : WeightRing R.r)
      (h : R.pair j (R.α i) = -1) (k : R.pair i (R.α j) = -1) :
      reflOp R i (reflOp R j (reflOp R i f)) = reflOp R j (reflOp R i (reflOp R j f)) := by
    induction f using AddMonoidAlgebra.induction_on with
    | add x y hx hy => simp only [map_add, hx, hy]
    | smul c x hx => simp only [map_zsmul, hx]
    | of μ =>
      change reflOp R i (reflOp R j (reflOp R i (expWt μ))) = reflOp R j (reflOp R i (reflOp R j (expWt μ)))
      simp only [refE, reflWt, pairSub, R.h_pair_smul, R.h_pair_self, h, k]
      congr 1; module
  have longEq (R : RootPairing) i j (f : WeightRing R.r)
      (h : R.pair j (R.α i) = -1) (k : R.pair i (R.α j) = -1) :
      demazureOp R i (demazureOp R j (demazureOp R i f)) =
          demazureOp R j (demazureOp R i (demazureOp R j f)) := by
    have ne : -R.α i - R.α j ≠ 0 := by
      intro q
      have u := congrArg (R.pair i) q
      have z : R.pair i 0 = 0 := by simpa using R.h_pair_smul i 0 0
      rw [pairSub, ← neg_one_zsmul (R.α i), R.h_pair_smul, R.h_pair_self, z, k] at u
      norm_num at u
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (nz _ (neg_ne_zero.mpr (R.h_α_ne i)))
      (nz _ (neg_ne_zero.mpr (R.h_α_ne j)))) (nz _ ne))
    rw [num R i j f h k, mul_comm (1 - expWt (-R.α i)), show -R.α i - R.α j = -R.α j - R.α i by abel,
      num R j i f k h]
    unfold weylSumA2
    rw [braid R i j f h k]; ring
  have ortho (R : RootPairing) i j (h : R.pair i (R.α j) = 0) :
      reflOp R i (expWt (-R.α j)) = expWt (-R.α j) := by
    rw [refE]; unfold reflWt
    rw [← neg_one_zsmul (R.α j), R.h_pair_smul, h]; simp
  have comm (R : RootPairing) i j (f : WeightRing R.r)
      (h : R.pair j (R.α i) = 0) (k : R.pair i (R.α j) = 0) :
      demazureOp R i (demazureOp R j f) = demazureOp R j (demazureOp R i f) := by
    have sw : reflOp R i (reflOp R j f) = reflOp R j (reflOp R i f) := by
      induction f using AddMonoidAlgebra.induction_on with
      | add x y hx hy => simp only [map_add, hx, hy]
      | smul c x hx => simp only [map_zsmul, hx]
      | of μ =>
        change reflOp R i (reflOp R j (expWt μ)) = reflOp R j (reflOp R i (expWt μ))
        simp only [refE, reflWt, pairSub, R.h_pair_smul, h, k]
        congr 1; module
    have p : reflOp R i (1 - expWt (-R.α j)) = 1 - expWt (-R.α j) := by rw [map_sub,map_one,ortho R i j k]
    have q : reflOp R j (1 - expWt (-R.α i)) = 1 - expWt (-R.α i) := by rw [map_sub,map_one,ortho R j i h]
    apply mul_left_cancel₀ (mul_ne_zero (nz _ (neg_ne_zero.mpr (R.h_α_ne i))) (nz _ (neg_ne_zero.mpr (R.h_α_ne j))))
    rw [mul_assoc, ← proj R i _ _ p, formula, formula, mul_comm (1 - expWt (-R.α i)) (1 - expWt (-R.α j)),
      mul_assoc, ← proj R j _ _ q, formula, formula, map_sub, map_mul, ortho R i j k, sw, map_sub, map_mul, ortho R j i h]
    ring
  classical
  have join {B : Type} (f : B → Option B) {x y z : B} {m n : ℕ}
      (a : iterOpt f m x = some y) (b : iterOpt f n y = some z) :
      iterOpt f (m+n) x = some z := by
    induction m generalizing x with
    | zero => simp [iterOpt] at a; subst x; simpa
    | succ m ih =>
      rw [iterOpt] at a
      rw [Nat.succ_add, iterOpt]
      cases u : f x <;> simp [u] at a ⊢
      exact ih a
  have basic {R : RootPairing} {B : Type} [Fintype B] (C : KashiwaraCrystal R B) i (S : Finset B) :
      S ⊆ demazureSub C i S ∧ demazureSub C i (demazureSub C i S) = demazureSub C i S := by
    have inc (T : Finset B) : T ⊆ demazureSub C i T := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _,x,hx,0,rfl⟩
    refine ⟨inc _, Subset.antisymm ?_ (inc _)⟩
    intro x hx
    obtain ⟨_,y,hy,n,hn⟩ := mem_filter.mp hx
    obtain ⟨_,z,hz,m,hm⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_univ _,z,hz,m+n,join _ hm hn⟩
  have headEq {R : RootPairing} {B : Type} (C : KashiwaraCrystal R B) i x y (h : C.f i x = some y) :
      stringHead C i y = stringHead C i x := by
    have e := (C.h_ef i y x).mpr h
    unfold stringHead
    rw [C.h_eps_f i x y h, iterOpt, e]
    simp only [Option.bind_some]
    -- the fallback is irrelevant since the upward path exists
    have up (b : B) : ∃ t, iterOpt (C.e i) (C.eps i b) b = some t := by
      generalize hn : C.eps i b = n
      induction n generalizing b with
      | zero => exact ⟨b,rfl⟩
      | succ n ih =>
        rw [iterOpt]
        cases u : C.e i b with
        | none => have := (C.h_eps_zero i b).mp u; omega
        | some a =>
          have := C.h_eps_f i a b ((C.h_ef i b a).mp u)
          exact ih a (by omega)
    obtain ⟨t,ht⟩ := up x
    rw [ht]; rfl
  have back {R : RootPairing} {B : Type} (C : KashiwaraCrystal R B) i x :
      C.eps i (stringHead C i x) = 0 ∧
      iterOpt (C.f i) (C.eps i x) (stringHead C i x) = some x := by
    generalize hn : C.eps i x = n
    induction n generalizing x with
    | zero => simp [stringHead, hn, iterOpt]
    | succ n ih =>
      cases u : C.e i x with
      | none => have := (C.h_eps_zero i x).mp u; omega
      | some a =>
        have e := (C.h_ef i x a).mp u
        have := C.h_eps_f i a x e
        rw [headEq C i a x e]
        obtain ⟨p,q⟩ := ih a (by omega)
        exact ⟨p,join _ q (show iterOpt (C.f i) 1 a = some x by simp [iterOpt,e])⟩
  have path {R : RootPairing} {B : Type} (C : KashiwaraCrystal R B) i n x y
      (h : iterOpt (C.f i) n x = some y) :
      stringHead C i y = stringHead C i x ∧ C.eps i y = C.eps i x + n ∧
      C.phi i x = C.phi i y + n ∧ C.wt y = C.wt x - (n : ℤ) • R.α i := by
    induction n generalizing x with
    | zero => simp [iterOpt] at h; subst y; simp
    | succ n ih =>
      rw [iterOpt] at h
      cases u : C.f i x with
      | none => simp [u] at h
      | some a =>
        rw [u] at h
        obtain ⟨p,q,s,t⟩ := ih a h
        rw [p, headEq C i x a u, q, C.h_eps_f i x a u, C.h_phi_f i x a u, s, t, C.h_wt_f i x a u]
        refine ⟨rfl, by omega, by omega, ?_⟩
        push_cast; rw [add_smul, one_smul]; abel
  have selfH {R : RootPairing} {B : Type} (C : KashiwaraCrystal R B) i x
      (h : C.eps i x = 0) : stringHead C i x = x := by simp [stringHead,h,iterOpt]
  have close {R : RootPairing} {B : Type} [Fintype B] [DecidableEq B]
      (C : KashiwaraCrystal R B) i (S : Finset B) (h : HasStringProp C i S) x :
      x ∈ demazureSub C i S ↔ stringHead C i x ∈ S := by
    constructor
    · intro hx
      obtain ⟨_,y,hy,n,hn⟩ := mem_filter.mp hx
      rw [(path C i n y x hn).1]
      have m : y ∈ S ∩ iString C i y := by simp [iString,hy]
      rcases h y with e|e|e
      · simp [e] at m
      · exact (mem_inter.mp (show stringHead C i y ∈ S ∩ iString C i y by rw [e]; simp)).1
      · suffices m : stringHead C i y ∈ S ∩ iString C i y from (mem_inter.mp m).1
        rw [e]; simp [iString,selfH C i _ (back C i y).1]
    · intro hx
      exact mem_filter.mpr ⟨mem_univ _,_,hx,_,(back C i x).2⟩
  have fullChar {R : RootPairing} {B : Type} [Fintype B] [DecidableEq B]
      (C : KashiwaraCrystal R B) i x :
      crystalChar C (iString C i x) = demazureOp R i (expWt (C.wt (stringHead C i x))) := by
    let a := stringHead C i x
    have z : C.eps i a = 0 := (back C i x).1
    have pair : R.pair i (C.wt a) = (C.phi i a : ℤ) := by rw [← C.h_pair,z]; simp
    rw [demE]
    unfold demazureBasis
    change _ = if 0 ≤ R.pair i (C.wt a) then _ else _
    rw [pair, if_pos (by positivity), Int.toNat_natCast]
    have aux (y : B) (hy : y ∈ iString C i x) : iterOpt (C.f i) (C.eps i y) a = some y := by
      have t := (back C i y).2
      rw [(mem_filter.mp hy).2] at t
      exact t
    apply sum_bij (fun y _ => C.eps i y)
    · intro y hy
      have := (path C i _ a y (aux y hy)).2.2.1
      rw [mem_range]; omega
    · intro y hy t ht e
      have u := aux y hy
      rw [e, aux t ht] at u
      exact (Option.some.inj u).symm
    · intro n hn
      have go (k : ℕ) (b : B) (hk : k ≤ C.phi i b) : ∃ t, iterOpt (C.f i) k b = some t := by
        induction k generalizing b with
        | zero => exact ⟨_,rfl⟩
        | succ k ih =>
          rw [iterOpt]
          cases u : C.f i b with
          | none => have := (C.h_phi_zero i b).mp u; omega
          | some c =>
            have := C.h_phi_f i b c u
            exact ih c (by omega)
      obtain ⟨y,hy⟩ := go n a (by rw [mem_range] at hn; omega)
      obtain ⟨u,v,_⟩ := path C i _ a y hy
      exact ⟨y,mem_filter.mpr ⟨mem_univ _,u.trans (selfH C i a z)⟩,by omega⟩
    · intro y hy
      exact congrArg expWt (path C i _ a y (aux y hy)).2.2.2
  have step {R : RootPairing} {B : Type} [Fintype B] [DecidableEq B]
      (C : KashiwaraCrystal R B) i (S : Finset B) (h : HasStringProp C i S) :
      (∀ b : B, demazureSub C i S ∩ iString C i b = ∅ ∨
          demazureSub C i S ∩ iString C i b = iString C i b) ∧
        crystalChar C (demazureSub C i S) = demazureOp R i (crystalChar C S) := by
    have fiber (b : B) : demazureSub C i S ∩ iString C i b =
        if stringHead C i b ∈ S then iString C i b else ∅ := by
      ext y
      rw [mem_inter,close C i S h]
      split <;> simp only [iString,mem_filter,mem_univ,true_and,notMem_empty] <;> grind
    constructor
    · intro b; rw [fiber]; split <;> simp
    · have decomp (T : Finset B) : crystalChar C T =
          ∑ b : B, crystalChar C (T.filter fun x => stringHead C i x = b) :=
        (sum_fiberwise T (stringHead C i) (fun x => expWt (C.wt x))).symm
      rw [decomp, decomp S, map_sum]
      apply sum_congr rfl
      intro b _
      by_cases hb : ∃ x, stringHead C i x = b
      · obtain ⟨x,rfl⟩ := hb
        have eq (T : Finset B) : (T.filter fun y => stringHead C i y = stringHead C i x) =
            T ∩ iString C i x := by ext; simp [iString]
        rw [eq,eq,fiber]
        have m : stringHead C i x ∈ iString C i x := by
          simp [iString,selfH C i _ (back C i x).1]
        have mm : stringHead C i x ∈ S ↔ stringHead C i x ∈ S ∩ iString C i x := by simp [m]
        rcases h x with e|e|e
        · rw [e] at mm ⊢
          simp [show stringHead C i x ∉ S by simpa using mm, crystalChar]
        · rw [e] at mm ⊢
          rw [if_pos (mm.mpr (by simp)), fullChar]
          simp [crystalChar]
        · rw [e] at mm ⊢
          rw [if_pos (mm.mpr m), fullChar, idem]
      · push Not at hb
        simp [hb,crystalChar]
  have high {R : RootPairing} {B : Type} [Fintype B] [DecidableEq B]
      (C : KashiwaraCrystal R B) u (h : ∀ i, C.e i u = none) i : HasStringProp C i {u} := by
    intro b
    by_cases m : u ∈ iString C i b
    · right; left
      have e := (selfH C i u ((C.h_eps_zero i u).mp (h i))).symm.trans (mem_filter.mp m).2
      rw [← e]; ext; simp; grind
    · left; ext; simp; grind
  have chain {R : RootPairing} {B : Type} [Fintype B] [DecidableEq B]
      (C : KashiwaraCrystal R B) w S (h : StringChain C w S) :
      S ⊆ iterDemazureSub C w S ∧
        crystalChar C (iterDemazureSub C w S) = iterDemazureOp R w (crystalChar C S) := by
    induction w generalizing S with
    | nil => simp [iterDemazureSub,iterDemazureOp]
    | cons i w ih =>
      rw [StringChain] at h
      rw [iterDemazureSub,iterDemazureOp, ← (step C i S h.1).2]
      exact ⟨Subset.trans (basic C i S).1 (ih _ h.2).1,(ih _ h.2).2⟩
  have memD {R : RootPairing} {B : Type} [Fintype B] (C : KashiwaraCrystal R B) i S y :
      y ∈ demazureSub C i S ↔ ∃ x ∈ S, ∃ k, iterOpt (C.f i) k x = some y := by
    simp [demazureSub]
  have bad : ¬ HasStringProp sl2Crystal2 ⟨0, by decide⟩ ({⟨1,by decide⟩} : Finset (Fin 3)) ∧
      crystalChar sl2Crystal2
        (demazureSub sl2Crystal2 ⟨0, by decide⟩ ({⟨1, by decide⟩} : Finset (Fin 3))) ≠
      demazureOp sl2RootPairing ⟨0, by decide⟩
        (crystalChar sl2Crystal2 ({⟨1, by decide⟩} : Finset (Fin 3))) := by
    let i : Fin sl2RootPairing.r := ⟨0,by decide⟩
    constructor
    · intro h
      have m := (close sl2Crystal2 i {1} h 1).mp ((basic sl2Crystal2 i {1}).1 (mem_singleton_self _))
      have e : stringHead sl2Crystal2 i 1 = 0 := rfl
      rw [e] at m; simp at m
    · have eq : demazureSub sl2Crystal2 i {1} = {1,2} := by
        ext y
        constructor
        · intro hy
          obtain ⟨x,hx,n,hn⟩ := (memD _ _ _ _).mp hy
          rw [mem_singleton] at hx
          subst x
          have e := (path sl2Crystal2 i n 1 y hn).2.1
          change y.val = 1+n at e
          simp; omega
        · intro hy
          simp at hy
          rcases hy with rfl|rfl
          · exact (basic sl2Crystal2 i {1}).1 (mem_singleton_self _)
          · exact (memD _ _ _ _).mpr ⟨1,mem_singleton_self _,1,rfl⟩
      change crystalChar sl2Crystal2 (demazureSub sl2Crystal2 i {1}) ≠
        demazureOp sl2RootPairing i (crystalChar sl2Crystal2 {1})
      rw [eq,crystalChar,crystalChar,sum_insert (by decide),sum_singleton,sum_singleton,demE]
      have e : demazureBasis sl2RootPairing i (sl2Crystal2.wt 1) = expWt (sl2Crystal2.wt 1) := by
        unfold demazureBasis
        simp [show sl2RootPairing.pair i (sl2Crystal2.wt 1) = 0 by rfl]
      rw [e]
      intro h
      have z := add_left_cancel (h.trans (add_zero _).symm)
      have := congrArg (fun w : WeightRing sl2RootPairing.r => w.coeff (sl2Crystal2.wt 2)) z
      simp [expWt] at this
  have heads (a b : ℕ) (x : SL3Tab a b) :
      (stringHead (sl3Crystal a b) a2i0 x).val = (0,x.val.2.1,x.val.2.2) ∧
      (stringHead (sl3Crystal a b) a2i1 x).val = (x.val.1+x.val.2.1,0,min x.val.1 x.val.2.2) := by
    let C := sl3Crystal a b
    have ind (i : Fin a2RootPairing.r) (F : SL3Tab a b → ℕ × ℕ × ℕ)
        (base : ∀ t, C.eps i t = 0 → t.val = F t)
        (next : ∀ t u, C.e i t = some u → F u = F t) :
        (stringHead C i x).val = F x := by
      generalize hn : C.eps i x = n
      induction n generalizing x with
      | zero => rw [selfH C i x hn]; exact base x hn
      | succ n ih =>
        cases h : C.e i x with
        | none => have := (C.h_eps_zero i x).mp h; omega
        | some y =>
          have e := (C.h_ef i x y).mp h
          have := C.h_eps_f i y x e
          rw [headEq C i y x e,ih y (by omega),next x y h]
    constructor
    · apply ind a2i0 (fun t => (0,t.val.2.1,t.val.2.2))
      · rintro ⟨⟨x,y,z⟩,ht⟩ h
        change x = 0 at h
        simp [h]
      · intro t u h
        change sl3E0 a b t = some u at h
        unfold sl3E0 at h
        split at h
        · cases h; rfl
        · contradiction
    · apply ind a2i1 (fun t => (t.val.1+t.val.2.1,0,min t.val.1 t.val.2.2))
      · rintro ⟨⟨x,y,z⟩,ht⟩ h
        change y + (z-x) = 0 at h
        simp only [Prod.mk.injEq]; omega
      · intro t u h
        change sl3E1 a b t = some u at h
        unfold sl3E1 at h
        split at h
        · cases h; simp only [Prod.mk.injEq, min_def, eq_self, true_and, and_true] <;> split_ifs <;> omega
        · split at h
          · cases h; simp only [Prod.mk.injEq, min_def, eq_self, true_and, and_true] <;> split_ifs <;> omega
          · contradiction
  have criterion {R : RootPairing} {B : Type} [Fintype B] [DecidableEq B]
      (C : KashiwaraCrystal R B) i (S : Finset B)
      (test : ∀ x y, x ∈ S → stringHead C i x = stringHead C i y →
        stringHead C i x ∈ S ∧ (x = stringHead C i x ∨ y ∈ S)) : HasStringProp C i S := by
    intro b
    by_cases h : ∃ x ∈ S ∩ iString C i b, x ≠ stringHead C i b
    · obtain ⟨x,hx,ne⟩ := h
      obtain ⟨m,n⟩ := mem_inter.mp hx
      have e := (mem_filter.mp n).2
      right; right
      apply inter_eq_right.mpr
      intro y hy
      exact (test x y m (e.trans (mem_filter.mp hy).2.symm)).2.resolve_left (by rw [e]; exact ne)
    · push Not at h
      rcases (S ∩ iString C i b).eq_empty_or_nonempty with m|⟨x,m⟩
      · exact Or.inl m
      · right; left
        exact eq_singleton_iff_unique_mem.mpr ⟨by rw [← h x m]; exact m,h⟩
  refine ⟨fun R i f g => ⟨formula R i f, fixed R i f, idem R i f, proj R i f g⟩,
    fun R i j f => ⟨comm R i j f, fun h k => ⟨num R i j f h k,longEq R i j f h k⟩⟩,
    fun R B _ _ C => ⟨basic C,step C,high C,chain C⟩,bad,?_⟩
  intro a b
  let C := sl3Crystal a b
  let T : Finset (SL3Tab a b) := {sl3High a b}
  let U := univ.filter (fun t : SL3Tab a b => t.val.2.1 = 0 ∧ t.val.2.2 = 0)
  let V := univ.filter (fun t : SL3Tab a b => t.val.1 = 0 ∧ t.val.2.1 = 0)
  let W := univ.filter (fun t : SL3Tab a b => min t.val.1 t.val.2.2 = 0)
  let Z := univ.filter (fun t : SL3Tab a b => t.val.2.1 = 0)
  let A : Finset (SL3Tab a b) := univ
  have h0 (x : SL3Tab a b) : (stringHead C a2i0 x).val = (0,x.val.2.1,x.val.2.2) :=
    (heads a b x).1
  have h1 (x : SL3Tab a b) : (stringHead C a2i1 x).val =
      (x.val.1+x.val.2.1,0,min x.val.1 x.val.2.2) := (heads a b x).2
  have dirs (i : Fin a2RootPairing.r) : i = a2i0 ∨ i = a2i1 := by
    change Fin 2 at i
    fin_cases i
    · left; rfl
    · right; rfl
  have ht (x : SL3Tab a b) : x ∈ T ↔ x.val.1 = 0 ∧ x.val.2.1 = 0 ∧ x.val.2.2 = 0 := by
    rcases x with ⟨⟨x,y,z⟩,h⟩
    simp [T,sl3High,Subtype.ext_iff]
  have eqTab (x y : SL3Tab a b) : x = y ↔
      x.val.1 = y.val.1 ∧ x.val.2.1 = y.val.2.1 ∧ x.val.2.2 = y.val.2.2 := by
    simp only [Subtype.ext_iff,Prod.ext_iff]
  have pT0 : HasStringProp C a2i0 T := by
    apply criterion
    intro x y
    simp only [ht,U,V,W,Z,A,mem_filter,mem_univ,true_and,eqTab,h0,eq_self,and_true,or_true,true_or,iff_true,true_iff,min_def] <;> (try split_ifs) <;> omega
  have dT0 : demazureSub C a2i0 T = U := by
    ext x
    rw [close C a2i0 T pT0]
    simp only [ht,U,V,W,Z,A,mem_filter,mem_univ,true_and,h0,eq_self,and_true,or_true,true_or,iff_true,true_iff,min_def] <;> (try split_ifs) <;> omega
  have pT1 : HasStringProp C a2i1 T := by
    apply criterion
    intro x y
    simp only [ht,U,V,W,Z,A,mem_filter,mem_univ,true_and,eqTab,h1,eq_self,and_true,or_true,true_or,iff_true,true_iff,min_def] <;> (try split_ifs) <;> omega
  have dT1 : demazureSub C a2i1 T = V := by
    ext x
    rw [close C a2i1 T pT1]
    simp only [ht,U,V,W,Z,A,mem_filter,mem_univ,true_and,h1,eq_self,and_true,or_true,true_or,iff_true,true_iff,min_def] <;> (try split_ifs) <;> omega
  have pU0 : HasStringProp C a2i0 U := by
    apply criterion
    intro x y
    simp only [ht,U,V,W,Z,A,mem_filter,mem_univ,true_and,eqTab,h0,eq_self,and_true,or_true,true_or,iff_true,true_iff,min_def] <;> (try split_ifs) <;> omega
  have dU0 : demazureSub C a2i0 U = U := by
    ext x
    rw [close C a2i0 U pU0]
    simp only [ht,U,V,W,Z,A,mem_filter,mem_univ,true_and,h0,eq_self,and_true,or_true,true_or,iff_true,true_iff,min_def] <;> (try split_ifs) <;> omega
  have pU1 : HasStringProp C a2i1 U := by
    apply criterion
    intro x y
    simp only [ht,U,V,W,Z,A,mem_filter,mem_univ,true_and,eqTab,h1,eq_self,and_true,or_true,true_or,iff_true,true_iff,min_def] <;> (try split_ifs) <;> omega
  have dU1 : demazureSub C a2i1 U = W := by
    ext x
    rw [close C a2i1 U pU1]
    simp only [ht,U,V,W,Z,A,mem_filter,mem_univ,true_and,h1,eq_self,and_true,or_true,true_or,iff_true,true_iff,min_def] <;> (try split_ifs) <;> omega
  have pV0 : HasStringProp C a2i0 V := by
    apply criterion
    intro x y
    simp only [ht,U,V,W,Z,A,mem_filter,mem_univ,true_and,eqTab,h0,eq_self,and_true,or_true,true_or,iff_true,true_iff,min_def] <;> (try split_ifs) <;> omega
  have dV0 : demazureSub C a2i0 V = Z := by
    ext x
    rw [close C a2i0 V pV0]
    simp only [ht,U,V,W,Z,A,mem_filter,mem_univ,true_and,h0,eq_self,and_true,or_true,true_or,iff_true,true_iff,min_def] <;> (try split_ifs) <;> omega
  have pV1 : HasStringProp C a2i1 V := by
    apply criterion
    intro x y
    simp only [ht,U,V,W,Z,A,mem_filter,mem_univ,true_and,eqTab,h1,eq_self,and_true,or_true,true_or,iff_true,true_iff,min_def] <;> (try split_ifs) <;> omega
  have dV1 : demazureSub C a2i1 V = V := by
    ext x
    rw [close C a2i1 V pV1]
    simp only [ht,U,V,W,Z,A,mem_filter,mem_univ,true_and,h1,eq_self,and_true,or_true,true_or,iff_true,true_iff,min_def] <;> (try split_ifs) <;> omega
  have pW0 : HasStringProp C a2i0 W := by
    apply criterion
    intro x y
    simp only [ht,U,V,W,Z,A,mem_filter,mem_univ,true_and,eqTab,h0,eq_self,and_true,or_true,true_or,iff_true,true_iff,min_def] <;> (try split_ifs) <;> omega
  have dW0 : demazureSub C a2i0 W = A := by
    ext x
    rw [close C a2i0 W pW0]
    simp only [ht,U,V,W,Z,A,mem_filter,mem_univ,true_and,h0,eq_self,and_true,or_true,true_or,iff_true,true_iff,min_def] <;> (try split_ifs) <;> omega
  have pW1 : HasStringProp C a2i1 W := by
    apply criterion
    intro x y
    simp only [ht,U,V,W,Z,A,mem_filter,mem_univ,true_and,eqTab,h1,eq_self,and_true,or_true,true_or,iff_true,true_iff,min_def] <;> (try split_ifs) <;> omega
  have dW1 : demazureSub C a2i1 W = W := by
    ext x
    rw [close C a2i1 W pW1]
    simp only [ht,U,V,W,Z,A,mem_filter,mem_univ,true_and,h1,eq_self,and_true,or_true,true_or,iff_true,true_iff,min_def] <;> (try split_ifs) <;> omega
  have pZ0 : HasStringProp C a2i0 Z := by
    apply criterion
    intro x y
    simp only [ht,U,V,W,Z,A,mem_filter,mem_univ,true_and,eqTab,h0,eq_self,and_true,or_true,true_or,iff_true,true_iff,min_def] <;> (try split_ifs) <;> omega
  have dZ0 : demazureSub C a2i0 Z = Z := by
    ext x
    rw [close C a2i0 Z pZ0]
    simp only [ht,U,V,W,Z,A,mem_filter,mem_univ,true_and,h0,eq_self,and_true,or_true,true_or,iff_true,true_iff,min_def] <;> (try split_ifs) <;> omega
  have pZ1 : HasStringProp C a2i1 Z := by
    apply criterion
    intro x y
    simp only [ht,U,V,W,Z,A,mem_filter,mem_univ,true_and,eqTab,h1,eq_self,and_true,or_true,true_or,iff_true,true_iff,min_def] <;> (try split_ifs) <;> omega
  have dZ1 : demazureSub C a2i1 Z = A := by
    ext x
    rw [close C a2i1 Z pZ1]
    simp only [ht,U,V,W,Z,A,mem_filter,mem_univ,true_and,h1,eq_self,and_true,or_true,true_or,iff_true,true_iff,min_def] <;> (try split_ifs) <;> omega
  have allP (i) : HasStringProp C i A := by intro b; right; right; exact univ_inter _
  have pA0 := allP a2i0
  have pA1 := allP a2i1
  have dA0 : demazureSub C a2i0 A = A := Subset.antisymm (subset_univ _) (basic C _ A).1
  have dA1 : demazureSub C a2i1 A = A := Subset.antisymm (subset_univ _) (basic C _ A).1
  let good := fun S => S = T ∨ S = U ∨ S = V ∨ S = W ∨ S = Z ∨ S = A
  have stable (S) (hs : good S) i : HasStringProp C i S ∧ good (demazureSub C i S) := by
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases dirs i with rfl|rfl
    · exact ⟨pT0,Or.inr (Or.inl dT0)⟩
    · exact ⟨pT1,Or.inr (Or.inr (Or.inl dT1))⟩
    · exact ⟨pU0,Or.inr (Or.inl dU0)⟩
    · exact ⟨pU1,Or.inr (Or.inr (Or.inr (Or.inl dU1)))⟩
    · exact ⟨pV0,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl dV0))))⟩
    · exact ⟨pV1,Or.inr (Or.inr (Or.inl dV1))⟩
    · exact ⟨pW0,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (dW0)))))⟩
    · exact ⟨pW1,Or.inr (Or.inr (Or.inr (Or.inl dW1)))⟩
    · exact ⟨pZ0,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl dZ0))))⟩
    · exact ⟨pZ1,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (dZ1)))))⟩
    · exact ⟨pA0,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (dA0)))))⟩
    · exact ⟨pA1,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (dA1)))))⟩
  have go (w) S (hs : good S) : StringChain C w S ∧ good (iterDemazureSub C w S) := by
    induction w generalizing S with
    | nil => simp [StringChain,iterDemazureSub,hs]
    | cons i w ih =>
      rw [StringChain,iterDemazureSub]
      obtain ⟨p,q⟩ := stable S hs i
      exact ⟨⟨p,(ih _ q).1⟩,(ih _ q).2⟩
  have start : good T := Or.inl rfl
  have ch (w) : crystalChar C (iterDemazureSub C w T) =
      iterDemazureOp a2RootPairing w (expWt ![(a : ℤ),(b : ℤ)]) := by
    rw [(chain C w T (go w T start).1).2]
    have wt : C.wt (sl3High a b) = ![(a : ℤ),(b : ℤ)] := by
      simp [C,sl3Crystal,sl3High]; rfl
    simp [crystalChar,T,wt]
  have e : iterDemazureSub C [a2i0,a2i1,a2i0] T = univ := by
    simp only [iterDemazureSub,dT0,dU1,dW0]; rfl
  refine ⟨fun w i => (stable _ (go w T start).2 i).1,fun w => ⟨(go w T start).1,ch w⟩,e,?_,?_⟩
  · change iterDemazureSub C [a2i1,a2i0,a2i1] T = univ
    simp only [iterDemazureSub,dT1,dV0,dZ1]; rfl
  · have m := ch [a2i0,a2i1,a2i0]
    rw [e] at m
    change _ * crystalChar C univ = _
    rw [m]
    exact num a2RootPairing a2i0 a2i1 _ rfl rfl
