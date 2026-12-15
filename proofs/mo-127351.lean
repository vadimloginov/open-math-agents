import OMAStatements.S_mo_127351
import Mathlib

-- Problem: mo-127351
-- Upstream: https://mathoverflow.net/questions/127351
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_127351
open OMA.S_mo_127351
variable {W : WittRing} {p : Nat} (D : DieudonneMod W p)

lemma subeq (x y z : D.M) : D.add x (D.neg y) = z ↔ x = D.add z y := by
  constructor
  · rintro rfl
    rw [D.add_assoc, D.add_comm (D.neg y), D.add_neg, D.add_comm, D.zero_add]
  · intro h
    rw [h, D.add_assoc, D.add_neg, D.add_comm, D.zero_add]

lemma cancel (a b c : D.M) (h : D.add a b = D.add a c) : b = c := by
  rw [D.add_comm a b, D.add_comm a c] at h
  exact ((subeq D _ _ _).mpr h.symm).symm.trans ((subeq D _ _ _).mpr rfl)

lemma sz (a : W.R) : D.smul a D.zero = D.zero := by
  apply cancel D (D.smul a D.zero)
  rw [← D.smul_add, D.zero_add, D.add_comm, D.zero_add]

lemma sn (a : W.R) (x : D.M) : D.smul a (D.neg x) = D.neg (D.smul a x) := by
  apply cancel D (D.smul a x)
  rw [← D.smul_add, D.add_neg, sz, D.add_neg]

lemma pinj (t : IsPTorsionFree D) : Function.Injective (D.smul (W.ofNat p)) := by
  intro x y h
  have e := t (D.add x (D.neg y)) (by rw [D.smul_add, sn, h, D.add_neg])
  simpa only [D.zero_add] using (subeq D _ _ _).mp e

lemma inj (t : IsPTorsionFree D) : Function.Injective D.F ∧ Function.Injective D.V := by
  constructor
  · intro x y h
    apply pinj D t
    rw [← D.VF, ← D.VF, h]
  · intro x y h
    apply pinj D t
    rw [← D.FV, ← D.FV, h]

lemma once (x : D.M) : DivByPow D 1 x ↔ ∃ z, x = D.smul (W.ofNat p) z := by
  simp only [DivByPow, WittRing.pow, W.one_mul]

lemma step (n : Nat) (x : D.M) :
    D.smul (W.pow (W.ofNat p) (n+1)) x =
    D.smul (W.ofNat p) (D.smul (W.pow (W.ofNat p) n) x) := by
  rw [WittRing.pow, W.mul_comm, D.mul_smul]

lemma iteratePair (f g : D.M → D.M)
    (fg : ∀ x, f (g x) = D.smul (W.ofNat p) x)
    (gf : ∀ x, g (f x) = D.smul (W.ofNat p) x) (n : Nat) (x : D.M) :
    iterEnd f n (iterEnd g n x) = D.smul (W.pow (W.ofNat p) n) x := by
  have shift (k : Nat) (y : D.M) : iterEnd f k (f y) = f (iterEnd f k y) := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [iterEnd, ih]
  have commute (k : Nat) (y : D.M) :
      iterEnd f k (D.smul (W.ofNat p) y) = D.smul (W.ofNat p) (iterEnd f k y) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [iterEnd, ih]
      rw [← gf, fg]
  induction n with
  | zero => simp only [iterEnd, WittRing.pow, D.one_smul]
  | succ n ih =>
    rw [iterEnd, iterEnd, ← shift, fg, commute, ih, step]

variable {A B : DieudonneMod W p} (L : WLinearMap A B)

lemma mz : L.toFun A.zero = B.zero := by
  apply cancel B (L.toFun A.zero)
  rw [← L.map_add, A.zero_add, B.add_comm, B.zero_add]

lemma mn (x : A.M) : L.toFun (A.neg x) = B.neg (L.toFun x) := by
  apply cancel B (L.toFun x)
  rw [← L.map_add, A.add_neg, mz, B.add_neg]

lemma reflectPow (t : IsPTorsionFree B)
    (h : ∀ x, DivByPow B 1 (L.toFun x) → DivByPow A 1 x)
    (n : Nat) (x : A.M) (hx : DivByPow B n (L.toFun x)) : DivByPow A n x := by
  induction n generalizing x with
  | zero => exact ⟨x, (A.one_smul x).symm⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := hx
    rw [step] at hy
    obtain ⟨z, rfl⟩ := (once A x).mp (h x ((once B _).mpr ⟨_, hy⟩))
    rw [L.map_smul] at hy
    obtain ⟨w, hw⟩ := ih z ⟨y, pinj B t hy⟩
    exact ⟨w, by rw [step, hw]⟩

lemma liftSeries (hc : IsPAdicComplete A) (hs : IsPAdicSeparated B)
    (h : ∀ y, ∃ x, DivByPow B 1 (B.add y (B.neg (L.toFun x))))
    (y : B.M) : ∃ x, L.toFun x = y := by
  have digit (b : B.M) : ∃ a r, b = B.add (B.smul (W.ofNat p) r) (L.toFun a) := by
    obtain ⟨a, ha⟩ := h b
    obtain ⟨r, hr⟩ := (once B _).mp ha
    exact ⟨a, r, (subeq B _ _ _).mp hr⟩
  choose d nextR hd using digit
  let r := fun n => iterEnd nextR n y
  let c := fun n => d (r n)
  have expansion (n : Nat) :
      y = B.add (B.smul (W.pow (W.ofNat p) n) (r n)) (L.toFun (pPartialSum A c n)) := by
    induction n with
    | zero =>
      change y = B.add (B.smul W.one y) (L.toFun A.zero)
      rw [B.one_smul, mz, B.add_comm, B.zero_add]
    | succ n ih =>
      have e : r n = B.add (B.smul (W.ofNat p) (r (n+1))) (L.toFun (c n)) := hd _
      conv => lhs; rw [ih, e, B.smul_add, B.add_assoc]
      rw [pPartialSum, L.map_add, L.map_smul, WittRing.pow, B.mul_smul,
        B.add_comm (L.toFun (pPartialSum A c n))]
  obtain ⟨s, hs'⟩ := hc c
  refine ⟨s, ?_⟩
  have hz : B.add y (B.neg (L.toFun s)) = B.zero := by
    apply hs
    intro n
    obtain ⟨z, hz⟩ := hs' n
    have eq := congrArg L.toFun ((subeq A _ _ _).mp hz)
    rw [L.map_add, L.map_smul] at eq
    refine ⟨B.add (r n) (B.neg (L.toFun z)), (subeq B _ _ _).mpr ?_⟩
    rw [eq, B.smul_add, sn, ← B.add_assoc, B.add_assoc _ (B.neg _),
      B.add_comm (B.neg _), B.add_neg, B.add_comm _ B.zero, B.zero_add]
    exact expansion n
  simpa only [B.zero_add] using ((subeq B _ _ _).mp hz).symm

end OMA.Aux_mo_127351

open OMA.S_mo_127351 OMA.Aux_mo_127351

theorem OMA.solution : type_of% @OMA.S_mo_127351.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro W p D t
    obtain ⟨hf, hv⟩ := inj D t
    refine ⟨fun _ _ e => hf e, fun _ _ e => hv e, fun n x =>
      ⟨iteratePair D _ _ D.FV D.VF n x, iteratePair D _ _ D.VF D.FV n x⟩, ?_⟩
    intro x
    simp only [once]
    constructor
    · exact exists_congr fun y => by rw [← D.FV, hf.eq_iff]
    · exact exists_congr fun y => by rw [← D.VF, hv.eq_iff]
  · intro W p A B L t
    refine ⟨⟨?_, ?_⟩, ?_, liftSeries L⟩
    · intro h x
      apply (inj B t).1
      rw [← h, A.FV, L.map_smul, B.FV]
    · intro h x
      apply (inj B t).2
      rw [← h, A.VF, L.map_smul, B.VF]
    · intro hs h
      refine ⟨reflectPow L t h, ?_⟩
      intro x y he
      have hz : A.add x (A.neg y) = A.zero := by
        apply hs
        intro n
        apply reflectPow L t h
        exact ⟨B.zero, by rw [L.map_add, mn, he, B.add_neg, sz]⟩
      simpa only [A.zero_add] using (subeq A _ _ _).mp hz
  · intro W p D φ
    have hi : Function.Injective W.frob := Function.LeftInverse.injective W.frob_inv_left
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x y
      simp only [dualF, D.V_add, φ.map_add, W.frob_add]
    · intro a x
      simp only [dualF, D.V_smul, φ.map_smul, W.frob_mul, W.frob_inv_right]
    · intro x y
      apply hi
      simp only [dualV, W.frob_add, W.frob_inv_right, D.F_add, φ.map_add]
    · intro a x
      apply hi
      simp only [dualV, W.frob_mul, W.frob_inv_right, D.F_smul, φ.map_smul]
    · intro x
      simp only [W.frob_inv_right, W.frob_inv_left, D.FV, D.VF, φ.map_smul, and_self]
  · intro p _ v
    have recover (a b : Int) (h : p ∣ a - p * b) : p ∣ a := by
      simpa only [sub_add_cancel] using dvd_add h (dvd_mul_right p b)
    refine ⟨rfl, rfl, ⟨?_, ?_⟩, rfl, rfl, ⟨?_, ?_⟩⟩
    · rintro ⟨⟨h, _⟩, w, _, hw⟩
      exact ⟨h, recover _ w.2 hw⟩
    · rintro ⟨h, k⟩
      exact ⟨⟨h, dvd_mul_right _ _⟩, v, by simp [ordF], dvd_sub k (dvd_mul_right _ _)⟩
    · rintro ⟨_, h⟩
      exact ⟨(v.2, 0), dvd_sub h (dvd_mul_right _ _), by simp [ssF]⟩
    · rintro ⟨w, hw, _⟩
      exact ⟨dvd_mul_right _ _, recover _ w.2 hw⟩
