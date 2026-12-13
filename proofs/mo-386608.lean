import OMAStatements.S_mo_386608
import Mathlib

-- Problem: mo-386608
-- Upstream: https://mathoverflow.net/questions/386608
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_386608

theorem OMA.mz0 {L : Type} (zero : L) (add mul : L → L → L) (neg : L → L)
    (h1 : ∀ a b c, add (add a b) c = add a (add b c))
    (h3 : ∀ a, add zero a = a)
    (h4 : ∀ a, add (neg a) a = zero)
    (h8 : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)) (a : L) :
    mul a zero = zero := by
  have e : add (mul a zero) (mul a zero) = mul a zero := by rw [← h8, h3]
  calc mul a zero = add zero (mul a zero) := (h3 _).symm
    _ = add (add (neg (mul a zero)) (mul a zero)) (mul a zero) := by rw [h4]
    _ = add (neg (mul a zero)) (mul a zero) := by rw [h1, e]
    _ = zero := h4 _

def OMA.mkR (L : Type) (zero : L) (add mul : L → L → L) (neg : L → L)
    (h1 : ∀ a b c, add (add a b) c = add a (add b c))
    (h2 : ∀ a b, add a b = add b a)
    (h3 : ∀ a, add zero a = a)
    (h4 : ∀ a, add (neg a) a = zero)
    (h5 : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (h6 : ∀ a b, mul a b = mul b a)
    (h8 : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)) : NonUnitalCommRing L where
  add := add
  zero := zero
  neg := neg
  mul := mul
  add_assoc := h1
  zero_add := h3
  add_zero := fun a => (h2 a zero).trans (h3 a)
  add_comm := h2
  neg_add_cancel := h4
  nsmul := @nsmulRec L ⟨zero⟩ ⟨add⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := @zsmulRec L ⟨zero⟩ ⟨add⟩ ⟨neg⟩ (@nsmulRec L ⟨zero⟩ ⟨add⟩)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  mul_assoc := h5
  mul_comm := h6
  left_distrib := h8
  right_distrib := fun a b c => show mul (add a b) c = add (mul a c) (mul b c) by
    rw [h6 (add a b) c, h8, h6 c a, h6 c b]
  zero_mul := fun a => show mul zero a = zero by
    rw [h6]; exact OMA.mz0 zero add mul neg h1 h3 h4 h8 a
  mul_zero := fun a => OMA.mz0 zero add mul neg h1 h3 h4 h8 a

theorem OMA.core (L : Type) (zero : L) (add mul : L → L → L) (neg σ : L → L) (π : L)
    (h1 : ∀ a b c, add (add a b) c = add a (add b c))
    (h2 : ∀ a b, add a b = add b a)
    (h3 : ∀ a, add zero a = a)
    (h4 : ∀ a, add (neg a) a = zero)
    (h5 : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (h6 : ∀ a b, mul a b = mul b a)
    (h8 : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (s1 : ∀ a b, σ (add a b) = add (σ a) (σ b))
    (s2 : ∀ a b, σ (mul a b) = mul (σ a) (σ b))
    (s3 : ∀ a, σ (σ (σ a)) = a)
    (sπ : σ π = π) :
    (∀ x y z, cycMul add mul σ π (cycMul add mul σ π x y) z =
      cycMul add mul σ π x (cycMul add mul σ π y z)) ∧
    (∀ x y i j, cycMat mul σ π (cycMul add mul σ π x y) i j =
      matMul3 add mul (cycMat mul σ π x) (cycMat mul σ π y) i j) ∧
    (∀ x, σ (cycTrd add σ x) = cycTrd add σ x) ∧
    (∀ x y, cycTrd add σ (cycMul add mul σ π x y) = cycTrd add σ (cycMul add mul σ π y x)) ∧
    (∀ x, cycNrd add neg mul σ π x = matDet3 add neg mul (cycMat mul σ π x)) ∧
    (∀ x, σ (cycNrd add neg mul σ π x) = cycNrd add neg mul σ π x) ∧
    (∀ x y, cycNrd add neg mul σ π (cycMul add mul σ π x y) =
      mul (cycNrd add neg mul σ π x) (cycNrd add neg mul σ π y)) ∧
    (∀ x, cycMul add mul σ π x (cycAdj add neg mul σ π x) = cycEmbed zero (cycNrd add neg mul σ π x) ∧
      cycMul add mul σ π (cycAdj add neg mul σ π x) x = cycEmbed zero (cycNrd add neg mul σ π x)) ∧
    (∀ c x y, σ c = c →
      cycMul add mul σ π x (cycScale mul c y) = cycScale mul c (cycMul add mul σ π x y) ∧
      cycMul add mul σ π (cycScale mul c y) x = cycScale mul c (cycMul add mul σ π y x)) ∧
    (∀ a, mul a zero = zero) ∧ (∀ a, mul zero a = zero) ∧ (∀ a, add a zero = a) ∧
    σ zero = zero := by
  letI inst : NonUnitalCommRing L := OMA.mkR L zero add mul neg h1 h2 h3 h4 h5 h6 h8
  have hA : ∀ a b, add a b = a + b := fun _ _ => rfl
  have hM : ∀ a b, mul a b = a * b := fun _ _ => rfl
  have hN : ∀ a, neg a = -a := fun _ => rfl
  have hZ : zero = 0 := rfl
  have sA : ∀ a b, σ (a + b) = σ a + σ b := s1
  have sM : ∀ a b, σ (a * b) = σ a * σ b := s2
  have sZ : σ 0 = 0 := by
    have h := sA 0 0
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero (σ 0)).symm)
  have sN : ∀ a, σ (-a) = -σ a := fun a =>
    eq_neg_of_add_eq_zero_left (by rw [← sA, neg_add_cancel, sZ])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a => mul_zero a, fun a => zero_mul a,
    fun a => add_zero a, sZ⟩
  pick_goal 9
  · intro c x y hc
    simp only [cycMul, cycScale, Prod.mk.injEq, hA, hM, hN, hZ]
    try simp only [sA, sM, sN, sZ, s3, sπ, hc]
    repeat' refine And.intro ?_ ?_
    all_goals first
      | exact True.intro
      | (apply Unitization.inr_injective (R := ℤ)
         simp only [Unitization.inr_add, Unitization.inr_mul, Unitization.inr_neg,
           Unitization.inr_zero]
         ring)
  pick_goal 2
  · intro x y i j
    fin_cases i <;> fin_cases j <;>
    (simp only [cycMat, matMul3, cycMul, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, hA, hM, hN, hZ]
     try simp only [sA, sM, sN, sZ, s3, sπ]
     all_goals first
      | rfl
      | (apply Unitization.inr_injective (R := ℤ)
         simp only [Unitization.inr_add, Unitization.inr_mul, Unitization.inr_neg,
           Unitization.inr_zero]
         ring))
  all_goals
    intros
    simp only [cycMul, cycTrd, cycNrd, fieldNorm, matDet3, cycMat, cycAdj, cycEmbed,
      Prod.mk.injEq, hA, hM, hN, hZ]
    try simp only [sA, sM, sN, sZ, s3, sπ]
    repeat' refine And.intro ?_ ?_
    all_goals first
      | exact True.intro
      | (apply Unitization.inr_injective (R := ℤ)
         simp only [Unitization.inr_add, Unitization.inr_mul, Unitization.inr_neg,
           Unitization.inr_zero]
         ring)

theorem OMA.c3d (L : Type) (zero : L) (add mul : L → L → L) (neg σ : L → L) (π : L)
    (h1 : ∀ a b c, add (add a b) c = add a (add b c))
    (h2 : ∀ a b, add a b = add b a)
    (h3 : ∀ a, add zero a = a)
    (h4 : ∀ a, add (neg a) a = zero)
    (h5 : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (h6 : ∀ a b, mul a b = mul b a)
    (h8 : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (s1 : ∀ a b, σ (add a b) = add (σ a) (σ b))
    (s2 : ∀ a b, σ (mul a b) = mul (σ a) (σ b))
    (s3 : ∀ a, σ (σ (σ a)) = a)
    (sπ : σ π = π) :
      ∀ c x y z, σ c = c →
        altTrilinear add neg mul σ π (cycScale mul c x) y z =
          mul c (altTrilinear add neg mul σ π x y z) ∧
        altTrilinear add neg mul σ π x (cycScale mul c y) z =
          mul c (altTrilinear add neg mul σ π x y z) ∧
        altTrilinear add neg mul σ π x y (cycScale mul c z) =
          mul c (altTrilinear add neg mul σ π x y z) := by
  letI inst : NonUnitalCommRing L := OMA.mkR L zero add mul neg h1 h2 h3 h4 h5 h6 h8
  have hA : ∀ a b, add a b = a + b := fun _ _ => rfl
  have hM : ∀ a b, mul a b = a * b := fun _ _ => rfl
  have hN : ∀ a, neg a = -a := fun _ => rfl
  have hZ : zero = 0 := rfl
  have sA : ∀ a b, σ (a + b) = σ a + σ b := s1
  have sM : ∀ a b, σ (a * b) = σ a * σ b := s2
  have sZ : σ 0 = 0 := by
    have h := sA 0 0
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero (σ 0)).symm)
  have sN : ∀ a, σ (-a) = -σ a := fun a =>
    eq_neg_of_add_eq_zero_left (by rw [← sA, neg_add_cancel, sZ])
  · intro c x y z hc
    simp only [altTrilinear, OMA.S_mo_386608.killingForm, scaleSix, cycTrd, cycBracket, cycSub, cycAdd, cycNeg,
      cycMul, cycScale, Prod.mk.injEq, hA, hM, hN, hZ]
    try simp only [sA, sM, sN, sZ, s3, sπ, hc]
    repeat' refine And.intro ?_ ?_
    all_goals first
      | exact True.intro
      | (apply Unitization.inr_injective (R := ℤ)
         simp only [Unitization.inr_add, Unitization.inr_mul, Unitization.inr_neg,
           Unitization.inr_zero]
         ring)

theorem OMA.c3a (L : Type) (zero : L) (add mul : L → L → L) (neg σ : L → L) (π : L)
    (h1 : ∀ a b c, add (add a b) c = add a (add b c))
    (h2 : ∀ a b, add a b = add b a)
    (h3 : ∀ a, add zero a = a)
    (h4 : ∀ a, add (neg a) a = zero)
    (h5 : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (h6 : ∀ a b, mul a b = mul b a)
    (h8 : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (s1 : ∀ a b, σ (add a b) = add (σ a) (σ b))
    (s2 : ∀ a b, σ (mul a b) = mul (σ a) (σ b))
    (s3 : ∀ a, σ (σ (σ a)) = a)
    (sπ : σ π = π) :
    (∀ x y, cycTrd add σ (cycBracket add neg mul σ π x y) = zero) ∧
    (∀ x, cycBracket add neg mul σ π x x = cycZero zero) ∧
    (∀ x y, cycBracket add neg mul σ π x y = cycNeg neg (cycBracket add neg mul σ π y x)) := by
  letI inst : NonUnitalCommRing L := OMA.mkR L zero add mul neg h1 h2 h3 h4 h5 h6 h8
  have hA : ∀ a b, add a b = a + b := fun _ _ => rfl
  have hM : ∀ a b, mul a b = a * b := fun _ _ => rfl
  have hN : ∀ a, neg a = -a := fun _ => rfl
  have hZ : zero = 0 := rfl
  have sA : ∀ a b, σ (a + b) = σ a + σ b := s1
  have sM : ∀ a b, σ (a * b) = σ a * σ b := s2
  have sZ : σ 0 = 0 := by
    have h := sA 0 0
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero (σ 0)).symm)
  have sN : ∀ a, σ (-a) = -σ a := fun a =>
    eq_neg_of_add_eq_zero_left (by rw [← sA, neg_add_cancel, sZ])
  refine ⟨?_, ?_, ?_⟩
  all_goals
    intros
    simp only [cycTrd, cycBracket, cycSub, cycAdd, cycNeg,
      cycZero, cycMul, Prod.mk.injEq, hA, hM, hN, hZ]
    try simp only [sA, sM, sN, sZ, s3, sπ]
    repeat' refine And.intro ?_ ?_
    all_goals first
      | exact True.intro
      | (apply Unitization.inr_injective (R := ℤ)
         simp only [Unitization.inr_add, Unitization.inr_mul, Unitization.inr_neg,
           Unitization.inr_zero]
         ring)

theorem OMA.c3j (L : Type) (zero : L) (add mul : L → L → L) (neg σ : L → L) (π : L)
    (h1 : ∀ a b c, add (add a b) c = add a (add b c))
    (h2 : ∀ a b, add a b = add b a)
    (h3 : ∀ a, add zero a = a)
    (h4 : ∀ a, add (neg a) a = zero)
    (h5 : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (h6 : ∀ a b, mul a b = mul b a)
    (h8 : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (s1 : ∀ a b, σ (add a b) = add (σ a) (σ b))
    (s2 : ∀ a b, σ (mul a b) = mul (σ a) (σ b))
    (s3 : ∀ a, σ (σ (σ a)) = a)
    (sπ : σ π = π) :
    ∀ x y z, cycAdd add (cycAdd add (cycBracket add neg mul σ π x (cycBracket add neg mul σ π y z))
      (cycBracket add neg mul σ π y (cycBracket add neg mul σ π z x)))
      (cycBracket add neg mul σ π z (cycBracket add neg mul σ π x y)) = cycZero zero := by
  letI inst : NonUnitalCommRing L := OMA.mkR L zero add mul neg h1 h2 h3 h4 h5 h6 h8
  have hA : ∀ a b, add a b = a + b := fun _ _ => rfl
  have hM : ∀ a b, mul a b = a * b := fun _ _ => rfl
  have hN : ∀ a, neg a = -a := fun _ => rfl
  have hZ : zero = 0 := rfl
  have sA : ∀ a b, σ (a + b) = σ a + σ b := s1
  have sM : ∀ a b, σ (a * b) = σ a * σ b := s2
  have sZ : σ 0 = 0 := by
    have h := sA 0 0
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero (σ 0)).symm)
  have sN : ∀ a, σ (-a) = -σ a := fun a =>
    eq_neg_of_add_eq_zero_left (by rw [← sA, neg_add_cancel, sZ])
  intros
  simp only [cycBracket, cycSub, cycAdd, cycNeg,
    cycZero, cycMul, Prod.mk.injEq, hA, hM, hN, hZ]
  try simp only [sA, sM, sN, sZ, s3, sπ]
  repeat' refine And.intro ?_ ?_
  all_goals first
    | exact True.intro
    | (apply Unitization.inr_injective (R := ℤ)
       simp only [Unitization.inr_add, Unitization.inr_mul, Unitization.inr_neg,
         Unitization.inr_zero]
       ring)

theorem OMA.c3b (L : Type) (zero : L) (add mul : L → L → L) (neg σ : L → L) (π : L)
    (h1 : ∀ a b c, add (add a b) c = add a (add b c))
    (h2 : ∀ a b, add a b = add b a)
    (h3 : ∀ a, add zero a = a)
    (h4 : ∀ a, add (neg a) a = zero)
    (h5 : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (h6 : ∀ a b, mul a b = mul b a)
    (h8 : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (s1 : ∀ a b, σ (add a b) = add (σ a) (σ b))
    (s2 : ∀ a b, σ (mul a b) = mul (σ a) (σ b))
    (s3 : ∀ a, σ (σ (σ a)) = a)
    (sπ : σ π = π) :
    (∀ x y, σ (OMA.S_mo_386608.killingForm add mul σ π x y) =
      OMA.S_mo_386608.killingForm add mul σ π x y) ∧
    (∀ x y, OMA.S_mo_386608.killingForm add mul σ π x y =
      OMA.S_mo_386608.killingForm add mul σ π y x) ∧
    (∀ a z, OMA.S_mo_386608.killingForm add mul σ π (cycNeg neg a) z =
      neg (OMA.S_mo_386608.killingForm add mul σ π a z)) ∧
    (∀ x a, OMA.S_mo_386608.killingForm add mul σ π x (cycNeg neg a) =
      neg (OMA.S_mo_386608.killingForm add mul σ π x a)) ∧
    (∀ z, OMA.S_mo_386608.killingForm add mul σ π (cycZero zero) z = zero) ∧
    (∀ x, OMA.S_mo_386608.killingForm add mul σ π x (cycZero zero) = zero) := by
  letI inst : NonUnitalCommRing L := OMA.mkR L zero add mul neg h1 h2 h3 h4 h5 h6 h8
  have hA : ∀ a b, add a b = a + b := fun _ _ => rfl
  have hM : ∀ a b, mul a b = a * b := fun _ _ => rfl
  have hN : ∀ a, neg a = -a := fun _ => rfl
  have hZ : zero = 0 := rfl
  have sA : ∀ a b, σ (a + b) = σ a + σ b := s1
  have sM : ∀ a b, σ (a * b) = σ a * σ b := s2
  have sZ : σ 0 = 0 := by
    have h := sA 0 0
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero (σ 0)).symm)
  have sN : ∀ a, σ (-a) = -σ a := fun a =>
    eq_neg_of_add_eq_zero_left (by rw [← sA, neg_add_cancel, sZ])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intros
    simp only [OMA.S_mo_386608.killingForm, scaleSix, cycTrd, cycNeg,
      cycZero, cycMul, Prod.mk.injEq, hA, hM, hN, hZ]
    try simp only [sA, sM, sN, sZ, s3, sπ]
    repeat' refine And.intro ?_ ?_
    all_goals first
      | exact True.intro
      | (apply Unitization.inr_injective (R := ℤ)
         simp only [Unitization.inr_add, Unitization.inr_mul, Unitization.inr_neg,
           Unitization.inr_zero]
         ring)

theorem OMA.c3c (L : Type) (zero : L) (add mul : L → L → L) (neg σ : L → L) (π : L)
    (h1 : ∀ a b c, add (add a b) c = add a (add b c))
    (h2 : ∀ a b, add a b = add b a)
    (h3 : ∀ a, add zero a = a)
    (h4 : ∀ a, add (neg a) a = zero)
    (h5 : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (h6 : ∀ a b, mul a b = mul b a)
    (h8 : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (s1 : ∀ a b, σ (add a b) = add (σ a) (σ b))
    (s2 : ∀ a b, σ (mul a b) = mul (σ a) (σ b))
    (s3 : ∀ a, σ (σ (σ a)) = a)
    (sπ : σ π = π) :
    ∀ x y z, OMA.S_mo_386608.killingForm add mul σ π (cycBracket add neg mul σ π x y) z =
      OMA.S_mo_386608.killingForm add mul σ π x (cycBracket add neg mul σ π y z) := by
  letI inst : NonUnitalCommRing L := OMA.mkR L zero add mul neg h1 h2 h3 h4 h5 h6 h8
  have hA : ∀ a b, add a b = a + b := fun _ _ => rfl
  have hM : ∀ a b, mul a b = a * b := fun _ _ => rfl
  have hN : ∀ a, neg a = -a := fun _ => rfl
  have hZ : zero = 0 := rfl
  have sA : ∀ a b, σ (a + b) = σ a + σ b := s1
  have sM : ∀ a b, σ (a * b) = σ a * σ b := s2
  have sZ : σ 0 = 0 := by
    have h := sA 0 0
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero (σ 0)).symm)
  have sN : ∀ a, σ (-a) = -σ a := fun a =>
    eq_neg_of_add_eq_zero_left (by rw [← sA, neg_add_cancel, sZ])
  intros
  simp only [OMA.S_mo_386608.killingForm, scaleSix, cycTrd, cycBracket, cycSub, cycAdd, cycNeg,
    cycMul, hA, hM, hN, hZ]
  try simp only [sA, sM, sN, sZ, s3, sπ]
  apply Unitization.inr_injective (R := ℤ)
  simp only [Unitization.inr_add, Unitization.inr_mul, Unitization.inr_neg]
  ring

theorem OMA.core3 (L : Type) (zero : L) (add mul : L → L → L) (neg σ : L → L) (π : L)
    (h1 : ∀ a b c, add (add a b) c = add a (add b c))
    (h2 : ∀ a b, add a b = add b a)
    (h3 : ∀ a, add zero a = a)
    (h4 : ∀ a, add (neg a) a = zero)
    (h5 : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (h6 : ∀ a b, mul a b = mul b a)
    (h8 : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (s1 : ∀ a b, σ (add a b) = add (σ a) (σ b))
    (s2 : ∀ a b, σ (mul a b) = mul (σ a) (σ b))
    (s3 : ∀ a, σ (σ (σ a)) = a)
    (sπ : σ π = π) :
      let br := cycBracket add neg mul σ π
      let kf := OMA.S_mo_386608.killingForm add mul σ π
      let ω := altTrilinear add neg mul σ π
      (∀ x y, cycTrd add σ (br x y) = zero) ∧
      (∀ x, br x x = cycZero zero) ∧
      (∀ x y, br x y = cycNeg neg (br y x)) ∧
      (∀ x y z, cycAdd add (cycAdd add (br x (br y z)) (br y (br z x))) (br z (br x y)) =
        cycZero zero) ∧
      (∀ x y, σ (kf x y) = kf x y) ∧
      (∀ x y, kf x y = kf y x) ∧
      (∀ x y z, kf (br x y) z = kf x (br y z)) ∧
      (∀ x y z, σ (ω x y z) = ω x y z) ∧
      (∀ x z, ω x x z = zero) ∧
      (∀ x y, ω x y x = zero) ∧
      (∀ x y, ω y x x = zero) ∧
      (∀ x y z, ω y x z = neg (ω x y z) ∧ ω x z y = neg (ω x y z)) ∧
      (∀ c x y z, σ c = c →
        ω (cycScale mul c x) y z = mul c (ω x y z) ∧
        ω x (cycScale mul c y) z = mul c (ω x y z) ∧
        ω x y (cycScale mul c z) = mul c (ω x y z)) := by
  obtain ⟨P1, P2, P3⟩ := OMA.c3a L zero add mul neg σ π h1 h2 h3 h4 h5 h6 h8 s1 s2 s3 sπ
  have P4 := OMA.c3j L zero add mul neg σ π h1 h2 h3 h4 h5 h6 h8 s1 s2 s3 sπ
  obtain ⟨P5, P6, K1, K2, K3, K4⟩ := OMA.c3b L zero add mul neg σ π h1 h2 h3 h4 h5 h6 h8 s1 s2 s3 sπ
  have P7 := OMA.c3c L zero add mul neg σ π h1 h2 h3 h4 h5 h6 h8 s1 s2 s3 sπ
  have P13 := OMA.c3d L zero add mul neg σ π h1 h2 h3 h4 h5 h6 h8 s1 s2 s3 sπ
  dsimp only
  refine ⟨P1, P2, P3, P4, P5, P6, P7, fun x y z => P5 _ _, fun x z => ?_, fun x y => ?_,
    fun x y => ?_, fun x y z => ⟨?_, ?_⟩, P13⟩
  · simp only [altTrilinear]
    rw [P2, K3]
  · simp only [altTrilinear]
    rw [P7, P6, P7, P2, K4]
  · simp only [altTrilinear]
    rw [P7, P2, K4]
  · simp only [altTrilinear]
    rw [P3 y x, K1]
  · simp only [altTrilinear]
    rw [P7 x z y, P3 z y, K2, ← P7 x y z]

theorem OMA.valnz (L : Type) (zero one : L) (add mul : L → L → L) (neg inv σ : L → L) (π : L)
    (val : L → Int)
    (h1 : ∀ a b c, add (add a b) c = add a (add b c))
    (h2 : ∀ a b, add a b = add b a)
    (h3 : ∀ a, add zero a = a)
    (h4 : ∀ a, add (neg a) a = zero)
    (h5 : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (h6 : ∀ a b, mul a b = mul b a)
    (h7 : ∀ a, mul one a = a)
    (h8 : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (hinv : ∀ a, a ≠ zero → mul a (inv a) = one)
    (s1 : ∀ a b, σ (add a b) = add (σ a) (σ b))
    (s3 : ∀ a, σ (σ (σ a)) = a)
    (v1 : ∀ a b, a ≠ zero → b ≠ zero → val (mul a b) = val a + val b)
    (v2 : ∀ a, a ≠ zero → val (neg a) = val a)
    (v3 : ∀ a b, a ≠ zero → b ≠ zero → add a b ≠ zero → min (val a) (val b) ≤ val (add a b))
    (v4 : ∀ a, a ≠ zero → val (σ a) = val a)
    (hπ : π ≠ zero) (hp : val π % 3 = 1)
    (x : L × L × L) (hx : x ≠ cycZero zero) :
    cycNrd add neg mul σ π x ≠ zero := by
  letI inst : NonUnitalCommRing L := OMA.mkR L zero add mul neg h1 h2 h3 h4 h5 h6 h8
  have hA : ∀ a b, add a b = a + b := fun _ _ => rfl
  have hM : ∀ a b, mul a b = a * b := fun _ _ => rfl
  have hN : ∀ a, neg a = -a := fun _ => rfl
  have hZ : zero = 0 := rfl
  have sA : ∀ a b, σ (a + b) = σ a + σ b := s1
  have sZ : σ 0 = 0 := by
    have h := sA 0 0
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero (σ 0)).symm)
  have h7' : ∀ a, one * a = a := h7
  have hinv' : ∀ a : L, a ≠ 0 → a * inv a = one := hinv
  have vm : ∀ a b : L, a ≠ 0 → b ≠ 0 → val (a * b) = val a + val b := v1
  have vn : ∀ a : L, a ≠ 0 → val (-a) = val a := v2
  have vu : ∀ a b : L, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → min (val a) (val b) ≤ val (a + b) := v3
  have vσ : ∀ a : L, a ≠ 0 → val (σ a) = val a := v4
  have hπ' : π ≠ 0 := hπ
  have pm : ∀ a b : L, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := by
    intro a b ha hb hab
    apply hb
    calc b = one * b := (h7' b).symm
      _ = (a * inv a) * b := by rw [hinv' a ha]
      _ = inv a * (a * b) := by rw [mul_comm a (inv a), mul_assoc]
      _ = 0 := by rw [hab, mul_zero]
  have snz : ∀ a : L, a ≠ 0 → σ a ≠ 0 := fun a ha h => ha (by rw [← s3 a, h, sZ, sZ])
  have vσσ : ∀ a : L, a ≠ 0 → val (σ (σ a)) = val a := fun a ha => by
    rw [vσ _ (snz _ ha), vσ _ ha]
  have U : ∀ a b : L, a ≠ 0 → (b = 0 ∨ (b ≠ 0 ∧ val a < val b)) →
      a + b ≠ 0 ∧ val (a + b) = val a := by
    intro a b ha hb
    rcases hb with hb | ⟨hb, hlt⟩
    · rw [hb, add_zero]
      exact ⟨ha, rfl⟩
    · have hab : a + b ≠ 0 := by
        intro h
        have e1 : a = -b := eq_neg_of_add_eq_zero_left h
        have e2 := vn b hb
        rw [← e1] at e2
        omega
      refine ⟨hab, ?_⟩
      have u1 := vu a b ha hb hab
      have u2 := vu (a + b) (-b) hab (neg_ne_zero.mpr hb) (by rw [add_neg_cancel_right]; exact ha)
      rw [add_neg_cancel_right, vn b hb] at u2
      omega
  have Bs : ∀ (m : ℤ) (a b : L), (a = 0 ∨ (a ≠ 0 ∧ m < val a)) → (b = 0 ∨ (b ≠ 0 ∧ m < val b)) →
      (a + b = 0 ∨ (a + b ≠ 0 ∧ m < val (a + b))) := by
    intro m a b ha hb
    by_cases h : a + b = 0
    · exact Or.inl h
    · right
      refine ⟨h, ?_⟩
      rcases ha with ha | ⟨ha, ma⟩
      · rw [ha, zero_add] at h ⊢
        rcases hb with hb | ⟨_, mb⟩
        · exact absurd hb h
        · exact mb
      · rcases hb with hb | ⟨hb, mb⟩
        · rw [hb, add_zero]
          exact ma
        · have := vu a b ha hb h
          omega
  have key : ∀ a b c d : L, a ≠ 0 → (b = 0 ∨ (b ≠ 0 ∧ val a < val b)) →
      (c = 0 ∨ (c ≠ 0 ∧ val a < val c)) → (d = 0 ∨ (d ≠ 0 ∧ val a < val d)) →
      a + b + c + d ≠ 0 := by
    intro a b c d ha hb hc hd
    have e : a + b + c + d = a + (b + c + d) := by abel
    rw [e]
    exact (U a _ ha (Bs _ _ _ (Bs _ _ _ hb hc) hd)).1
  have F : ∀ (t0 t1 t2 E : L) (P0 P1 P2 : Prop), ¬ (P0 ∧ P1 ∧ P2) →
      ((P0 ∧ t0 = 0) ∨ (t0 ≠ 0 ∧ val t0 % 3 = 0)) →
      ((P1 ∧ t1 = 0) ∨ (t1 ≠ 0 ∧ val t1 % 3 = 1)) →
      ((P2 ∧ t2 = 0) ∨ (t2 ≠ 0 ∧ val t2 % 3 = 2)) →
      (E = 0 ∨ (t0 ≠ 0 ∧ t1 ≠ 0 ∧ t2 ≠ 0 ∧ E ≠ 0 ∧ val t0 + val t1 + val t2 ≤ 3 * val E)) →
      t0 + t1 + t2 + -E ≠ 0 := by
    intro t0 t1 t2 E P0 P1 P2 hP H0 H1 H2 HE
    have p01 : t0 + t1 + t2 + -E = t1 + t0 + t2 + -E := by abel
    have p02 : t0 + t1 + t2 + -E = t2 + t0 + t1 + -E := by abel
    rcases H0 with ⟨p0, h0⟩ | ⟨h0, r0⟩ <;> rcases H1 with ⟨p1, h1⟩ | ⟨h1, r1⟩ <;>
      rcases H2 with ⟨p2, h2⟩ | ⟨h2, r2⟩ <;> rcases HE with hE | ⟨e0, e1, e2, hE, rE⟩
    all_goals first
      | exact absurd ⟨‹P0›, ‹P1›, ‹P2›⟩ hP
      | exact absurd h0 e0
      | exact absurd h1 e1
      | exact absurd h2 e2
      | skip
    all_goals rcases lt_trichotomy (val t0) (val t1) with c01 | c01 | c01 <;>
      rcases lt_trichotomy (val t0) (val t2) with c02 | c02 | c02 <;>
      rcases lt_trichotomy (val t1) (val t2) with c12 | c12 | c12
    all_goals first
      | exact key _ _ _ _ h0
          (by first | exact Or.inl ‹_› | exact Or.inr ⟨‹_›, by omega⟩)
          (by first | exact Or.inl ‹_› | exact Or.inr ⟨‹_›, by omega⟩)
          (by first | exact Or.inl (by rw [hE, neg_zero])
                    | exact Or.inr ⟨neg_ne_zero.mpr hE, by rw [vn _ hE]; omega⟩)
      | (rw [p01]
         exact key _ _ _ _ h1
          (by first | exact Or.inl ‹_› | exact Or.inr ⟨‹_›, by omega⟩)
          (by first | exact Or.inl ‹_› | exact Or.inr ⟨‹_›, by omega⟩)
          (by first | exact Or.inl (by rw [hE, neg_zero])
                    | exact Or.inr ⟨neg_ne_zero.mpr hE, by rw [vn _ hE]; omega⟩))
      | (rw [p02]
         exact key _ _ _ _ h2
          (by first | exact Or.inl ‹_› | exact Or.inr ⟨‹_›, by omega⟩)
          (by first | exact Or.inl ‹_› | exact Or.inr ⟨‹_›, by omega⟩)
          (by first | exact Or.inl (by rw [hE, neg_zero])
                    | exact Or.inr ⟨neg_ne_zero.mpr hE, by rw [vn _ hE]; omega⟩))
  have Nv : ∀ a : L, a ≠ 0 → a * (σ a * σ (σ a)) ≠ 0 ∧ val (a * (σ a * σ (σ a))) = 3 * val a := by
    intro a ha
    have g1 := snz a ha
    have g2 := snz _ g1
    refine ⟨pm _ _ ha (pm _ _ g1 g2), ?_⟩
    rw [vm _ _ ha (pm _ _ g1 g2), vm _ _ g1 g2, vσ _ g1, vσ _ ha]
    omega
  have V3 : ∀ a b c : L, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      a * (b * c) ≠ 0 ∧ val (a * (b * c)) = val a + val b + val c := by
    intro a b c ha hb hc
    refine ⟨pm _ _ ha (pm _ _ hb hc), ?_⟩
    rw [vm _ _ ha (pm _ _ hb hc), vm _ _ hb hc]
    omega
  obtain ⟨x0, x1, x2⟩ := x
  have hx' : ¬ (x0 = 0 ∧ x1 = 0 ∧ x2 = 0) := by
    rintro ⟨r0, r1, r2⟩
    exact hx (by rw [r0, r1, r2]; rfl)
  simp only [cycNrd, fieldNorm, hA, hM, hN, hZ]
  have pp : π * π ≠ 0 := pm _ _ hπ' hπ'
  refine F _ _ _ _ (x0 = 0) (x1 = 0) (x2 = 0) hx' ?_ ?_ ?_ ?_
  · by_cases h : x0 = 0
    · left
      exact ⟨h, by rw [h, zero_mul]⟩
    · right
      obtain ⟨a, b⟩ := Nv x0 h
      exact ⟨a, by rw [b]; omega⟩
  · by_cases h : x1 = 0
    · left
      exact ⟨h, by rw [h, zero_mul, mul_zero]⟩
    · right
      obtain ⟨a, b⟩ := Nv x1 h
      exact ⟨pm _ _ hπ' a, by rw [vm _ _ hπ' a, b]; omega⟩
  · by_cases h : x2 = 0
    · left
      exact ⟨h, by rw [h, zero_mul, mul_zero]⟩
    · right
      obtain ⟨a, b⟩ := Nv x2 h
      exact ⟨pm _ _ pp a, by rw [vm _ _ pp a, vm _ _ hπ' hπ', b]; omega⟩
  · by_cases g0 : x0 = 0
    · left
      simp only [g0, sZ, zero_mul, mul_zero, add_zero]
    by_cases g1 : x1 = 0
    · left
      simp only [g1, sZ, zero_mul, mul_zero, add_zero]
    by_cases g2 : x2 = 0
    · left
      simp only [g2, sZ, zero_mul, mul_zero, add_zero]
    obtain ⟨n0, w0⟩ := V3 x0 (σ x1) (σ (σ x2)) g0 (snz _ g1) (snz _ (snz _ g2))
    obtain ⟨n1, w1⟩ := V3 (σ x0) (σ (σ x1)) x2 (snz _ g0) (snz _ (snz _ g1)) g2
    obtain ⟨n2, w2⟩ := V3 (σ (σ x0)) x1 (σ x2) (snz _ (snz _ g0)) g1 (snz _ g2)
    rw [vσ _ g1, vσσ _ g2] at w0
    rw [vσ _ g0, vσσ _ g1] at w1
    rw [vσσ _ g0, vσ _ g2] at w2
    have hB := Bs (val x0 + val x1 + val x2 - 1) _ _
      (Bs (val x0 + val x1 + val x2 - 1) _ _ (Or.inr ⟨n0, by omega⟩) (Or.inr ⟨n1, by omega⟩))
      (Or.inr ⟨n2, by omega⟩)
    obtain ⟨a0', b0'⟩ := Nv x0 g0
    obtain ⟨a1', b1'⟩ := Nv x1 g1
    obtain ⟨a2', b2'⟩ := Nv x2 g2
    rcases hB with hB | ⟨hB, mB⟩
    · left
      rw [hB, mul_zero]
    · right
      refine ⟨a0', pm _ _ hπ' a1', pm _ _ pp a2', pm _ _ hπ' hB, ?_⟩
      rw [b0', vm _ _ hπ' a1', b1', vm _ _ pp a2', vm _ _ hπ' hπ', b2', vm _ _ hπ' hB]
      omega

def OMA.r2 (a : Int × Int × Int) : ZMod 2 × ZMod 2 × ZMod 2 :=
  ((a.1 : ZMod 2), (a.2.1 : ZMod 2), (a.2.2 : ZMod 2))

def OMA.addZ (a b : ZMod 2 × ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 × ZMod 2 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def OMA.negZ (a : ZMod 2 × ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 × ZMod 2 :=
  (-a.1, -a.2.1, -a.2.2)

def OMA.mulZ (a b : ZMod 2 × ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 × ZMod 2 :=
  let c0 := a.1 * b.1
  let c1 := a.1 * b.2.1 + a.2.1 * b.1
  let c2 := a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1
  let c3 := a.2.1 * b.2.2 + a.2.2 * b.2.1
  let c4 := a.2.2 * b.2.2
  (c0 + c3 - c4, c1 + 2 * c3 - c4, c2 - c3 + 3 * c4)

def OMA.sigZ (a : ZMod 2 × ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 × ZMod 2 :=
  (a.1 - 2 * a.2.1 + 3 * a.2.2, -a.2.2, a.2.1 - a.2.2)

theorem OMA.nrd_map {A B : Type} (addA mulA : A → A → A) (negA σA : A → A) (πA : A)
    (addB mulB : B → B → B) (negB σB : B → B) (f : A → B)
    (fa : ∀ a b, f (addA a b) = addB (f a) (f b)) (fm : ∀ a b, f (mulA a b) = mulB (f a) (f b))
    (fn : ∀ a, f (negA a) = negB (f a)) (fs : ∀ a, f (σA a) = σB (f a)) (x : A × A × A) :
    f (cycNrd addA negA mulA σA πA x) = cycNrd addB negB mulB σB (f πA) (f x.1, f x.2.1, f x.2.2) := by
  simp only [cycNrd, fieldNorm, fa, fm, fn, fs]

theorem OMA.z2key : ∀ a0 a1 a2 b0 b1 b2 c0 c1 c2 : ZMod 2,
    cycNrd OMA.addZ OMA.negZ OMA.mulZ OMA.sigZ (OMA.r2 (2, 0, 0))
      ((a0, a1, a2), (b0, b1, b2), (c0, c1, c2)) = (0, 0, 0) → a0 = 0 ∧ a1 = 0 ∧ a2 = 0 := by
  decide +kernel

theorem OMA.ev (a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℤ)
    (h : cycNrd addO7 negO7 mulO7 sigmaO7 (2, 0, 0) ((a0, a1, a2), (b0, b1, b2), (c0, c1, c2)) =
      (0, 0, 0)) : 2 ∣ a0 ∧ 2 ∣ a1 ∧ 2 ∣ a2 := by
  have h2 := congrArg OMA.r2 h
  rw [OMA.nrd_map addO7 mulO7 negO7 sigmaO7 (2, 0, 0) OMA.addZ OMA.mulZ OMA.negZ OMA.sigZ OMA.r2
    (fun a b => by simp only [OMA.r2, addO7, OMA.addZ, Int.cast_add])
    (fun a b => by simp only [OMA.r2, mulO7, OMA.mulZ]; push_cast; try rfl)
    (fun a => by simp only [OMA.r2, negO7, OMA.negZ, Int.cast_neg])
    (fun a => by simp only [OMA.r2, sigmaO7, OMA.sigZ]; push_cast; try rfl)] at h2
  have h3 := OMA.z2key (a0 : ZMod 2) (a1 : ZMod 2) (a2 : ZMod 2) (b0 : ZMod 2) (b1 : ZMod 2)
    (b2 : ZMod 2) (c0 : ZMod 2) (c1 : ZMod 2) (c2 : ZMod 2) (by
      simpa only [OMA.r2, Int.cast_zero] using h2)
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a0 2).mp h3.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd a1 2).mp h3.2.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd a2 2).mp h3.2.2⟩

theorem OMA.rot (a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℤ) :
    cycNrd addO7 negO7 mulO7 sigmaO7 (2, 0, 0) ((2 * a0, 2 * a1, 2 * a2), (b0, b1, b2), (c0, c1, c2)) =
    (2 * (cycNrd addO7 negO7 mulO7 sigmaO7 (2, 0, 0) ((b0, b1, b2), (c0, c1, c2), (a0, a1, a2))).1,
     2 * (cycNrd addO7 negO7 mulO7 sigmaO7 (2, 0, 0) ((b0, b1, b2), (c0, c1, c2), (a0, a1, a2))).2.1,
     2 * (cycNrd addO7 negO7 mulO7 sigmaO7 (2, 0, 0) ((b0, b1, b2), (c0, c1, c2), (a0, a1, a2))).2.2) := by
  simp only [cycNrd, fieldNorm, addO7, negO7, mulO7, sigmaO7, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem OMA.rot0 (a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℤ)
    (h : cycNrd addO7 negO7 mulO7 sigmaO7 (2, 0, 0)
      ((2 * a0, 2 * a1, 2 * a2), (b0, b1, b2), (c0, c1, c2)) = (0, 0, 0)) :
    cycNrd addO7 negO7 mulO7 sigmaO7 (2, 0, 0) ((b0, b1, b2), (c0, c1, c2), (a0, a1, a2)) =
      (0, 0, 0) := by
  rw [OMA.rot] at h
  simp only [Prod.mk.injEq] at h
  simp only [Prod.ext_iff]
  omega

theorem OMA.desc (k : ℕ) : ∀ a0 a1 a2 b0 b1 b2 c0 c1 c2 : ℤ,
    cycNrd addO7 negO7 mulO7 sigmaO7 (2, 0, 0) ((a0, a1, a2), (b0, b1, b2), (c0, c1, c2)) =
      (0, 0, 0) →
    (2 : ℤ) ^ k ∣ a0 ∧ (2 : ℤ) ^ k ∣ a1 ∧ (2 : ℤ) ^ k ∣ a2 ∧ (2 : ℤ) ^ k ∣ b0 ∧
    (2 : ℤ) ^ k ∣ b1 ∧ (2 : ℤ) ^ k ∣ b2 ∧ (2 : ℤ) ^ k ∣ c0 ∧ (2 : ℤ) ^ k ∣ c1 ∧
    (2 : ℤ) ^ k ∣ c2 := by
  induction k with
  | zero => intros; simp
  | succ k ih =>
    intro a0 a1 a2 b0 b1 b2 c0 c1 c2 h
    obtain ⟨⟨u0, rfl⟩, ⟨u1, rfl⟩, ⟨u2, rfl⟩⟩ := OMA.ev _ _ _ _ _ _ _ _ _ h
    have h' := OMA.rot0 _ _ _ _ _ _ _ _ _ h
    obtain ⟨⟨v0, rfl⟩, ⟨v1, rfl⟩, ⟨v2, rfl⟩⟩ := OMA.ev _ _ _ _ _ _ _ _ _ h'
    have h'' := OMA.rot0 _ _ _ _ _ _ _ _ _ h'
    obtain ⟨⟨w0, rfl⟩, ⟨w1, rfl⟩, ⟨w2, rfl⟩⟩ := OMA.ev _ _ _ _ _ _ _ _ _ h''
    have h3 := OMA.rot0 _ _ _ _ _ _ _ _ _ h''
    obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8⟩ := ih _ _ _ _ _ _ _ _ _ h3
    rw [pow_succ']
    exact ⟨mul_dvd_mul_left 2 d0, mul_dvd_mul_left 2 d1, mul_dvd_mul_left 2 d2,
      mul_dvd_mul_left 2 d3, mul_dvd_mul_left 2 d4, mul_dvd_mul_left 2 d5,
      mul_dvd_mul_left 2 d6, mul_dvd_mul_left 2 d7, mul_dvd_mul_left 2 d8⟩

theorem OMA.p4 : ∀ x : (Int × Int × Int) × (Int × Int × Int) × (Int × Int × Int),
    cycNrd addO7 negO7 mulO7 sigmaO7 (2, 0, 0) x = (0, 0, 0) → x = cycZero (0, 0, 0) := by
  rintro ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩, ⟨c0, c1, c2⟩⟩ h
  have lt2 : ∀ m : ℕ, m < 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ]; omega
  have Z : ∀ n : ℤ, (∀ k : ℕ, (2 : ℤ) ^ k ∣ n) → n = 0 := by
    intro n hn
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hn n.natAbs)
    rw [Int.natAbs_pow]
    exact lt2 _
  have D := fun k => OMA.desc k _ _ _ _ _ _ _ _ _ h
  simp only [cycZero, Prod.mk.injEq]
  exact ⟨⟨Z _ fun k => (D k).1, Z _ fun k => (D k).2.1, Z _ fun k => (D k).2.2.1⟩,
    ⟨Z _ fun k => (D k).2.2.2.1, Z _ fun k => (D k).2.2.2.2.1, Z _ fun k => (D k).2.2.2.2.2.1⟩,
    ⟨Z _ fun k => (D k).2.2.2.2.2.2.1, Z _ fun k => (D k).2.2.2.2.2.2.2.1,
      Z _ fun k => (D k).2.2.2.2.2.2.2.2⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_386608.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L zero one add mul neg σ π h1 h2 h3 h4 h5 h6 h7 h8 s0 s1 s2 s3 sπ
    obtain ⟨C1, C2, C3, C4, C5, C6, C7, C8, _, Z1, Z2, Z3, Z4⟩ :=
      OMA.core L zero add mul neg σ π h1 h2 h3 h4 h5 h6 h8 s1 s2 s3 sπ
    have h7r : ∀ a, mul a one = a := fun a => (h6 a one).trans (h7 a)
    dsimp only
    refine ⟨C1, fun x => ⟨?_, ?_⟩, ?_, fun l => ?_, C2, fun x y h => ?_, fun x => rfl, C3, C4, C5,
      C6, C7, C8⟩
    · simp only [cycMul, cycOne, h7, Z1, Z2, Z3, h3, Prod.mk.eta]
    · simp only [cycMul, cycOne, h7r, Z1, Z2, Z3, h3, Z4, s0, Prod.mk.eta]
    · simp only [cycMul, cycGen, cycEmbed, h7, h7r, Z1, Z2, Z3, h3, Z4, s0]
    · simp only [cycMul, cycGen, cycEmbed, h7, h7r, Z1, Z2, Z3, h3, Z4, s0]
    · have a := h ⟨0, by decide⟩ ⟨0, by decide⟩
      have b := h ⟨0, by decide⟩ ⟨1, by decide⟩
      have c := h ⟨0, by decide⟩ ⟨2, by decide⟩
      simp only [cycMat] at a b c
      exact Prod.ext a (Prod.ext b c)
  · intro L zero one add mul neg inv σ π val h1 h2 h3 h4 h5 h6 h7 h8 hinv _ s1 s2 s3 sπ v1 v2 v3 v4
      hπ hp x hx
    obtain ⟨_, _, _, _, _, C6, _, C8, C9, Z1, _, _, _⟩ :=
      OMA.core L zero add mul neg σ π h1 h2 h3 h4 h5 h6 h8 s1 s2 s3 sπ
    have hn := OMA.valnz L zero one add mul neg inv σ π val h1 h2 h3 h4 h5 h6 h7 h8 hinv s1 s3
      v1 v2 v3 v4 hπ hp x hx
    have h7r : ∀ a, mul a one = a := fun a => (h6 a one).trans (h7 a)
    have hs1 : σ one = one := by
      have key : ∀ a, mul (σ one) a = a := fun a => by
        rw [← s3 a, ← s2, h7]
      calc σ one = mul one (σ one) := (h7 _).symm
        _ = mul (σ one) one := h6 _ _
        _ = one := key one
    have hσn := C6 x
    have hadj := C8 x
    dsimp only
    generalize cycNrd add neg mul σ π x = n at hn hσn hadj ⊢
    have hin : mul (inv n) n = one := (h6 _ _).trans (hinv _ hn)
    have e1 : mul n (σ (inv n)) = one := by
      calc mul n (σ (inv n)) = mul (σ n) (σ (inv n)) := by rw [hσn]
        _ = σ (mul n (inv n)) := (s2 _ _).symm
        _ = σ one := by rw [hinv _ hn]
        _ = one := hs1
    have hsi : σ (inv n) = inv n := by
      calc σ (inv n) = mul one (σ (inv n)) := (h7 _).symm
        _ = mul (mul (inv n) n) (σ (inv n)) := by rw [hin]
        _ = mul (inv n) (mul n (σ (inv n))) := h5 _ _ _
        _ = mul (inv n) one := by rw [e1]
        _ = inv n := h7r _
    refine ⟨hn, ?_, ?_⟩
    · rw [(C9 _ _ _ hsi).1, hadj.1]
      simp only [cycScale, cycEmbed, cycOne, Z1, hin]
    · rw [(C9 _ _ _ hsi).2, hadj.2]
      simp only [cycScale, cycEmbed, cycOne, Z1, hin]
  · intro L zero add mul neg σ π h1 h2 h3 h4 h5 h6 h8 s1 s2 s3 sπ
    exact OMA.core3 L zero add mul neg σ π h1 h2 h3 h4 h5 h6 h8 s1 s2 s3 sπ
  · dsimp only
    refine ⟨?_, ?_, by decide +kernel, by decide +kernel, OMA.p4, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
    · rintro ⟨a0, a1, a2⟩
      simp only [sigmaO7, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> ring
    · rintro ⟨a0, a1, a2⟩ ⟨b0, b1, b2⟩
      simp only [sigmaO7, mulO7, Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> ring
