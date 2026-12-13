import OMAStatements.S_mo_50867
import Mathlib

-- Problem: mo-50867
-- Upstream: https://mathoverflow.net/questions/50867
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_50867

theorem OMA.mo50867_mulZero {R : Type} (radd rmul : R → R → R) (rneg : R → R) (rzero rone : R)
    (h : OMA.S_mo_50867.IsCommRing R radd rmul rneg rzero rone) (a : R) :
    rmul a rzero = rzero := by
  obtain ⟨hassoc, -, hzero, hneg, -, -, -, hd⟩ := h
  have h1 : radd (rmul a rzero) (rmul a rzero) = rmul a rzero := by rw [← hd, hzero]
  calc rmul a rzero = radd rzero (rmul a rzero) := (hzero _).symm
    _ = radd (radd (rneg (rmul a rzero)) (rmul a rzero)) (rmul a rzero) := by rw [hneg]
    _ = radd (rneg (rmul a rzero)) (radd (rmul a rzero) (rmul a rzero)) := hassoc _ _ _
    _ = radd (rneg (rmul a rzero)) (rmul a rzero) := by rw [h1]
    _ = rzero := hneg _

def OMA.mo50867Nsmul {R : Type} (radd : R → R → R) (rzero : R) : ℕ → R → R
  | 0, _ => rzero
  | n + 1, x => radd (OMA.mo50867Nsmul radd rzero n x) x

def OMA.mo50867Ring {R : Type} (radd rmul : R → R → R) (rneg : R → R) (rzero rone : R)
    (h : OMA.S_mo_50867.IsCommRing R radd rmul rneg rzero rone) : CommRing R where
  add := radd
  mul := rmul
  neg := rneg
  zero := rzero
  one := rone
  add_assoc := h.1
  zero_add := h.2.2.1
  add_zero := fun x => (h.2.1 x rzero).trans (h.2.2.1 x)
  add_comm := h.2.1
  neg_add_cancel := h.2.2.2.1
  mul_assoc := h.2.2.2.2.1
  one_mul := h.2.2.2.2.2.2.1
  mul_one := fun x => (h.2.2.2.2.2.1 x rone).trans (h.2.2.2.2.2.2.1 x)
  mul_comm := h.2.2.2.2.2.1
  left_distrib := h.2.2.2.2.2.2.2
  right_distrib := fun a b c => by
    show rmul (radd a b) c = radd (rmul a c) (rmul b c)
    rw [h.2.2.2.2.2.1, h.2.2.2.2.2.2.2, h.2.2.2.2.2.1 c a, h.2.2.2.2.2.1 c b]
  zero_mul := fun a => by
    show rmul rzero a = rzero
    rw [h.2.2.2.2.2.1]
    exact OMA.mo50867_mulZero radd rmul rneg rzero rone h a
  mul_zero := fun a => OMA.mo50867_mulZero radd rmul rneg rzero rone h a
  nsmul := OMA.mo50867Nsmul radd rzero
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := fun z x => match z with
    | Int.ofNat n => OMA.mo50867Nsmul radd rzero n x
    | Int.negSucc n => rneg (OMA.mo50867Nsmul radd rzero (n + 1) x)
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl

theorem OMA.mo50867_p1 {R V : Type}
    (radd rmul : R → R → R) (rneg : R → R) (rzero rone q : R)
    (vzero : V) (vadd : V → V → V) (vneg : V → V) (smul : R → V → V)
    (gmul : (Nat → V) → (Nat → V) → (Nat → V))
    (gone : Nat → V) (c0 : (Nat → V) → R)
    (hR : OMA.S_mo_50867.IsIntegralDomain R radd rmul rneg rzero rone)
    (hq : q ≠ rone)
    (hG : OMA.S_mo_50867.IsConnectedGradedDomain radd rmul rneg rzero rone vzero vadd vneg smul
      gmul gone c0)
    (A B C D : Nat → V)
    (hfA : OMA.S_mo_50867.HasFiniteSupport vzero A) (hfB : OMA.S_mo_50867.HasFiniteSupport vzero B)
    (hfC : OMA.S_mo_50867.HasFiniteSupport vzero C) (hfD : OMA.S_mo_50867.HasFiniteSupport vzero D)
    (hAB : ∀ m, gmul A B m = smul q (gmul B A m))
    (hAC : ∀ m, gmul A C m = smul q (gmul C A m))
    (hBD : ∀ m, gmul B D m = smul q (gmul D B m))
    (hCD : ∀ m, gmul C D m = smul q (gmul D C m))
    (hdet : ∀ m, vadd (gmul A D m) (vneg (smul q (gmul B C m))) = gone m) :
    (∀ m, 1 ≤ m → A m = vzero ∧ B m = vzero ∧ C m = vzero ∧ D m = vzero) ∧
    (((∀ m, B m = vzero) ∧ (∀ m, C m = vzero) ∧ rmul (c0 A) (c0 D) = rone) ∨
     ((∀ m, A m = vzero) ∧ (∀ m, D m = vzero) ∧ rneg (rmul q (rmul (c0 B) (c0 C))) = rone)) := by
  obtain ⟨hRc, h10, hdom⟩ := hR
  obtain ⟨hv0, hvneg, hvassoc, hsadd, hsmul, hsone, hsneg, htf, hc0one, hgone, hc0zero, hc0mul,
    hc0smul, hc0add, hc0neg, hlow1, hlow2, hzr, hzl, htop⟩ := hG
  letI : CommRing R := OMA.mo50867Ring radd rmul rneg rzero rone hRc
  haveI : NoZeroDivisors R := ⟨fun {a b} h => hdom a b h⟩
  have hq' : q ≠ 1 := hq
  have h10' : (1:R) ≠ 0 := h10
  have hidem : ∀ y, vadd y y = y → y = vzero := by
    intro y hy
    calc y = vadd vzero y := (hv0 y).symm
      _ = vadd (vadd (vneg y) y) y := by rw [hvneg]
      _ = vadd (vneg y) (vadd y y) := hvassoc _ _ _
      _ = vadd (vneg y) y := by rw [hy]
      _ = vzero := hvneg y
  have hvr : ∀ x, vadd x (vneg x) = vzero := by
    intro x
    apply hidem
    rw [hvassoc, ← hvassoc (vneg x) x (vneg x), hvneg, hv0]
  have hv0r : ∀ x, vadd x vzero = x := by
    intro x
    calc vadd x vzero = vadd x (vadd (vneg x) x) := by rw [hvneg]
      _ = vadd (vadd x (vneg x)) x := (hvassoc _ _ _).symm
      _ = x := by rw [hvr, hv0]
  have hs0 : ∀ v, smul rzero v = vzero := by
    intro v
    apply hidem
    rw [← hsadd, show radd rzero rzero = rzero from add_zero (0:R)]
  have hsz : ∀ r, smul r vzero = vzero := by
    intro r
    calc smul r vzero = smul r (smul rzero vzero) := by rw [hs0]
      _ = smul (rmul r rzero) vzero := (hsmul _ _ _).symm
      _ = smul rzero vzero := by rw [show rmul r rzero = rzero from mul_zero r]
      _ = vzero := hs0 _
  have hfix : ∀ s, s = smul q s → s = vzero := by
    intro s h
    have e : smul (radd (rneg q) rone) s = vzero := by
      rw [hsadd, hsneg, ← h, hsone, hvneg]
    rcases htf _ _ e with h1 | h1
    · have h1' : -q + 1 = (0:R) := h1
      exact absurd (by linear_combination -h1' : q = 1) hq'
    · exact h1
  have hqc : ∀ x y : R, x * y = q * (y * x) → x = 0 ∨ y = 0 := by
    intro x y h
    have h' : (1 - q) * (x * y) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h1 | h1
    · exact absurd (by linear_combination -h1 : q = 1) hq'
    · exact mul_eq_zero.mp h1
  have htopIdx : ∀ x : ℕ → V, x 0 ≠ vzero → OMA.S_mo_50867.HasFiniteSupport vzero x →
      ∃ d, x d ≠ vzero ∧ ∀ k, d < k → x k = vzero := by
    intro x hx0 hfin
    obtain ⟨N, hN⟩ := hfin
    induction N with
    | zero => exact ⟨0, hx0, hN⟩
    | succ n ih =>
      by_cases hxn : x (n + 1) = vzero
      · apply ih
        intro k hk
        rcases Nat.lt_or_ge (n + 1) k with h | h
        · exact hN k h
        · have hk' : k = n + 1 := by omega
          rw [hk']
          exact hxn
      · exact ⟨n + 1, hxn, hN⟩
  have crel : ∀ X Y : ℕ → V, (∀ m, gmul X Y m = smul q (gmul Y X m)) →
      c0 X * c0 Y = q * (c0 Y * c0 X) := by
    intro X Y hXY
    have e : gmul X Y = fun m => smul q (gmul Y X m) := funext hXY
    have h1 := congrArg c0 e
    rw [hc0mul X Y, hc0smul q (gmul Y X), hc0mul Y X] at h1
    exact h1
  have cAB := crel A B hAB
  have cAC := crel A C hAC
  have cBD := crel B D hBD
  have cdet : c0 A * c0 D + -(q * (c0 B * c0 C)) = 1 := by
    have e : (fun m => vadd (gmul A D m) (vneg (smul q (gmul B C m)))) = gone := funext hdet
    have h1 : c0 (fun m => vadd (gmul A D m) (vneg (smul q (gmul B C m)))) =
        radd (c0 (gmul A D)) (c0 (fun m => vneg (smul q (gmul B C m)))) := hc0add _ _
    have h2 : c0 (fun m => vneg (smul q (gmul B C m))) =
        rneg (c0 (fun m => smul q (gmul B C m))) := hc0neg _
    have h3 : c0 (fun m => smul q (gmul B C m)) = rmul q (c0 (gmul B C)) := hc0smul _ _
    rw [e, hc0one, h2, h3, hc0mul A D, hc0mul B C] at h1
    exact h1.symm
  have hkill : ∀ X Y : ℕ → V, c0 Y ≠ 0 →
      ((∀ m, gmul Y X m = smul q (gmul X Y m)) ∨ (∀ m, gmul X Y m = smul q (gmul Y X m))) →
      ∀ m, X m = vzero := by
    intro X Y hY hrel m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      have e1 : gmul Y X m = smul (c0 Y) (X m) := hlow1 Y X m ih
      have e2 : gmul X Y m = smul (c0 Y) (X m) := hlow2 Y X m ih
      have hs : smul (c0 Y) (X m) = smul q (smul (c0 Y) (X m)) := by
        rcases hrel with h | h
        · have := h m
          rw [e1, e2] at this
          exact this
        · have := h m
          rw [e1, e2] at this
          exact this
      rcases htf _ _ (hfix _ hs) with h | h
      · exact absurd h hY
      · exact h
  by_cases hA0 : c0 A = 0
  · have hBC : c0 B * c0 C ≠ 0 := by
      intro h
      apply h10'
      linear_combination -cdet + c0 D * hA0 - q * h
    have hB0 : c0 B ≠ 0 := left_ne_zero_of_mul hBC
    have hC0 : c0 C ≠ 0 := right_ne_zero_of_mul hBC
    have hAz : ∀ m, A m = vzero := hkill A B hB0 (Or.inr hAB)
    have hDz : ∀ m, D m = vzero := hkill D B hB0 (Or.inl hBD)
    have hdet' : ∀ m, vneg (smul q (gmul B C m)) = gone m := by
      intro m
      have h := hdet m
      rwa [hzl A D hAz m, hv0] at h
    have hB0' : B 0 ≠ vzero := fun h => hB0 ((hc0zero B).mpr h)
    have hC0' : C 0 ≠ vzero := fun h => hC0 ((hc0zero C).mpr h)
    obtain ⟨dB, hdB, hdB'⟩ := htopIdx B hB0' hfB
    obtain ⟨dC, hdC, hdC'⟩ := htopIdx C hC0' hfC
    have hne := htop B C dB dC hdB hdB' hdC hdC'
    have hsum : dB + dC = 0 := by
      by_contra hpos
      have h1 := hdet' (dB + dC)
      rw [hgone (dB + dC) (by omega), ← hsneg] at h1
      rcases htf _ _ h1 with h2 | h2
      · have h2' : -q = (0:R) := h2
        apply h10'
        linear_combination -cdet + c0 D * hA0 + c0 B * c0 C * h2'
      · exact hne h2
    refine ⟨fun m hm => ⟨hAz m, hdB' m (by omega), hdC' m (by omega), hDz m⟩,
      Or.inr ⟨hAz, hDz, ?_⟩⟩
    have : -(q * (c0 B * c0 C)) = (1:R) := by linear_combination cdet - c0 D * hA0
    exact this
  · have hB0 : c0 B = 0 := (hqc _ _ cAB).resolve_left hA0
    have hC0 : c0 C = 0 := (hqc _ _ cAC).resolve_left hA0
    have hAD : c0 A * c0 D = 1 := by linear_combination cdet + q * c0 C * hB0
    have hD0 : c0 D ≠ 0 := by
      intro h
      apply h10'
      rw [← hAD, h, mul_zero]
    have hBz : ∀ m, B m = vzero := hkill B A hA0 (Or.inl hAB)
    have hCz : ∀ m, C m = vzero := hkill C A hA0 (Or.inl hAC)
    have hdet' : ∀ m, gmul A D m = gone m := by
      intro m
      have h := hdet m
      rwa [hzl B C hBz m, ← hsneg, hsz, hv0r] at h
    have hA0' : A 0 ≠ vzero := fun h => hA0 ((hc0zero A).mpr h)
    have hD0' : D 0 ≠ vzero := fun h => hD0 ((hc0zero D).mpr h)
    obtain ⟨dA, hdA, hdA'⟩ := htopIdx A hA0' hfA
    obtain ⟨dD, hdD, hdD'⟩ := htopIdx D hD0' hfD
    have hne := htop A D dA dD hdA hdA' hdD hdD'
    have hsum : dA + dD = 0 := by
      by_contra hpos
      apply hne
      rw [hdet', hgone (dA + dD) (by omega)]
    exact ⟨fun m hm => ⟨hdA' m (by omega), hBz m, hCz m, hdD' m (by omega)⟩,
      Or.inl ⟨hBz, hCz, hAD⟩⟩

theorem OMA.mo50867_auxOne (g : ℕ → ℤ) (n k : ℕ) : polyMulAux polyOne g n k = g n := by
  induction k with
  | zero =>
    show (1:ℤ) * g n = g n
    simp
  | succ k ih =>
    show polyMulAux polyOne g n k + 0 * g (n - (k + 1)) = g n
    rw [ih]
    simp

theorem OMA.mo50867_auxZeroR (f : ℕ → ℤ) (n k : ℕ) : polyMulAux f polyZero n k = 0 := by
  induction k with
  | zero =>
    show f 0 * 0 = 0
    simp
  | succ k ih =>
    show polyMulAux f polyZero n k + f (k + 1) * 0 = 0
    rw [ih]
    simp

theorem OMA.mo50867_auxZeroL (g : ℕ → ℤ) (n k : ℕ) : polyMulAux polyZero g n k = 0 := by
  induction k with
  | zero =>
    show (0:ℤ) * g n = 0
    simp
  | succ k ih =>
    show polyMulAux polyZero g n k + 0 * g (n - (k + 1)) = 0
    rw [ih]
    simp

theorem OMA.mo50867_auxOneR (f : ℕ → ℤ) (n : ℕ) : ∀ k, k ≤ n →
    polyMulAux f polyOne n k = if k = n then f n else 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    rcases n with _ | m
    · show f 0 * 1 = if 0 = 0 then f 0 else 0
      simp
    · show f 0 * 0 = if 0 = m + 1 then f (m + 1) else 0
      simp
  | succ k ih =>
    intro hk
    show polyMulAux f polyOne n k + f (k + 1) * polyOne (n - (k + 1)) = _
    rw [ih (by omega), if_neg (by omega)]
    rcases Nat.lt_or_ge (k + 1) n with h | h
    · rw [if_neg (by omega)]
      obtain ⟨j, hj⟩ : ∃ j, n - (k + 1) = j + 1 := ⟨n - (k + 1) - 1, by omega⟩
      rw [hj]
      show (0:ℤ) + f (k + 1) * 0 = 0
      simp
    · have hn : n = k + 1 := by omega
      subst hn
      rw [Nat.sub_self, if_pos rfl]
      show (0:ℤ) + f (k + 1) * 1 = f (k + 1)
      simp

theorem OMA.mo50867_p4a_lo {R : Type} (radd rmul : R → R → R) (rneg : R → R)
    (rzero rone q qInv : R) (hR : OMA.S_mo_50867.IsCommRing R radd rmul rneg rzero rone)
    (hqi : rmul q qInv = rone) (i : ℕ) (hi : i < 5) (j : Fin 10) :
    delta2 radd rmul rneg rzero rone q qInv (det2Vec rneg rzero rone q) ⟨i, by omega⟩ j =
      rmul (det2Vec rneg rzero rone q ⟨i, by omega⟩) (det2Vec rneg rzero rone q j) := by
  letI : CommRing R := OMA.mo50867Ring radd rmul rneg rzero rone hR
  have eA : ∀ a b : R, radd a b = a + b := fun _ _ => rfl
  have eM : ∀ a b : R, rmul a b = a * b := fun _ _ => rfl
  have eN : ∀ a : R, rneg a = -a := fun _ => rfl
  have eZ : rzero = (0:R) := rfl
  have eO : rone = (1:R) := rfl
  have hqi' : q * qInv = 1 := hqi
  have d0 : ∀ h, det2Vec rneg rzero rone q ⟨0, h⟩ = rzero := fun _ => rfl
  have d1 : ∀ h, det2Vec rneg rzero rone q ⟨1, h⟩ = rzero := fun _ => rfl
  have d2 : ∀ h, det2Vec rneg rzero rone q ⟨2, h⟩ = rzero := fun _ => rfl
  have d3 : ∀ h, det2Vec rneg rzero rone q ⟨3, h⟩ = rone := fun _ => rfl
  have d4 : ∀ h, det2Vec rneg rzero rone q ⟨4, h⟩ = rzero := fun _ => rfl
  have d5 : ∀ h, det2Vec rneg rzero rone q ⟨5, h⟩ = rneg q := fun _ => rfl
  have d6 : ∀ h, det2Vec rneg rzero rone q ⟨6, h⟩ = rzero := fun _ => rfl
  have d7 : ∀ h, det2Vec rneg rzero rone q ⟨7, h⟩ = rzero := fun _ => rfl
  have d8 : ∀ h, det2Vec rneg rzero rone q ⟨8, h⟩ = rzero := fun _ => rfl
  have d9 : ∀ h, det2Vec rneg rzero rone q ⟨9, h⟩ = rzero := fun _ => rfl
  obtain ⟨j, hj⟩ := j
  interval_cases i <;> interval_cases j <;>
    simp only [delta2, d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, rsub] <;>
    simp only [eA, eM, eN, eZ, eO] <;>
    first | ring1 | linear_combination -hqi' | linear_combination hqi'

theorem OMA.mo50867_p4a_hi {R : Type} (radd rmul : R → R → R) (rneg : R → R)
    (rzero rone q qInv : R) (hR : OMA.S_mo_50867.IsCommRing R radd rmul rneg rzero rone)
    (hqi : rmul q qInv = rone) (i : ℕ) (hi : 5 ≤ i) (hi' : i < 10) (j : Fin 10) :
    delta2 radd rmul rneg rzero rone q qInv (det2Vec rneg rzero rone q) ⟨i, hi'⟩ j =
      rmul (det2Vec rneg rzero rone q ⟨i, hi'⟩) (det2Vec rneg rzero rone q j) := by
  letI : CommRing R := OMA.mo50867Ring radd rmul rneg rzero rone hR
  have eA : ∀ a b : R, radd a b = a + b := fun _ _ => rfl
  have eM : ∀ a b : R, rmul a b = a * b := fun _ _ => rfl
  have eN : ∀ a : R, rneg a = -a := fun _ => rfl
  have eZ : rzero = (0:R) := rfl
  have eO : rone = (1:R) := rfl
  have hqi' : q * qInv = 1 := hqi
  have d0 : ∀ h, det2Vec rneg rzero rone q ⟨0, h⟩ = rzero := fun _ => rfl
  have d1 : ∀ h, det2Vec rneg rzero rone q ⟨1, h⟩ = rzero := fun _ => rfl
  have d2 : ∀ h, det2Vec rneg rzero rone q ⟨2, h⟩ = rzero := fun _ => rfl
  have d3 : ∀ h, det2Vec rneg rzero rone q ⟨3, h⟩ = rone := fun _ => rfl
  have d4 : ∀ h, det2Vec rneg rzero rone q ⟨4, h⟩ = rzero := fun _ => rfl
  have d5 : ∀ h, det2Vec rneg rzero rone q ⟨5, h⟩ = rneg q := fun _ => rfl
  have d6 : ∀ h, det2Vec rneg rzero rone q ⟨6, h⟩ = rzero := fun _ => rfl
  have d7 : ∀ h, det2Vec rneg rzero rone q ⟨7, h⟩ = rzero := fun _ => rfl
  have d8 : ∀ h, det2Vec rneg rzero rone q ⟨8, h⟩ = rzero := fun _ => rfl
  have d9 : ∀ h, det2Vec rneg rzero rone q ⟨9, h⟩ = rzero := fun _ => rfl
  obtain ⟨j, hj⟩ := j
  interval_cases i <;> interval_cases j <;>
    simp only [delta2, d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, rsub] <;>
    simp only [eA, eM, eN, eZ, eO] <;>
    first | ring1 | linear_combination -hqi' | linear_combination hqi'

theorem OMA.mo50867_p4b {R : Type} (radd rmul : R → R → R) (rneg : R → R)
    (rzero rone q qInv : R) (hR : OMA.S_mo_50867.IsCommRing R radd rmul rneg rzero rone)
    (hqi : rmul q qInv = rone) (v : Fin 10 → R)
    (hv : harmonicFunctional radd rmul rneg q v = rzero) :
    (∀ j : Fin 10, harmonicFunctional radd rmul rneg q
        (fun i => delta2 radd rmul rneg rzero rone q qInv v i j) = rzero) ∧
    (∀ i : Fin 10, harmonicFunctional radd rmul rneg q
        (fun j => delta2 radd rmul rneg rzero rone q qInv v i j) = rzero) := by
    letI : CommRing R := OMA.mo50867Ring radd rmul rneg rzero rone hR
    have eA : ∀ a b : R, radd a b = a + b := fun _ _ => rfl
    have eM : ∀ a b : R, rmul a b = a * b := fun _ _ => rfl
    have eN : ∀ a : R, rneg a = -a := fun _ => rfl
    have eZ : rzero = (0:R) := rfl
    have eO : rone = (1:R) := rfl
    have hqi' : q * qInv = 1 := hqi
    · have hv' : v ⟨3, by decide⟩ - q * v ⟨5, by decide⟩ = 0 := hv
      refine ⟨fun j => ?_, fun i => ?_⟩
      · obtain ⟨j, hj⟩ := j
        interval_cases j <;> simp only [harmonicFunctional, rsub, delta2] <;>
          simp only [eA, eM, eN, eZ, eO] <;>
          first
            | ring1
            | linear_combination hv'
            | linear_combination -q * hv' - v ⟨5, by decide⟩ * hqi'
            | linear_combination -(v ⟨2, by decide⟩) * hqi'
            | linear_combination -(v ⟨6, by decide⟩) * hqi'
      · obtain ⟨i, hi⟩ := i
        interval_cases i <;> simp only [harmonicFunctional, rsub, delta2] <;>
          simp only [eA, eM, eN, eZ, eO] <;>
          first
            | ring1
            | linear_combination hv'
            | linear_combination -q * hv' - v ⟨5, by decide⟩ * hqi'
            | linear_combination -(v ⟨1, by decide⟩) * hqi'
            | linear_combination -(v ⟨8, by decide⟩) * hqi'
theorem OMA.mo50867_p4c {R : Type} (radd rmul : R → R → R) (rneg : R → R)
    (rzero rone q : R) (hR : OMA.S_mo_50867.IsCommRing R radd rmul rneg rzero rone) :
    (∀ inv1q2 : R, rmul inv1q2 (radd rone (rmul q q)) = rone →
          (∀ v : Fin 10 → R,
            let lam := rmul inv1q2 (harmonicFunctional radd rmul rneg q v)
            let w : Fin 10 → R := fun i =>
              rsub radd rneg (v i) (rmul lam (det2Vec rneg rzero rone q i))
            harmonicFunctional radd rmul rneg q w = rzero ∧
            (∀ i : Fin 10, radd (w i) (rmul lam (det2Vec rneg rzero rone q i)) = v i)) ∧
          (let s_ad := rmul inv1q2 q
           let s_bc := inv1q2
           let s_1 := rneg (rmul inv1q2 q)
           let s_vec : Fin 10 → R := fun i =>
             if i = ⟨3, by decide⟩ then s_ad else if i = ⟨5, by decide⟩ then s_bc else rzero
           harmonicFunctional radd rmul rneg q s_vec = rzero ∧
           radd s_1 (eps2 radd s_vec) = rzero ∧
           radd s_1 s_ad = rzero ∧
           radd (rmul q s_ad) s_bc = rone)) := by
    letI : CommRing R := OMA.mo50867Ring radd rmul rneg rzero rone hR
    have eA : ∀ a b : R, radd a b = a + b := fun _ _ => rfl
    have eM : ∀ a b : R, rmul a b = a * b := fun _ _ => rfl
    have eN : ∀ a : R, rneg a = -a := fun _ => rfl
    have eZ : rzero = (0:R) := rfl
    have eO : rone = (1:R) := rfl
    have d3 : ∀ h, det2Vec rneg rzero rone q ⟨3, h⟩ = rone := fun _ => rfl
    have d5 : ∀ h, det2Vec rneg rzero rone q ⟨5, h⟩ = rneg q := fun _ => rfl
    · intro inv1q2 hinv
      have hinv' : inv1q2 * (1 + q * q) = 1 := hinv
      refine ⟨fun v => ?_, ?_⟩
      · simp only [harmonicFunctional, rsub]
        refine ⟨?_, fun i => ?_⟩
        · simp only [d3, d5]
          simp only [eA, eM, eN, eZ, eO]
          linear_combination -(v ⟨3, by decide⟩ - q * v ⟨5, by decide⟩) * hinv'
        · simp only [eA, eM, eN]
          ring1
      · dsimp only
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [harmonicFunctional, rsub, eA, eM, eN, eZ, eO] <;> ring1
        · simp [eps2, eA, eM, eN, eZ, eO] <;> ring1
        · simp [eA, eM, eN, eZ, eO] <;> ring1
        · simp only [eA, eM, eN, eZ, eO]
          linear_combination hinv'

theorem OMA.mo50867_p4d {R : Type} (radd rmul : R → R → R) (rneg : R → R)
    (rzero rone q qInv : R) (hR : OMA.S_mo_50867.IsCommRing R radd rmul rneg rzero rone)
    (hqi : rmul q qInv = rone) :
    (radd rone (rmul q q) = rzero → rone ≠ rzero →
          ¬ ∃ ψ : (Fin 10 → R) → R,
              (∀ u v, ψ (fun i => radd (u i) (v i)) = radd (ψ u) (ψ v)) ∧
              (∀ c u, ψ (fun i => rmul c (u i)) = rmul c (ψ u)) ∧
              ψ (det2Vec rneg rzero rone q) = rone ∧
              (∀ v, ψ v = rzero →
                ∀ i : Fin 10, ψ (fun j => delta2 radd rmul rneg rzero rone q qInv v i j) = rzero)) := by
    letI : CommRing R := OMA.mo50867Ring radd rmul rneg rzero rone hR
    have eA : ∀ a b : R, radd a b = a + b := fun _ _ => rfl
    have eM : ∀ a b : R, rmul a b = a * b := fun _ _ => rfl
    have eN : ∀ a : R, rneg a = -a := fun _ => rfl
    have eZ : rzero = (0:R) := rfl
    have eO : rone = (1:R) := rfl
    have hqi' : q * qInv = 1 := hqi
    have d0 : ∀ h, det2Vec rneg rzero rone q ⟨0, h⟩ = rzero := fun _ => rfl
    have d1 : ∀ h, det2Vec rneg rzero rone q ⟨1, h⟩ = rzero := fun _ => rfl
    have d2 : ∀ h, det2Vec rneg rzero rone q ⟨2, h⟩ = rzero := fun _ => rfl
    have d3 : ∀ h, det2Vec rneg rzero rone q ⟨3, h⟩ = rone := fun _ => rfl
    have d4 : ∀ h, det2Vec rneg rzero rone q ⟨4, h⟩ = rzero := fun _ => rfl
    have d5 : ∀ h, det2Vec rneg rzero rone q ⟨5, h⟩ = rneg q := fun _ => rfl
    have d6 : ∀ h, det2Vec rneg rzero rone q ⟨6, h⟩ = rzero := fun _ => rfl
    have d7 : ∀ h, det2Vec rneg rzero rone q ⟨7, h⟩ = rzero := fun _ => rfl
    have d8 : ∀ h, det2Vec rneg rzero rone q ⟨8, h⟩ = rzero := fun _ => rfl
    have d9 : ∀ h, det2Vec rneg rzero rone q ⟨9, h⟩ = rzero := fun _ => rfl
    · intro hq2 h10 hψ
      obtain ⟨ψ, hadd, hsmul, hdet, hker⟩ := hψ
      have hq2' : 1 + q * q = 0 := hq2
      have h10' : (1:R) ≠ 0 := h10
      obtain ⟨e3, he3⟩ : ∃ e : Fin 10 → R, e = basis10 rzero rone ⟨3, by decide⟩ := ⟨_, rfl⟩
      obtain ⟨e5, he5⟩ : ∃ e : Fin 10 → R, e = basis10 rzero rone ⟨5, by decide⟩ := ⟨_, rfl⟩
      have lin : ∀ a b : R, ψ (fun j => radd (rmul a (e3 j)) (rmul b (e5 j))) =
          radd (rmul a (ψ e3)) (rmul b (ψ e5)) := by
        intro a b
        have h1 : ψ (fun j => radd (rmul a (e3 j)) (rmul b (e5 j))) =
            radd (ψ (fun j => rmul a (e3 j))) (ψ (fun j => rmul b (e5 j))) := hadd _ _
        rw [h1, hsmul a e3, hsmul b e5]
      have hdetv : det2Vec rneg rzero rone q =
          fun j => radd (rmul rone (e3 j)) (rmul (rneg q) (e5 j)) := by
        funext x
        obtain ⟨j, hj⟩ := x
        interval_cases j <;> simp only [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9] <;>
          simp [he3, he5, basis10] <;>
          simp only [eA, eM, eN, eZ, eO] <;> ring1
      have hd1 := lin rone (rneg q)
      rw [← hdetv, hdet] at hd1
      have hv : ψ (fun j => radd (rmul (ψ e5) (e3 j)) (rmul (rneg (ψ e3)) (e5 j))) = rzero := by
        rw [lin]
        simp only [eA, eM, eN, eZ]
        ring1
      have hrow := hker _ hv ⟨5, by decide⟩
      have hrowv : (fun j => delta2 radd rmul rneg rzero rone q qInv
          (fun j => radd (rmul (ψ e5) (e3 j)) (rmul (rneg (ψ e3)) (e5 j))) ⟨5, by decide⟩ j) =
          fun j => radd (rmul (rneg (ψ e3)) (e3 j))
            (rmul (radd (ψ e5) (rneg (rmul (radd qInv (rneg q)) (ψ e3)))) (e5 j)) := by
        funext x
        obtain ⟨j, hj⟩ := x
        interval_cases j <;> simp [delta2, rsub, he3, he5, basis10] <;>
          simp only [eA, eM, eN, eZ, eO] <;> ring1
      rw [hrowv, lin] at hrow
      have hd1' : 1 * ψ e3 + -q * ψ e5 = 1 := hd1.symm
      have hrow' : -ψ e3 * ψ e3 + (ψ e5 + -((qInv + -q) * ψ e3)) * ψ e5 = 0 := hrow
      apply h10'
      linear_combination (-1 : R) * hrow' - ψ e3 * ψ e5 * qInv * hq2' +
        ψ e3 * ψ e5 * q * hqi' + ψ e5 ^ 2 * hq2' - (ψ e3 - q * ψ e5 + 1) * hd1'

theorem OMA.solution : type_of% @OMA.S_mo_50867.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R V radd rmul rneg rzero rone q vzero vadd vneg smul gmul gone c0 hR _ _ hq hG A B C D
      hfA hfB hfC hfD hAB hAC hBD hCD hdet
    exact OMA.mo50867_p1 radd rmul rneg rzero rone q vzero vadd vneg smul gmul gone c0 hR hq hG
      A B C D hfA hfB hfC hfD hAB hAC hBD hCD hdet
  · refine ⟨fun m => ?_, fun m => ?_, fun m => ?_, fun m => ?_, fun m => ?_, by decide⟩
    · show polyMulAux polyOne polyB m m = 1 * polyMulAux polyB polyOne m m
      rw [OMA.mo50867_auxOne, OMA.mo50867_auxOneR _ m m le_rfl, if_pos rfl, one_mul]
    · show polyMulAux polyOne polyZero m m = 1 * polyMulAux polyZero polyOne m m
      rw [OMA.mo50867_auxOne, OMA.mo50867_auxZeroL]
      simp [polyZero]
    · show polyMulAux polyB polyOne m m = 1 * polyMulAux polyOne polyB m m
      rw [OMA.mo50867_auxOne, OMA.mo50867_auxOneR _ m m le_rfl, if_pos rfl, one_mul]
    · show polyMulAux polyZero polyOne m m = 1 * polyMulAux polyOne polyZero m m
      rw [OMA.mo50867_auxOne, OMA.mo50867_auxZeroL]
      simp [polyZero]
    · show polyMulAux polyOne polyOne m m - 1 * polyMulAux polyB polyZero m m = polyOne m
      rw [OMA.mo50867_auxOne, OMA.mo50867_auxZeroR]
      simp
  · refine ⟨?_, ?_, ?_⟩
    · intro m p hp
      obtain ⟨a, b, c, d⟩ := p
      change a = 0 ∨ d = 0 at hp
      show (min (a + m) (d + m), (a + m - min (a + m) (d + m), b, c, d + m - min (a + m) (d + m)))
        = (m, (a, b, c, d))
      have h1 : min (a + m) (d + m) = m := by omega
      rw [h1, Nat.add_sub_cancel, Nat.add_sub_cancel]
    · intro q
      obtain ⟨a, b, c, d⟩ := q
      show (a - min a d + min a d, b, c, d - min a d + min a d) = (a, b, c, d) ∧
        (a - min a d = 0 ∨ d - min a d = 0)
      refine ⟨?_, by omega⟩
      rw [Nat.sub_add_cancel (min_le_left a d), Nat.sub_add_cancel (min_le_right a d)]
    · intro R radd rmul rneg rzero rone q qInv h10
      simpa [delta2, basis10] using h10
  · intro R radd rmul rneg rzero rone q qInv hR hqi
    letI : CommRing R := OMA.mo50867Ring radd rmul rneg rzero rone hR
    have eA : ∀ a b : R, radd a b = a + b := fun _ _ => rfl
    have eZ : rzero = (0:R) := rfl
    have eO : rone = (1:R) := rfl
    refine ⟨⟨?_, ?_⟩, fun v hv => ?_, OMA.mo50867_p4c radd rmul rneg rzero rone q hR,
      OMA.mo50867_p4d radd rmul rneg rzero rone q qInv hR hqi⟩
    · intro i j
      obtain ⟨i, hi⟩ := i
      rcases Nat.lt_or_ge i 5 with h | h
      · exact OMA.mo50867_p4a_lo radd rmul rneg rzero rone q qInv hR hqi i h j
      · exact OMA.mo50867_p4a_hi radd rmul rneg rzero rone q qInv hR hqi i h hi j
    · show radd (radd rzero rone) rzero = rone
      simp only [eA, eZ, eO]
      ring1
    · exact OMA.mo50867_p4b radd rmul rneg rzero rone q qInv hR hqi v hv
  · have key : ∀ n, 6 * peterWeylDimSum n = (n + 3) * (n + 2) * (n + 1) ∧
        6 * peterWeylDimSum (n + 1) = (n + 1 + 3) * (n + 1 + 2) * (n + 1 + 1) := by
      intro n
      induction n with
      | zero => exact ⟨by decide, by decide⟩
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        show 6 * ((k + 3) * (k + 3) + peterWeylDimSum k) = _
        rw [Nat.mul_add, ih.1]
        ring
    exact fun n => (key n).1
