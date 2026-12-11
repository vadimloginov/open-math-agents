import OMAStatements.S_mo_236352
import Mathlib

-- Problem: mo-236352
-- Upstream: https://mathoverflow.net/questions/236352
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.H236352
open OMA.S_mo_236352

theorem hsub {G H : Type*} [AddGroup G] [AddGroup H] (f : G → H)
    (h : ∀ x y, f (x + y) = f x + f y) (x y : G) : f (x - y) = f x - f y :=
  map_sub (AddMonoidHom.mk' f h) x y

theorem hzero {G H : Type*} [AddGroup G] [AddGroup H] (f : G → H)
    (h : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 :=
  map_zero (AddMonoidHom.mk' f h)

theorem minv {G H : Type*} [Group G] [Group H] (f : G → H)
    (h : ∀ x y, f (x * y) = f x * f y) (x : G) : f x⁻¹ = (f x)⁻¹ :=
  map_inv (MonoidHom.mk' f h) x

theorem mone {G H : Type*} [Group G] [Group H] (f : G → H)
    (h : ∀ x y, f (x * y) = f x * f y) : f 1 = 1 :=
  map_one (MonoidHom.mk' f h)

theorem esub {G H : Type*} [AddGroup G] [Group H] (f : G → H)
    (h : ∀ x y, f (x + y) = f x * f y) (x y : G) : f (x - y) = f x / f y :=
  map_div (MonoidHom.mk' (fun z : Multiplicative G => f (Multiplicative.toAdd z))
    (fun a b => h _ _)) (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)

section gen
variable {I : Type}

theorem dA1_add (F : EquivAddCech I) (a b : AddC1 F) (i j k : I) :
    deltaAdd1 F (fun i j => a i j + b i j) i j k = deltaAdd1 F a i j k + deltaAdd1 F b i j k := by
  simp only [deltaAdd1, F.res12_0_add, F.res12_1_add, F.res12_2_add]; abel

theorem dA1_sub (F : EquivAddCech I) (a b : AddC1 F) (i j k : I) :
    deltaAdd1 F (fun i j => a i j - b i j) i j k = deltaAdd1 F a i j k - deltaAdd1 F b i j k := by
  simp only [deltaAdd1, hsub _ (F.res12_0_add _ _ _), hsub _ (F.res12_1_add _ _ _),
    hsub _ (F.res12_2_add _ _ _)]; abel

theorem dA1_dA0 (F : EquivAddCech I) (f : AddC0 F) (i j k : I) :
    deltaAdd1 F (deltaAdd0 F f) i j k = 0 := by
  simp only [deltaAdd1, deltaAdd0, hsub _ (F.res12_0_add _ _ _), hsub _ (F.res12_1_add _ _ _),
    hsub _ (F.res12_2_add _ _ _), F.compat02_0, F.compat02_1, F.compat02_2]; abel

theorem tau_dA1 (F : EquivAddCech I) (a : AddC1 F) (i j k : I) :
    F.tau2 i j k (deltaAdd1 F a i j k) = deltaAdd1 F (fun i j => F.tau1 i j (a i j)) i j k := by
  simp only [deltaAdd1, F.tau2_add, hsub _ (F.tau2_add _ _ _), F.tau_res12_0, F.tau_res12_1,
    F.tau_res12_2]

theorem dM0_mul (G : EquivMulCech I) (h h' : MulC0 G) (i j : I) :
    deltaMul0 G (fun i => h i * h' i) i j = deltaMul0 G h i j * deltaMul0 G h' i j := by
  simp only [deltaMul0, G.res01_0_mul, G.res01_1_mul, mul_inv]; ac_rfl

theorem tauM_dM0 (G : EquivMulCech I) (h : MulC0 G) (i j : I) :
    G.tau1 i j (deltaMul0 G h i j) = deltaMul0 G (fun i => G.tau0 i (h i)) i j := by
  simp only [deltaMul0, G.tau1_mul, minv _ (G.tau1_mul _ _), G.tau_res01_0, G.tau_res01_1]

theorem tauM_dM1 (G : EquivMulCech I) (g : MulC1 G) (i j k : I) :
    G.tau2 i j k (deltaMul1 G g i j k) = deltaMul1 G (fun i j => G.tau1 i j (g i j)) i j k := by
  simp only [deltaMul1, G.tau2_mul, minv _ (G.tau2_mul _ _ _), G.tau_res12_0, G.tau_res12_1,
    G.tau_res12_2]

variable (S : EquivExpCechSystem I)

theorem iota_dA1 (z : AddC1 S.Z) (i j k : I) :
    S.iota2 i j k (deltaAdd1 S.Z z i j k) = deltaAdd1 S.A (fun i j => S.iota1 i j (z i j)) i j k := by
  simp only [deltaAdd1, S.iota2_add, hsub _ (S.iota2_add _ _ _), S.iota_res12_0, S.iota_res12_1,
    S.iota_res12_2]

theorem iota_dA2 (c : AddC2 S.Z) (i j k l : I) :
    S.iota3 i j k l (deltaAdd2 S.Z c i j k l) =
      deltaAdd2 S.A (fun i j k => S.iota2 i j k (c i j k)) i j k l := by
  simp only [deltaAdd2, S.iota3_add, hsub _ (S.iota3_add _ _ _ _), S.iota_res23_0, S.iota_res23_1,
    S.iota_res23_2, S.iota_res23_3]

theorem exp_dA0 (f : AddC0 S.A) (i j : I) :
    S.exp1 i j (deltaAdd0 S.A f i j) = deltaMul0 S.M (fun i => S.exp0 i (f i)) i j := by
  simp only [deltaAdd0, deltaMul0, esub _ (S.exp1_add _ _), S.exp_res01_0, S.exp_res01_1,
    div_eq_mul_inv]

theorem exp_dA1 (a : AddC1 S.A) (i j k : I) :
    S.exp2 i j k (deltaAdd1 S.A a i j k) = deltaMul1 S.M (fun i j => S.exp1 i j (a i j)) i j k := by
  simp only [deltaAdd1, deltaMul1, S.exp2_add, esub _ (S.exp2_add _ _ _), S.exp_res12_0,
    S.exp_res12_1, S.exp_res12_2, div_eq_mul_inv]

theorem normInv (g : MulC1 S.M) : IsInvMul1 S.M (norm1 S g) := fun i j => by
  simp only [norm1, S.M.tau1_mul, S.M.tau1_invol]; exact mul_comm _ _

theorem transInv (c : AddC2 S.Z) : IsInvAdd2 S.Z (transfer2 S c) := fun i j k => by
  simp only [transfer2, S.Z.tau2_add, S.Z.tau2_invol]; exact add_comm _ _

theorem eulerCoc (g : MulC1 S.M) (c : AddC2 S.Z) (h : IsEulerClass S g c) :
    IsMulCocycle1 S.M g := by
  obtain ⟨a, he, hi⟩ := h
  intro i j k
  have : g = fun i j => S.exp1 i j (a i j) := funext fun i => funext fun j => (he i j).symm
  subst this
  rw [← exp_dA1, ← hi, S.exp2_iota]

theorem p1a : ∀ g, IsMulCocycle1 S.M g → IsInvMul1 S.M (norm1 S g) ∧ IsMulCocycle1 S.M (norm1 S g) := by
  intro g hg
  refine ⟨normInv S g, fun i j k => ?_⟩
  have e : deltaMul1 S.M (norm1 S g) i j k =
      deltaMul1 S.M g i j k * S.M.tau2 i j k (deltaMul1 S.M g i j k) := by
    rw [tauM_dM1]
    simp only [deltaMul1, norm1, S.M.res12_0_mul, S.M.res12_1_mul, S.M.res12_2_mul, mul_inv]
    ac_rfl
  rw [e, hg i j k, mone _ (S.M.tau2_mul i j k), mul_one]

theorem p1b : ∀ g₁ g₂, MulCohom1 S.M g₁ g₂ → MulCohom1Inv S.M (norm1 S g₁) (norm1 S g₂) := by
  intro g₁ g₂ ⟨h, hh⟩
  refine ⟨fun i => h i * S.M.tau0 i (h i), fun i => ?_, fun i j => ?_⟩
  · simp only [S.M.tau0_mul, S.M.tau0_invol]; exact mul_comm _ _
  · rw [dM0_mul, ← tauM_dM0]
    simp only [norm1, hh i j, S.M.tau1_mul]
    ac_rfl

theorem p1c : ∀ g₁ g₂ i j, norm1 S (mulC1 g₁ g₂) i j = norm1 S g₁ i j * norm1 S g₂ i j := by
  intro g₁ g₂ i j
  simp only [norm1, mulC1, S.M.tau1_mul]; ac_rfl

theorem p1d : ∀ c, IsAddCocycle2 S.Z c → IsInvAdd2 S.Z (transfer2 S c) ∧ IsAddCocycle2 S.Z (transfer2 S c) := by
  intro c hc
  refine ⟨transInv S c, fun i j k l => ?_⟩
  have e : deltaAdd2 S.Z (transfer2 S c) i j k l =
      deltaAdd2 S.Z c i j k l + S.Z.tau3 i j k l (deltaAdd2 S.Z c i j k l) := by
    simp only [deltaAdd2, transfer2, S.Z.res23_0_add, S.Z.res23_1_add, S.Z.res23_2_add,
      S.Z.res23_3_add, S.Z.tau3_add, hsub _ (S.Z.tau3_add _ _ _ _), S.Z.tau_res23_0,
      S.Z.tau_res23_1, S.Z.tau_res23_2, S.Z.tau_res23_3]
    abel
  rw [e, hc i j k l, hzero _ (S.Z.tau3_add i j k l), add_zero]

theorem p1e : ∀ c₁ c₂, AddCohom2 S.Z c₁ c₂ → AddCohom2Inv S.Z (transfer2 S c₁) (transfer2 S c₂) := by
  intro c₁ c₂ ⟨b, hb⟩
  refine ⟨fun i j => b i j + S.Z.tau1 i j (b i j), fun i j => ?_, fun i j k => ?_⟩
  · simp only [S.Z.tau1_add, S.Z.tau1_invol]; exact add_comm _ _
  · rw [dA1_add, ← tau_dA1]
    simp only [transfer2, hb i j k, S.Z.tau2_add]
    abel

theorem p1f : ∀ c₁ c₂ i j k, transfer2 S (addC2 c₁ c₂) i j k = transfer2 S c₁ i j k + transfer2 S c₂ i j k := by
  intro c₁ c₂ i j k
  simp only [transfer2, addC2, S.Z.tau2_add]; abel

theorem p1g : ∀ g₁ g₂ c₁ c₂, MulCohom1 S.M g₁ g₂ → IsEulerClass S g₁ c₁ → IsEulerClass S g₂ c₂ →
        AddCohom2 S.Z c₁ c₂ := by
  intro g₁ g₂ c₁ c₂ ⟨h, hh⟩ ⟨a₁, he₁, hi₁⟩ ⟨a₂, he₂, hi₂⟩
  choose f hf using fun i => S.exp0_surj i (h i)
  have hd : ∀ i j, S.exp1 i j (a₁ i j - a₂ i j - deltaAdd0 S.A f i j) = 1 := by
    intro i j
    rw [esub _ (S.exp1_add i j), esub _ (S.exp1_add i j), exp_dA0, he₁, he₂, hh i j]
    simp only [hf]
    rw [div_div]
    exact div_self' _
  choose z hz using fun i j => S.exact1 i j _ (hd i j)
  refine ⟨z, fun i j k => S.iota2_inj i j k _ _ ?_⟩
  rw [S.iota2_add, hi₁, hi₂, iota_dA1]
  simp only [hz]
  rw [dA1_sub, dA1_sub, dA1_dA0]
  abel

theorem p1h : ∀ g₁ g₂ c₁ c₂, IsEulerClass S g₁ c₁ → IsEulerClass S g₂ c₂ →
        IsEulerClass S (mulC1 g₁ g₂) (addC2 c₁ c₂) := by
  intro g₁ g₂ c₁ c₂ ⟨a₁, he₁, hi₁⟩ ⟨a₂, he₂, hi₂⟩
  refine ⟨fun i j => a₁ i j + a₂ i j, fun i j => ?_, fun i j k => ?_⟩
  · simp only [mulC1, S.exp1_add, he₁, he₂]
  · simp only [addC2, S.iota2_add, hi₁, hi₂]
    rw [dA1_add]

theorem p1i : ∀ g c, IsEulerClass S g c →
        IsInvMul1 S.M (norm1 S g) ∧
        IsInvAdd2 S.Z (transfer2 S c) ∧
        IsEulerClassInv S (norm1 S g) (transfer2 S c) ∧
        (∀ c', IsEulerClassInv S (norm1 S g) c' → AddCohom2Inv S.Z c' (transfer2 S c)) := by
  intro g c ⟨a, he, hi⟩
  refine ⟨normInv S g, transInv S c,
    ⟨fun i j => a i j + S.A.tau1 i j (a i j), fun i j => ?_, fun i j => ?_, fun i j k => ?_⟩,
    fun c' ⟨a', ha', he', hi'⟩ => ?_⟩
  · simp only [S.A.tau1_add, S.A.tau1_invol]; exact add_comm _ _
  · simp only [norm1, S.exp1_add, S.exp1_tau, he]
  · simp only [transfer2, S.iota2_add, S.iota2_tau, hi]
    rw [tau_dA1, dA1_add]
  · have hd : ∀ i j, S.exp1 i j (a' i j - (a i j + S.A.tau1 i j (a i j))) = 1 := by
      intro i j
      rw [esub _ (S.exp1_add i j), S.exp1_add, S.exp1_tau, he', he]
      exact div_self' _
    choose z hz using fun i j => S.exact1 i j _ (hd i j)
    refine ⟨z, fun i j => S.iota1_inj i j _ _ ?_, fun i j k => S.iota2_inj i j k _ _ ?_⟩
    · rw [S.iota1_tau, hz, hsub _ (S.A.tau1_add i j), S.A.tau1_add, S.A.tau1_invol, ha' i j]
      abel
    · rw [S.iota2_add, hi', iota_dA1]
      simp only [hz]
      rw [dA1_sub, dA1_add]
      simp only [transfer2, S.iota2_add, S.iota2_tau, hi]
      rw [tau_dA1]
      abel

theorem p2 : (∀ g, IsInvMul1 S.M g → norm1 S g = mulC1 g g) ∧
      (∀ c, IsInvAdd2 S.Z c → transfer2 S c = addC2 c c) := by
  refine ⟨fun g hg => funext fun i => funext fun j => ?_,
    fun c hc => funext fun i => funext fun j => funext fun k => ?_⟩
  · simp only [norm1, mulC1, hg i j]
  · simp only [transfer2, addC2, hc i j k]

theorem p3a (hA : IsAcyclic12 S.A) :
    ∀ g c, IsEulerClass S g c → IsAddCoboundary2 S.Z c → IsMulCoboundary1 S.M g := by
  intro g c ⟨a, he, hi⟩ ⟨b, hb⟩
  obtain ⟨f, hf⟩ := hA.1 (fun i j => a i j - S.iota1 i j (b i j))
    (fun i j k => by rw [dA1_sub, ← iota_dA1, ← hb, hi, sub_self])
  have hf' : ∀ i j, a i j - S.iota1 i j (b i j) = deltaAdd0 S.A f i j := hf
  refine ⟨fun i => S.exp0 i (f i), fun i j => ?_⟩
  rw [← exp_dA0, ← hf', esub _ (S.exp1_add i j), S.exp1_iota, div_one, he]

theorem p3b (hA : IsAcyclic12 S.A) :
    ∀ c, IsAddCocycle2 S.Z c → ∃ g, IsMulCocycle1 S.M g ∧ IsEulerClass S g c := by
  intro c hc
  obtain ⟨a, ha⟩ := hA.2 (fun i j k => S.iota2 i j k (c i j k))
    (fun i j k l => by rw [← iota_dA2, hc i j k l, hzero _ (S.iota3_add i j k l)])
  have ha' : ∀ i j k, S.iota2 i j k (c i j k) = deltaAdd1 S.A a i j k := ha
  have hE : IsEulerClass S (fun i j => S.exp1 i j (a i j)) c := ⟨a, fun i j => rfl, ha'⟩
  exact ⟨_, eulerCoc S _ _ hE, hE⟩

theorem p3c (hAi : IsAcyclic12Inv S.A) :
    ∀ g c, IsInvMul1 S.M g → IsEulerClassInv S g c → IsAddCoboundary2Inv S.Z c →
        IsMulCoboundary1Inv S.M g := by
  intro g c _ ⟨a, ha, he, hi⟩ ⟨b, hbinv, hb⟩
  obtain ⟨f, hfinv, hf⟩ := hAi.1 (fun i j => a i j - S.iota1 i j (b i j))
    (fun i j => by
      show S.A.tau1 i j (a i j - S.iota1 i j (b i j)) = a i j - S.iota1 i j (b i j)
      rw [hsub _ (S.A.tau1_add i j), ← S.iota1_tau, hbinv i j, ha i j])
    (fun i j k => by rw [dA1_sub, ← iota_dA1, ← hb, hi, sub_self])
  have hf' : ∀ i j, a i j - S.iota1 i j (b i j) = deltaAdd0 S.A f i j := hf
  refine ⟨fun i => S.exp0 i (f i), fun i => ?_, fun i j => ?_⟩
  · show S.M.tau0 i (S.exp0 i (f i)) = S.exp0 i (f i)
    rw [← S.exp0_tau, hfinv i]
  · rw [← exp_dA0, ← hf', esub _ (S.exp1_add i j), S.exp1_iota, div_one, he]

theorem p3d (hAi : IsAcyclic12Inv S.A) :
    ∀ c, IsInvAdd2 S.Z c → IsAddCocycle2 S.Z c →
        ∃ g, IsInvMul1 S.M g ∧ IsMulCocycle1 S.M g ∧ IsEulerClassInv S g c := by
  intro c hcinv hc
  obtain ⟨a, hainv, ha⟩ := hAi.2 (fun i j k => S.iota2 i j k (c i j k))
    (fun i j k => by
      show S.A.tau2 i j k (S.iota2 i j k (c i j k)) = S.iota2 i j k (c i j k)
      rw [← S.iota2_tau, hcinv i j k])
    (fun i j k l => by rw [← iota_dA2, hc i j k l, hzero _ (S.iota3_add i j k l)])
  have ha' : ∀ i j k, S.iota2 i j k (c i j k) = deltaAdd1 S.A a i j k := ha
  refine ⟨fun i j => S.exp1 i j (a i j), fun i j => ?_,
    eulerCoc S _ c ⟨a, fun i j => rfl, ha'⟩, a, hainv, fun i j => rfl, ha'⟩
  show S.M.tau1 i j (S.exp1 i j (a i j)) = S.exp1 i j (a i j)
  rw [← S.exp1_tau, hainv i j]

theorem p3e (hAi : IsAcyclic12Inv S.A) :
    ∀ g g' c c', IsEulerClass S g c → IsInvMul1 S.M g' → IsEulerClassInv S g' c' →
        AddCohom2Inv S.Z c' (transfer2 S c) → MulCohom1Inv S.M g' (norm1 S g) := by
  intro g g' c c' ⟨a, he, hi⟩ _ ⟨a', ha', he', hi'⟩ ⟨b, hbinv, hb⟩
  obtain ⟨f, hfinv, hf⟩ := hAi.1
    (fun i j => a' i j - (a i j + S.A.tau1 i j (a i j)) - S.iota1 i j (b i j))
    (fun i j => by
      show S.A.tau1 i j (a' i j - (a i j + S.A.tau1 i j (a i j)) - S.iota1 i j (b i j)) =
        a' i j - (a i j + S.A.tau1 i j (a i j)) - S.iota1 i j (b i j)
      rw [hsub _ (S.A.tau1_add i j), hsub _ (S.A.tau1_add i j), S.A.tau1_add, S.A.tau1_invol,
        ← S.iota1_tau, hbinv i j, ha' i j]
      abel)
    (fun i j k => by
      show deltaAdd1 S.A
        (fun i j => a' i j - (a i j + S.A.tau1 i j (a i j)) - S.iota1 i j (b i j)) i j k = 0
      rw [dA1_sub, dA1_sub, dA1_add, ← tau_dA1, ← hi', ← hi, ← iota_dA1, hb i j k]
      simp only [transfer2, S.iota2_add, S.iota2_tau]
      abel)
  have hf' : ∀ i j, a' i j - (a i j + S.A.tau1 i j (a i j)) - S.iota1 i j (b i j) =
      deltaAdd0 S.A f i j := hf
  refine ⟨fun i => S.exp0 i (f i), fun i => ?_, fun i j => ?_⟩
  · show S.M.tau0 i (S.exp0 i (f i)) = S.exp0 i (f i)
    rw [← S.exp0_tau, hfinv i]
  · rw [← exp_dA0, ← hf', ← he' i j, esub _ (S.exp1_add i j), S.exp1_iota, div_one,
      esub _ (S.exp1_add i j), S.exp1_add, S.exp1_tau, he]
    simp only [norm1]
    rw [div_eq_mul_inv, mul_comm (S.exp1 i j (a' i j)), ← mul_assoc, mul_inv_cancel, one_mul]

end gen

/-! Concrete model. -/

abbrev V := ℤ × ℤ
abbrev C1 (i : Fin 4) := {v : Fin 4 // v ≠ i}
abbrev C2 (i j : Fin 4) := {v : Fin 4 // v ≠ i ∧ v ≠ j}
abbrev C3 (i j k : Fin 4) := {v : Fin 4 // v ≠ i ∧ v ≠ j ∧ v ≠ k}
abbrev C4 (i j k l : Fin 4) := {v : Fin 4 // v ≠ i ∧ v ≠ j ∧ v ≠ k ∧ v ≠ l}

def sw {X : Type} (f : X → V) : X → V := fun x => (f x).swap

def NS (X : Type) : AddSubgroup (X → V) where
  carrier := {f | ∃ c : V, ∀ x, f x = c}
  zero_mem' := ⟨0, fun _ => rfl⟩
  add_mem' := by
    rintro a b ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c + d, fun x => by simp [hc, hd]⟩
  neg_mem' := by
    rintro a ⟨c, hc⟩
    exact ⟨-c, fun x => by simp [hc]⟩

theorem memNS {X : Type} {f : X → V} : f ∈ NS X ↔ ∃ c : V, ∀ x, f x = c := Iff.rfl

abbrev QM (X : Type) := Multiplicative ((X → V) ⧸ NS X)

def mkm {X : Type} (a : X → V) : QM X :=
  Multiplicative.ofAdd (QuotientAddGroup.mk a : (X → V) ⧸ NS X)

def preH {X Y : Type} (p : Y → X) : (X → V) →+ (Y → V) where
  toFun f := fun y => f (p y)
  map_zero' := rfl
  map_add' _ _ := rfl

def swH (X : Type) : (X → V) →+ (X → V) where
  toFun f := sw f
  map_zero' := rfl
  map_add' _ _ := rfl

def qres {X Y : Type} (p : Y → X) (m : QM X) : QM Y :=
  Multiplicative.ofAdd (QuotientAddGroup.map (NS X) (NS Y) (preH p) (by
    intro f hf
    obtain ⟨c, hc⟩ := memNS.mp hf
    exact AddSubgroup.mem_comap.mpr (memNS.mpr ⟨c, fun y => hc (p y)⟩)) (Multiplicative.toAdd m))

def qtau (X : Type) (m : QM X) : QM X :=
  Multiplicative.ofAdd (QuotientAddGroup.map (NS X) (NS X) (swH X) (by
    intro f hf
    obtain ⟨c, hc⟩ := memNS.mp hf
    exact AddSubgroup.mem_comap.mpr (memNS.mpr ⟨c.swap, fun y => by
      show (f y).swap = c.swap
      rw [hc y]⟩)) (Multiplicative.toAdd m))

theorem mkm_surj {X : Type} (m : QM X) : ∃ a, mkm a = m := by
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd m)
  exact ⟨a, congrArg Multiplicative.ofAdd ha⟩

theorem mkm_one {X : Type} (a : X → V) : mkm a = 1 ↔ a ∈ NS X :=
  QuotientAddGroup.eq_zero_iff a

theorem mkm_add {X : Type} (a b : X → V) : mkm (a + b) = mkm a * mkm b := rfl

theorem inv_lift {X : Type} (m : QM X) (h : qtau X m = m) : ∃ a, sw a = a ∧ mkm a = m := by
  obtain ⟨a, rfl⟩ := mkm_surj m
  have h1 : (QuotientAddGroup.mk (sw a) : (X → V) ⧸ NS X) = QuotientAddGroup.mk a := h
  obtain ⟨c, hc⟩ := memNS.mp (QuotientAddGroup.eq.mp h1)
  refine ⟨a + fun _ => (c.2, 0), ?_, ?_⟩
  · funext x
    have hx := hc x
    simp only [Pi.add_apply, Pi.neg_apply, sw, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
      Prod.fst_neg, Prod.snd_neg, Prod.fst_swap, Prod.snd_swap] at hx ⊢
    omega
  · rw [mkm_add, (mkm_one _).mpr (memNS.mpr ⟨(c.2, 0), fun _ => rfl⟩), mul_one]

def Zex : EquivAddCech (Fin 4) where
  F0 _ := V
  F1 _ _ := V
  F2 _ _ _ := V
  F3 i j k l := C4 i j k l → V
  inst0 _ := inferInstance
  inst1 _ _ := inferInstance
  inst2 _ _ _ := inferInstance
  inst3 _ _ _ _ := inferInstance
  res01_0 _ _ x := x
  res01_1 _ _ x := x
  res12_0 _ _ _ x := x
  res12_1 _ _ _ x := x
  res12_2 _ _ _ x := x
  res23_0 _ _ _ _ x := fun _ => x
  res23_1 _ _ _ _ x := fun _ => x
  res23_2 _ _ _ _ x := fun _ => x
  res23_3 _ _ _ _ x := fun _ => x
  res01_0_add _ _ _ _ := rfl
  res01_1_add _ _ _ _ := rfl
  res12_0_add _ _ _ _ _ := rfl
  res12_1_add _ _ _ _ _ := rfl
  res12_2_add _ _ _ _ _ := rfl
  res23_0_add _ _ _ _ _ _ := rfl
  res23_1_add _ _ _ _ _ _ := rfl
  res23_2_add _ _ _ _ _ _ := rfl
  res23_3_add _ _ _ _ _ _ := rfl
  compat02_0 _ _ _ _ := rfl
  compat02_1 _ _ _ _ := rfl
  compat02_2 _ _ _ _ := rfl
  compat13_0 _ _ _ _ _ := rfl
  compat13_1 _ _ _ _ _ := rfl
  compat13_2 _ _ _ _ _ := rfl
  compat13_3 _ _ _ _ _ := rfl
  compat13_4 _ _ _ _ _ := rfl
  compat13_5 _ _ _ _ _ := rfl
  tau0 _ x := x.swap
  tau1 _ _ x := x.swap
  tau2 _ _ _ x := x.swap
  tau3 _ _ _ _ f := sw f
  tau0_add _ _ _ := rfl
  tau1_add _ _ _ _ := rfl
  tau2_add _ _ _ _ _ := rfl
  tau3_add _ _ _ _ _ _ := rfl
  tau0_invol _ _ := rfl
  tau1_invol _ _ _ := rfl
  tau2_invol _ _ _ _ := rfl
  tau3_invol _ _ _ _ _ := rfl
  tau_res01_0 _ _ _ := rfl
  tau_res01_1 _ _ _ := rfl
  tau_res12_0 _ _ _ _ := rfl
  tau_res12_1 _ _ _ _ := rfl
  tau_res12_2 _ _ _ _ := rfl
  tau_res23_0 _ _ _ _ _ := rfl
  tau_res23_1 _ _ _ _ _ := rfl
  tau_res23_2 _ _ _ _ _ := rfl
  tau_res23_3 _ _ _ _ _ := rfl

def Aex : EquivAddCech (Fin 4) where
  F0 i := C1 i → V
  F1 i j := C2 i j → V
  F2 i j k := C3 i j k → V
  F3 i j k l := C4 i j k l → V
  inst0 _ := inferInstance
  inst1 _ _ := inferInstance
  inst2 _ _ _ := inferInstance
  inst3 _ _ _ _ := inferInstance
  res01_0 _ _ f v := f ⟨v.1, v.2.2⟩
  res01_1 _ _ f v := f ⟨v.1, v.2.1⟩
  res12_0 _ _ _ f v := f ⟨v.1, v.2.2⟩
  res12_1 _ _ _ f v := f ⟨v.1, v.2.1, v.2.2.2⟩
  res12_2 _ _ _ f v := f ⟨v.1, v.2.1, v.2.2.1⟩
  res23_0 _ _ _ _ f v := f ⟨v.1, v.2.2⟩
  res23_1 _ _ _ _ f v := f ⟨v.1, v.2.1, v.2.2.2⟩
  res23_2 _ _ _ _ f v := f ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.2⟩
  res23_3 _ _ _ _ f v := f ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1⟩
  res01_0_add _ _ _ _ := rfl
  res01_1_add _ _ _ _ := rfl
  res12_0_add _ _ _ _ _ := rfl
  res12_1_add _ _ _ _ _ := rfl
  res12_2_add _ _ _ _ _ := rfl
  res23_0_add _ _ _ _ _ _ := rfl
  res23_1_add _ _ _ _ _ _ := rfl
  res23_2_add _ _ _ _ _ _ := rfl
  res23_3_add _ _ _ _ _ _ := rfl
  compat02_0 _ _ _ _ := rfl
  compat02_1 _ _ _ _ := rfl
  compat02_2 _ _ _ _ := rfl
  compat13_0 _ _ _ _ _ := rfl
  compat13_1 _ _ _ _ _ := rfl
  compat13_2 _ _ _ _ _ := rfl
  compat13_3 _ _ _ _ _ := rfl
  compat13_4 _ _ _ _ _ := rfl
  compat13_5 _ _ _ _ _ := rfl
  tau0 _ f := sw f
  tau1 _ _ f := sw f
  tau2 _ _ _ f := sw f
  tau3 _ _ _ _ f := sw f
  tau0_add _ _ _ := rfl
  tau1_add _ _ _ _ := rfl
  tau2_add _ _ _ _ _ := rfl
  tau3_add _ _ _ _ _ _ := rfl
  tau0_invol _ _ := rfl
  tau1_invol _ _ _ := rfl
  tau2_invol _ _ _ _ := rfl
  tau3_invol _ _ _ _ _ := rfl
  tau_res01_0 _ _ _ := rfl
  tau_res01_1 _ _ _ := rfl
  tau_res12_0 _ _ _ _ := rfl
  tau_res12_1 _ _ _ _ := rfl
  tau_res12_2 _ _ _ _ := rfl
  tau_res23_0 _ _ _ _ _ := rfl
  tau_res23_1 _ _ _ _ _ := rfl
  tau_res23_2 _ _ _ _ _ := rfl
  tau_res23_3 _ _ _ _ _ := rfl

def Mex : EquivMulCech (Fin 4) where
  G0 i := QM (C1 i)
  G1 i j := QM (C2 i j)
  G2 i j k := QM (C3 i j k)
  inst0 _ := inferInstance
  inst1 _ _ := inferInstance
  inst2 _ _ _ := inferInstance
  res01_0 i j := qres (fun v : C2 i j => (⟨v.1, v.2.2⟩ : C1 j))
  res01_1 i j := qres (fun v : C2 i j => (⟨v.1, v.2.1⟩ : C1 i))
  res12_0 i j k := qres (fun v : C3 i j k => (⟨v.1, v.2.2⟩ : C2 j k))
  res12_1 i j k := qres (fun v : C3 i j k => (⟨v.1, v.2.1, v.2.2.2⟩ : C2 i k))
  res12_2 i j k := qres (fun v : C3 i j k => (⟨v.1, v.2.1, v.2.2.1⟩ : C2 i j))
  res01_0_mul _ _ x y := by
    obtain ⟨a, rfl⟩ := mkm_surj x; obtain ⟨b, rfl⟩ := mkm_surj y; rfl
  res01_1_mul _ _ x y := by
    obtain ⟨a, rfl⟩ := mkm_surj x; obtain ⟨b, rfl⟩ := mkm_surj y; rfl
  res12_0_mul _ _ _ x y := by
    obtain ⟨a, rfl⟩ := mkm_surj x; obtain ⟨b, rfl⟩ := mkm_surj y; rfl
  res12_1_mul _ _ _ x y := by
    obtain ⟨a, rfl⟩ := mkm_surj x; obtain ⟨b, rfl⟩ := mkm_surj y; rfl
  res12_2_mul _ _ _ x y := by
    obtain ⟨a, rfl⟩ := mkm_surj x; obtain ⟨b, rfl⟩ := mkm_surj y; rfl
  compat02_0 _ _ _ x := by obtain ⟨a, rfl⟩ := mkm_surj x; rfl
  compat02_1 _ _ _ x := by obtain ⟨a, rfl⟩ := mkm_surj x; rfl
  compat02_2 _ _ _ x := by obtain ⟨a, rfl⟩ := mkm_surj x; rfl
  tau0 i := qtau (C1 i)
  tau1 i j := qtau (C2 i j)
  tau2 i j k := qtau (C3 i j k)
  tau0_mul _ x y := by
    obtain ⟨a, rfl⟩ := mkm_surj x; obtain ⟨b, rfl⟩ := mkm_surj y; rfl
  tau1_mul _ _ x y := by
    obtain ⟨a, rfl⟩ := mkm_surj x; obtain ⟨b, rfl⟩ := mkm_surj y; rfl
  tau2_mul _ _ _ x y := by
    obtain ⟨a, rfl⟩ := mkm_surj x; obtain ⟨b, rfl⟩ := mkm_surj y; rfl
  tau0_invol _ x := by obtain ⟨a, rfl⟩ := mkm_surj x; rfl
  tau1_invol _ _ x := by obtain ⟨a, rfl⟩ := mkm_surj x; rfl
  tau2_invol _ _ _ x := by obtain ⟨a, rfl⟩ := mkm_surj x; rfl
  tau_res01_0 _ _ x := by obtain ⟨a, rfl⟩ := mkm_surj x; rfl
  tau_res01_1 _ _ x := by obtain ⟨a, rfl⟩ := mkm_surj x; rfl
  tau_res12_0 _ _ _ x := by obtain ⟨a, rfl⟩ := mkm_surj x; rfl
  tau_res12_1 _ _ _ x := by obtain ⟨a, rfl⟩ := mkm_surj x; rfl
  tau_res12_2 _ _ _ x := by obtain ⟨a, rfl⟩ := mkm_surj x; rfl

theorem ex2 : ∀ i j : Fin 4, ∃ v : Fin 4, v ≠ i ∧ v ≠ j := by decide
theorem ex3 : ∀ i j k : Fin 4, ∃ v : Fin 4, v ≠ i ∧ v ≠ j ∧ v ≠ k := by decide

def Sex : EquivExpCechSystem (Fin 4) where
  Z := Zex
  A := Aex
  M := Mex
  iota0 _ x := fun _ => x
  iota1 _ _ x := fun _ => x
  iota2 _ _ _ x := fun _ => x
  iota3 _ _ _ _ f := f
  iota0_add _ _ _ := rfl
  iota1_add _ _ _ _ := rfl
  iota2_add _ _ _ _ _ := rfl
  iota3_add _ _ _ _ _ _ := rfl
  iota1_inj i j x y h := by
    obtain ⟨v, hv⟩ := ex2 i j
    exact congrFun h ⟨v, hv⟩
  iota2_inj i j k x y h := by
    obtain ⟨v, hv⟩ := ex3 i j k
    exact congrFun h ⟨v, hv⟩
  iota3_inj _ _ _ _ _ _ h := h
  iota_res01_0 _ _ _ := rfl
  iota_res01_1 _ _ _ := rfl
  iota_res12_0 _ _ _ _ := rfl
  iota_res12_1 _ _ _ _ := rfl
  iota_res12_2 _ _ _ _ := rfl
  iota_res23_0 _ _ _ _ _ := rfl
  iota_res23_1 _ _ _ _ _ := rfl
  iota_res23_2 _ _ _ _ _ := rfl
  iota_res23_3 _ _ _ _ _ := rfl
  iota1_tau _ _ _ := rfl
  iota2_tau _ _ _ _ := rfl
  exp0 _ a := mkm a
  exp1 _ _ a := mkm a
  exp2 _ _ _ a := mkm a
  exp0_add _ _ _ := rfl
  exp1_add _ _ _ _ := rfl
  exp2_add _ _ _ _ _ := rfl
  exp_res01_0 _ _ _ := rfl
  exp_res01_1 _ _ _ := rfl
  exp_res12_0 _ _ _ _ := rfl
  exp_res12_1 _ _ _ _ := rfl
  exp_res12_2 _ _ _ _ := rfl
  exp0_tau _ _ := rfl
  exp1_tau _ _ _ := rfl
  exp1_iota _ _ z := (mkm_one _).mpr (memNS.mpr ⟨z, fun _ => rfl⟩)
  exp2_iota _ _ _ z := (mkm_one _).mpr (memNS.mpr ⟨z, fun _ => rfl⟩)
  exact1 _ _ a h := by
    obtain ⟨c, hc⟩ := memNS.mp ((mkm_one a).mp h)
    exact ⟨c, funext fun v => (hc v).symm⟩
  exact2 _ _ _ a h := by
    obtain ⟨c, hc⟩ := memNS.mp ((mkm_one a).mp h)
    exact ⟨c, funext fun v => (hc v).symm⟩
  exp0_surj _ m := mkm_surj m
  exp1_surj _ _ m := mkm_surj m
  exp0_inv_surj _ m h := inv_lift m h
  exp1_inv_surj _ _ m h := inv_lift m h

theorem hw : ∀ v : Fin 4, v ≠ v + 1 := by decide

theorem acyc1 (a : AddC1 Sex.A) (ha : IsAddCocycle1 Sex.A a) (i j : Fin 4) :
    a i j = deltaAdd0 Sex.A (fun i v => a (v.1 + 1) i ⟨v.1, hw v.1, v.2⟩) i j := by
  funext v
  have h : a i j ⟨v.1, v.2.1, v.2.2⟩ - a (v.1 + 1) j ⟨v.1, hw v.1, v.2.2⟩ +
      a (v.1 + 1) i ⟨v.1, hw v.1, v.2.1⟩ = 0 :=
    congrFun (ha (v.1 + 1) i j) ⟨v.1, hw v.1, v.2.1, v.2.2⟩
  change a i j ⟨v.1, v.2.1, v.2.2⟩ =
    a (v.1 + 1) j ⟨v.1, hw v.1, v.2.2⟩ - a (v.1 + 1) i ⟨v.1, hw v.1, v.2.1⟩
  linear_combination h

theorem acyc2 (c : AddC2 Sex.A) (hc : IsAddCocycle2 Sex.A c) (i j k : Fin 4) :
    c i j k = deltaAdd1 Sex.A (fun i j v => c (v.1 + 1) i j ⟨v.1, hw v.1, v.2⟩) i j k := by
  funext v
  have h : c i j k ⟨v.1, v.2.1, v.2.2.1, v.2.2.2⟩ -
      c (v.1 + 1) j k ⟨v.1, hw v.1, v.2.2.1, v.2.2.2⟩ +
      c (v.1 + 1) i k ⟨v.1, hw v.1, v.2.1, v.2.2.2⟩ -
      c (v.1 + 1) i j ⟨v.1, hw v.1, v.2.1, v.2.2.1⟩ = 0 :=
    congrFun (hc (v.1 + 1) i j k) ⟨v.1, hw v.1, v.2.1, v.2.2.1, v.2.2.2⟩
  change c i j k ⟨v.1, v.2.1, v.2.2.1, v.2.2.2⟩ =
    c (v.1 + 1) j k ⟨v.1, hw v.1, v.2.2.1, v.2.2.2⟩ -
      c (v.1 + 1) i k ⟨v.1, hw v.1, v.2.1, v.2.2.2⟩ +
      c (v.1 + 1) i j ⟨v.1, hw v.1, v.2.1, v.2.2.1⟩
  linear_combination h

theorem acycA : IsAcyclic12 Sex.A :=
  ⟨fun a ha => ⟨_, acyc1 a ha⟩, fun c hc => ⟨_, acyc2 c hc⟩⟩

theorem acycAi : IsAcyclic12Inv Sex.A :=
  ⟨fun a hinv ha => ⟨_, fun i => funext fun v => congrFun (hinv (v.1 + 1) i) ⟨v.1, hw v.1, v.2⟩,
      acyc1 a ha⟩,
   fun c hinv hc => ⟨_, fun i j => funext fun v =>
      congrFun (hinv (v.1 + 1) i j) ⟨v.1, hw v.1, v.2⟩, acyc2 c hc⟩⟩

def c0 (i j k : Fin 4) : ℤ :=
  if i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ i ≠ 3 ∧ j ≠ 3 ∧ k ≠ 3 then
    (if j.val = (i.val + 1) % 3 then 1 else -1) else 0

theorem cocF : ∀ i j k l v : Fin 4, v ≠ i → v ≠ j → v ≠ k → v ≠ l →
    ((c0 j k l, 0) : V) - (c0 i k l, 0) + (c0 i j l, 0) - (c0 i j k, 0) = 0 := by
  decide +kernel

theorem eulF : ∀ i j k v : Fin 4, v ≠ i → v ≠ j → v ≠ k →
    ((c0 i j k, 0) : V) = (c0 (v + 1) j k, 0) - (c0 (v + 1) i k, 0) + (c0 (v + 1) i j, 0) := by
  decide +kernel

def cZ : AddC2 Sex.Z := fun i j k => ((c0 i j k, 0) : V)

def aA : AddC1 Sex.A := fun i j v => ((c0 (v.1 + 1) i j, 0) : V)

def gM : MulC1 Sex.M := fun i j => Sex.exp1 i j (aA i j)

theorem cocZ : IsAddCocycle2 Sex.Z cZ := fun i j k l => funext fun v =>
  cocF i j k l v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2

theorem hE : IsEulerClass Sex gM cZ :=
  ⟨aA, fun _ _ => rfl, fun i j k => funext fun v => eulF i j k v.1 v.2.1 v.2.2.1 v.2.2.2⟩

def tv {i j k : Fin 4} (x : Sex.Z.F2 i j k) : V := x

def phi (c : AddC2 Sex.Z) : V := tv (c 1 2 3) - tv (c 0 2 3) + tv (c 0 1 3) - tv (c 0 1 2)

theorem phi_gen (b : Fin 4 → Fin 4 → V) :
    (b 2 3 - b 1 3 + b 1 2) - (b 2 3 - b 0 3 + b 0 2) + (b 1 3 - b 0 3 + b 0 1) -
      (b 1 2 - b 0 2 + b 0 1) = 0 := by abel

theorem phi_cob (b : AddC1 Sex.Z) : phi (deltaAdd1 Sex.Z b) = 0 :=
  phi_gen (fun i j => b i j)

theorem notcob : ¬ IsAddCoboundary2 Sex.Z cZ := by
  rintro ⟨b, hb⟩
  have h := phi_cob b
  have e : deltaAdd1 Sex.Z b = cZ :=
    funext fun i => funext fun j => funext fun k => (hb i j k).symm
  rw [e] at h
  exact absurd h (by decide +kernel)

theorem notcoh : ¬ AddCohom2 Sex.Z cZ (tauAdd2 Sex.Z cZ) := by
  rintro ⟨b, hb⟩
  have h := phi_cob b
  have e : deltaAdd1 Sex.Z b = fun i j k => cZ i j k - tauAdd2 Sex.Z cZ i j k :=
    funext fun i => funext fun j => funext fun k => by rw [hb i j k]; abel
  rw [e] at h
  exact absurd h (by decide +kernel)

theorem nottr : ¬ IsAddCoboundary2Inv Sex.Z (transfer2 Sex cZ) := by
  rintro ⟨b, _, hb⟩
  have h := phi_cob b
  have e : deltaAdd1 Sex.Z b = transfer2 Sex cZ :=
    funext fun i => funext fun j => funext fun k => (hb i j k).symm
  rw [e] at h
  exact absurd h (by decide +kernel)

end OMA.H236352

open OMA.H236352 in
theorem OMA.solution : type_of% @OMA.S_mo_236352.main := by
  refine ⟨fun I S => ⟨p1a S, p1b S, p1c S, p1d S, p1e S, p1f S, p1g S, p1h S, p1i S⟩,
    fun I S => p2 S,
    fun I S hA hAi => ⟨p3a S hA, p3b S hA, p3c S hAi, p3d S hAi, p3e S hAi⟩,
    ⟨Sex, gM, cZ, acycA, acycAi, eulerCoc Sex _ _ hE, cocZ, hE, notcob, notcoh, nottr,
      (p1i Sex gM cZ hE).2.2.1⟩⟩
