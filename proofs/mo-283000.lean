import OMAStatements.S_mo_283000
import Mathlib

-- Problem: mo-283000
-- Upstream: https://mathoverflow.net/questions/283000
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open OMA.S_mo_283000
namespace OMA.Aux_mo_283000
variable {n f g a b : ℕ}

lemma liftU (hn : 1 ≤ n) (d : f ∣ n) (ha : a.Coprime f) :
    ∃ x : ℕ, x.Coprime n ∧ x ≡ a [MOD f] := by
  let : NeZero n := ⟨by omega⟩
  let u := ZMod.unitOfCoprime a ha
  obtain ⟨v,hv⟩ := ZMod.unitsMap_surjective d u
  refine ⟨v.val.val, ZMod.val_coe_unit_coprime v, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  have h := congrArg Units.val hv
  rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_coe] at h
  change _ = (a : ZMod f) at h
  rw [← h, ← map_natCast (ZMod.castHom d (ZMod f)), ZMod.natCast_zmod_val]

def Period (χ : RealDirichletChar n) (m : ℕ) :=
  ∀ x y : ℕ, x.Coprime n → y.Coprime n → x ≡ y [MOD m] → χ.val x = χ.val y

lemma descend (hn : 1 ≤ n) (d : f ∣ n) (χ : RealDirichletChar n) (h : Period χ f) :
    ∃ ψ, Induces n f ψ χ := by
  classical
  choose L hL e using fun x hx => liftU (a := x) hn d hx
  let v := fun x : ℕ => if hx : x.Coprime f then χ.val (L x hx) else 0
  have eq (x y : ℕ) (hy : y.Coprime n) (he : x ≡ y [MOD f]) : v x = χ.val y := by
    have hx : x.Coprime f := he.gcd_eq.trans (hy.of_dvd_right d)
    exact (dif_pos hx).trans (h _ _ (hL x hx) hy ((e x hx).trans he))
  refine ⟨⟨v, ?_, ?_, ?_, ?_⟩, Nat.pos_of_dvd_of_pos d hn, d,
    fun x hx => (eq x x hx .rfl).symm⟩
  · intro x hx
    dsimp [v]
    rw [dif_pos (show x.Coprime f from hx)]
    exact χ.val_coprime _ (hL x hx)
  · intro x hx
    exact dif_neg hx
  · intro x y he
    change x ≡ y [MOD f] at he
    by_cases hy : y.Coprime f
    · exact (eq x _ (hL y hy) (he.trans (e y hy).symm)).trans (eq y _ (hL y hy) (e y hy).symm).symm
    · have hx : ¬ x.Coprime f := fun t => hy (he.gcd_eq.symm.trans t)
      simp [v,hx,hy]
  · intro x y
    by_cases hx : x.Coprime f
    · by_cases hy : y.Coprime f
      · rw [eq _ _ ((hL x hx).mul_left (hL y hy)) ((e x hx).mul (e y hy)).symm,
          χ.val_mul, eq x _ (hL x hx) (e x hx).symm, eq y _ (hL y hy) (e y hy).symm]
      · simp [v, Nat.coprime_mul_iff_left, hy]
    · simp [v, Nat.coprime_mul_iff_left, hx]

lemma minimal (hn : 1 ≤ n) {χ : RealDirichletChar n} {ψ : RealDirichletChar f}
    (i : Induces n f ψ χ) (p : IsPrimitive f ψ) (d : g ∣ f) (h : Period χ g) : f = g := by
  have hf := i.1
  apply le_antisymm _ (Nat.le_of_dvd hf d)
  by_contra! lt
  apply p g (Nat.pos_of_dvd_of_pos d hf) lt d
  apply descend hf d
  intro x y hx hy he
  obtain ⟨u,hu,eu⟩ := liftU hn i.2.1 hx
  obtain ⟨v,hv,ev⟩ := liftU hn i.2.1 hy
  rw [← ψ.val_periodic u x eu, ← ψ.val_periodic v y ev, ← i.2.2 u hu, ← i.2.2 v hv]
  exact h u v hu hv ((eu.of_dvd d).trans (he.trans (ev.of_dvd d).symm))

lemma divides (hn : 1 ≤ n) {χ : RealDirichletChar n} {ψ : RealDirichletChar f}
    {φ : RealDirichletChar g} (i : Induces n f ψ χ) (p : IsPrimitive f ψ)
    (j : Induces n g φ χ) : f ∣ g := by
  suffices f = Nat.gcd f g by exact this.symm ▸ (Nat.gcd_dvd_right f g : Nat.gcd f g ∣ g)
  apply minimal hn i p (Nat.gcd_dvd_left f g)
  intro x y hx hy he
  obtain ⟨z,zx,zy⟩ := Nat.chineseRemainder' he
  have hz : z.Coprime (Nat.lcm f g) :=
    (Nat.Coprime.mul_right (show z.Coprime f from zx.gcd_eq.trans (hx.of_dvd_right i.2.1))
      (show z.Coprime g from zy.gcd_eq.trans (hy.of_dvd_right j.2.1))).of_dvd_right
        (Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..))
  obtain ⟨w,hw,ew⟩ := liftU hn (Nat.lcm_dvd i.2.1 j.2.1) hz
  calc
    _ = χ.val w := by
      rw [i.2.2 x hx,i.2.2 w hw]
      exact ψ.val_periodic _ _ ((ew.of_dvd (Nat.dvd_lcm_left ..)).trans zx).symm
    _ = _ := by
      rw [j.2.2 w hw,j.2.2 y hy]
      exact φ.val_periodic _ _ ((ew.of_dvd (Nat.dvd_lcm_right ..)).trans zy)

lemma bez (a b : ℕ) : (a : ℤ) * (extGcd a b).1 + b * (extGcd a b).2 = ↑(a.gcd b) := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    cases a with
    | zero => simp [extGcd]
    | succ k =>
      have t := ih (b % (k+1)) (Nat.mod_lt _ (by omega)) (k+1)
      rw [extGcd, Nat.gcd_rec (k+1) b, ← t]
      dsimp only
      have e : (↑(b % (k+1)) : ℤ) + ↑(k+1 : ℕ) * ↑(b / (k+1)) = ↑b := by
        exact_mod_cast Nat.mod_add_div b (k+1)
      linear_combination -(extGcd (b % (k+1)) (k+1)).1 * e

lemma inv (hf : 1 ≤ f) (ha : a.Coprime f) : a * modInv f a ≡ 1 [MOD f] := by
  apply Int.natCast_modEq_iff.mp
  rw [Nat.cast_mul, Nat.cast_one, modInv, if_neg (by omega), Int.toNat_of_nonneg
    (Int.emod_nonneg _ (by omega)), Int.add_emod, Int.emod_self, add_zero, Int.emod_emod, Int.emod_emod]
  have e := bez a f
  rw [ha.gcd_eq_one, Nat.cast_one] at e
  apply (Int.ModEq.mul_left (a : ℤ) (Int.mod_modEq _ _)).trans
  rw [Int.modEq_iff_dvd]
  exact ⟨(extGcd a f).2, by linarith⟩

lemma one (χ : RealDirichletChar f) : χ.val 1 = 1 := by
  have h := χ.val_mul 1 1
  rw [one_mul] at h
  rcases χ.val_coprime 1 (by simp) with e|e <;> rw [e] at h ⊢
  norm_num at h

lemma mem : a ∈ unitsList f ↔ a < f ∧ a.Coprime f := by
  simp [unitsList,Nat.Coprime]

lemma free (hf : 1 ≤ f) (p : ℕ) : primeFreePart f p ∣ f := by
  induction f using Nat.strong_induction_on with
  | h f ih =>
    rw [primeFreePart]
    split
    next t =>
      exact dvd_trans (ih _ (Nat.div_lt_self hf t.1)
        (Nat.div_pos (Nat.le_of_dvd hf t.2.2) (by omega))) (Nat.div_dvd_of_dvd t.2.2)
    exact dvd_refl _

def rat : Q → ℚ := Quotient.lift (fun x : QRat => (x.1 : ℚ) / ↑(x.2+1 : ℕ)) (by
  intro x y h
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  change qRel x y at h
  unfold qRel at h
  exact_mod_cast h)

lemma inj : Function.Injective rat := by
  intro x y
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      intro e
      apply Quotient.sound
      change qRel x y
      change (x.1 : ℚ) / ↑(x.2+1 : ℕ) = (y.1 : ℚ) / ↑(y.2+1 : ℕ) at e
      have h := (div_eq_div_iff (by positivity) (by positivity)).mp e
      unfold qRel
      exact_mod_cast h

lemma ri (z : ℤ) : rat (Q.ofInt z) = z := by
  change (z : ℚ) / ↑(0+1 : ℕ) = _
  simp

lemma rm (x y : Q) : rat (Q.mul x y) = rat x * rat y := by
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      change (↑(x.1*y.1) : ℚ) / ↑((x.2+1)*(y.2+1)-1+1 : ℕ) =
        (x.1 : ℚ) / ↑(x.2+1 : ℕ) * ((y.1 : ℚ) / ↑(y.2+1 : ℕ))
      rw [Nat.sub_add_cancel (by exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)),
        Nat.cast_mul, Int.cast_mul, div_mul_div_comm]

lemma ra (x y : Q) : rat (Q.add x y) = rat x + rat y := by
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      change (↑(x.1*↑(y.2+1 : ℕ)+y.1*↑(x.2+1 : ℕ)) : ℚ) / ↑((x.2+1)*(y.2+1)-1+1 : ℕ) =
        (x.1 : ℚ) / ↑(x.2+1 : ℕ) + (y.1 : ℚ) / ↑(y.2+1 : ℕ)
      rw [Nat.sub_add_cancel (by exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)),
        Nat.cast_mul, div_add_div _ _ (by positivity) (by positivity)]
      push_cast
      ring

lemma rd (x : Q) (k : ℕ) : rat (Q.divNat x k) = rat x / k := by
  cases k with
  | zero => simp [Q.divNat,Q.zero,ri]
  | succ k =>
    rw [Q.divNat]; erw [rm]
    change rat x * ((↑(1 : ℤ) : ℚ) / ↑(k+1 : ℕ)) = _
    simp [div_eq_mul_inv]

lemma frob (hf : 1 ≤ f) (χ : RealDirichletChar f) (pr : IsPrimitive f χ)
    (p : ℕ) (hp : IsPrime p) :
    IsFrobCharPoly f p χ (polyEulerFactor (χ.val p)) ∧
    (p ∣ f → (∀ v : Q, IsInertiaInvariant f p χ v → v = Q.zero) ∧
      polyEulerFactor (χ.val p) = [Q.one] ∧ polyDeg (polyEulerFactor (χ.val p)) = 0) ∧
    (¬ p ∣ f → (∀ v : Q, IsInertiaInvariant f p χ v) ∧
      polyDeg (polyEulerFactor (χ.val p)) = 1) := by
  have cp := (Nat.prime_def.mpr hp).coprime_iff_not_dvd (n := f)
  by_cases d : p ∣ f
  · have z := χ.val_not_coprime p (fun h => cp.mp h d)
    have allz : ∀ v, IsInertiaInvariant f p χ v → v = Q.zero := by
      intro v hv
      by_contra vn
      have nz : rat v ≠ 0 := fun h => vn (inj (by simpa [Q.zero,ri] using h))
      have dv := free hf p
      have lt : primeFreePart f p < f := by
        rw [primeFreePart, dif_pos ⟨hp.1,hf,d⟩]
        exact lt_of_le_of_lt (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hf d)
          (by have := hp.1; omega)) (free (Nat.div_pos (Nat.le_of_dvd hf d)
          (by have := hp.1; omega)) p)) (Nat.div_lt_self hf hp.1)
      apply pr _ (Nat.pos_of_dvd_of_pos dv hf) lt dv
      apply descend hf dv
      intro x y hx hy he
      let t := y * modInv f x
      have tx : x * t ≡ y [MOD f] := by
        unfold t
        rw [mul_left_comm]
        simpa using (inv hf hx).mul_left y
      have ht : t.Coprime f := (Nat.coprime_mul_iff_left.mp
        (show (x*t).Coprime f from tx.gcd_eq.trans hy)).2
      have et : t ≡ 1 [MOD primeFreePart f p] := by
        apply Nat.ModEq.cancel_left_of_coprime (hx.of_dvd_right dv).symm.gcd_eq_one
        rw [mul_one]
        exact (tx.of_dvd dv).trans he.symm
      have m := Nat.mod_modEq t f
      have eq := congrArg rat (hv (t%f) ⟨Nat.mod_lt _ hf,m.gcd_eq.trans ht,
        (m.of_dvd dv).trans et⟩)
      rw [rm,ri,χ.val_periodic _ _ m] at eq
      have u : χ.val t = 1 := by
        exact_mod_cast (mul_right_cancel₀ nz (eq.trans (one_mul (rat v)).symm))
      rw [← χ.val_periodic _ _ tx, χ.val_mul,u,mul_one]
    simp [IsFrobCharPoly,d,z,polyEulerFactor,polyDeg]
    exact allz
  · have s := χ.val_coprime p (cp.mpr d)
    have nz : χ.val p ≠ 0 := by omega
    have h : ∀ v, IsInertiaInvariant f p χ v := by
      intro v a ha
      have e := ha.2.2
      rw [primeFreePart, dif_neg (by simp [d])] at e
      apply inj
      simp [rm,ri,χ.val_periodic a 1 e,one χ]
    simp [IsFrobCharPoly,h,d,nz,polyEulerFactor,polyDeg,s]

def U (f : ℕ) := (unitsList f).toFinset
def T (f g a : ℕ) := modInv f a * g % f

lemma um : a ∈ U f ↔ a < f ∧ a.Coprime f := by simp [U,mem]
lemma ul : a ∈ U f ↔ a ∈ unitsList f := by simp [U]

lemma tm (hf : 1 ≤ f) (ha : a ∈ U f) : a * T f g a ≡ g [MOD f] := by
  apply ((Nat.mod_modEq _ _).mul_left a).trans
  rw [← mul_assoc]
  simpa using (inv hf (um.mp ha).2).mul_right g

lemma tu (hf : 1 ≤ f) (hg : g.Coprime f) (ha : a ∈ U f) : T f g a ∈ U f :=
  um.mpr ⟨Nat.mod_lt _ hf, (Nat.coprime_mul_iff_left.mp
    (show (a*T f g a).Coprime f from (tm hf ha).gcd_eq.trans hg)).2⟩

lemma perm (hf : 1 ≤ f) (hg : g.Coprime f) (F : ℕ → ℚ) :
    ∑ a ∈ U f, F (T f g a) = ∑ a ∈ U f, F a := by
  have iv (a) (ha : a ∈ U f) : T f g (T f g a) = a := by
    have ht := tu hf hg ha
    have e : T f g (T f g a) ≡ a [MOD f] := by
      apply Nat.ModEq.cancel_left_of_coprime (um.mp ht).2.symm.gcd_eq_one
      rw [mul_comm _ a]
      exact (tm hf ht).trans (tm hf ha).symm
    exact e.eq_of_lt_of_lt (um.mp (tu hf hg ht)).1 (um.mp ha).1
  exact Finset.sum_bij' (fun a _ => T f g a) (fun a _ => T f g a)
    (fun _ => tu hf hg) (fun _ => tu hf hg) iv iv (fun _ _ => rfl)

def C (χ : RealDirichletChar f) (a : ℕ) : ℚ := χ.val a

lemma ct (hf : 1 ≤ f) (χ : RealDirichletChar f) (ha : a ∈ U f) :
    C χ (T f g a) = C χ a * C χ g := by
  have h := χ.val_periodic _ _ (tm (g := g) hf ha)
  rw [χ.val_mul] at h
  unfold C
  rw [← h]
  rcases χ.val_coprime a (um.mp ha).2 with e|e <;> simp [e]

lemma rs (l : List ℕ) (hl : l.Nodup) (F : ℕ → Q) :
    rat (sumQ (l.map F)) = ∑ a ∈ l.toFinset, rat (F a) := by
  induction l with
  | nil => simp [sumQ,Q.zero,ri]
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    simp [sumQ,ra,ih hl.2,hl.1]

lemma conv (α β : ℕ → Q) (g : ℕ) :
    rat (corrMul f α β g) = ∑ a ∈ U f, rat (α a) * rat (β (T f g a)) := by
  unfold corrMul
  rw [rs (unitsList f) (List.nodup_range.filter _)]
  simp only [rm,U,T]

def D (f : ℕ) : ℚ := (unitsList f).length

lemma proj (χ : RealDirichletChar f) (a : ℕ) :
    rat (artinProjector f χ a) = C χ a / D f := by rw [artinProjector,rd,ri]; rfl

lemma formula (hf : 1 ≤ f) (χ : RealDirichletChar f) (v : ℕ → Q) (hg : g.Coprime f) :
    rat (corrMul f (artinProjector f χ) v g) =
      C χ g * ∑ a ∈ U f, C χ a / D f * rat (v a) := by
  rw [conv, ← perm hf hg (fun a => C χ a / D f * rat (v a)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [proj,ct hf χ ha]
  unfold C
  rcases χ.val_coprime g hg with e|e <;> simp [e,neg_div]

lemma orth (hf : 1 ≤ f) (χ : RealDirichletChar f) (h : ¬ IsTrivial f χ) :
    ∑ a ∈ U f, C χ a = 0 := by
  unfold IsTrivial at h
  push Not at h
  obtain ⟨g,hg,e⟩ := h
  have m := (χ.val_coprime g hg).resolve_left e
  have eq := perm hf (show g.Coprime f from hg) (C χ)
  have t : ∑ a ∈ U f, C χ (T f g a) = -∑ a ∈ U f, C χ a := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    rw [ct hf χ ha]
    simp [C,m]
  linarith

lemma fixed (hf : 1 ≤ f) (χ : RealDirichletChar f) (v : ℕ → Q)
    (k : ℚ) (hv : ∀ a, rat (v a) = C χ a * k) : InRealization f χ v := by
  intro g hg
  apply inj
  have card : ((U f).card : ℚ) = D f := by
    have nd : (unitsList f).Nodup := List.nodup_range.filter _
    rw [U,List.toFinset_card_of_nodup nd]; rfl
  have nz : D f ≠ 0 := by
    rw [← card]
    exact_mod_cast (Finset.card_pos.mpr ⟨g,ul.mpr hg⟩).ne'
  rw [formula hf χ v (mem.mp hg).2,hv]
  congr 1
  calc
    _ = ∑ _a ∈ U f, k / D f := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [hv]
      unfold C
      rcases χ.val_coprime a (um.mp ha).2 with e|e <;> rw [e] <;> push_cast <;> ring
    _ = k := by rw [Finset.sum_const,nsmul_eq_mul,card,mul_div_cancel₀ _ nz]

lemma motive (f : ℕ) (hf : 1 ≤ f) (χ0 : RealDirichletChar f) :
      corrEq f (corrMul f (artinProjector f χ0) (artinProjector f χ0)) (artinProjector f χ0) ∧
      (¬ IsTrivial f χ0 →
        corrEq f (corrMul f (trivialProjector f) (artinProjector f χ0)) (fun _ => Q.zero) ∧
        corrEq f (corrMul f (artinProjector f χ0) (trivialProjector f)) (fun _ => Q.zero)) ∧
      ∃ v0 : Nat → Q,
        InRealization f χ0 v0 ∧
        (∃ g, g ∈ unitsList f ∧ v0 g ≠ Q.zero) ∧
        (∀ v, InRealization f χ0 v →
          ∃ c : Q, corrEq f v (fun g => Q.mul c (v0 g)) ∧
            ∀ c' : Q, corrEq f v (fun g => Q.mul c' (v0 g)) → c' = c) ∧
        (∀ h, h ∈ unitsList f → ∀ v, InRealization f χ0 v →
          corrEq f (galoisAct f h v) (fun g => Q.mul (Q.ofInt (χ0.val h)) (v g))) := by
  have r : 1%f ∈ unitsList f := mem.mpr ⟨Nat.mod_lt _ hf,
    (Nat.mod_modEq 1 f).gcd_eq.trans (by simp)⟩
  have e : χ0.val (1%f) = 1 := (χ0.val_periodic _ _ (Nat.mod_modEq 1 f)).trans (one χ0)
  have span (v) (hv : InRealization f χ0 v) (g) (hg : g ∈ unitsList f) :
      rat (v g) = C χ0 g * rat (v (1%f)) := by
    calc
      _ = C χ0 g * ∑ a ∈ U f, C χ0 a / D f * rat (v a) :=
        (congrArg rat (hv g hg)).symm.trans (formula hf χ0 v (mem.mp hg).2)
      _ = _ := by
        have h := (congrArg rat (hv _ r)).symm.trans (formula hf χ0 v (mem.mp r).2)
        simp only [C,e,Int.cast_one,one_mul] at h
        rw [h]; rfl
  refine ⟨fixed hf χ0 _ (1 / D f) (fun a => by rw [proj]; ring), ?_,
    fun a => Q.ofInt (χ0.val a), fixed hf χ0 _ 1 (fun a => by rw [ri,mul_one]; rfl),
    ⟨_,r,?_⟩, ?_, ?_⟩
  · intro hn
    have z := orth hf χ0 hn
    constructor
    · intro g hg
      apply inj
      rw [conv]
      have t := (perm hf (mem.mp hg).2 (C χ0)).trans z
      simp only [trivialProjector,rd,Q.one,Q.zero,ri,Int.cast_one,Int.cast_zero,proj,
        ← Finset.mul_sum,← Finset.sum_div,t,zero_div,mul_zero]
    · intro g hg
      apply inj
      rw [formula hf χ0 _ (mem.mp hg).2]
      simp only [trivialProjector,rd,Q.one,Q.zero,ri,Int.cast_one,Int.cast_zero,
        ← Finset.sum_mul,← Finset.sum_div,z,zero_div,zero_mul,mul_zero]
  · intro h
    have t := congrArg rat h
    simp [Q.zero,ri,e] at t
  · intro v hv
    refine ⟨v (1%f), ?_, ?_⟩
    · intro g hg
      apply inj
      rw [span v hv g hg,rm,ri,mul_comm]; rfl
    · intro c hc
      apply inj
      have t := congrArg rat (hc _ r)
      rw [rm,ri,e,Int.cast_one,mul_one] at t
      exact t.symm
  · intro h hh v hv g hg
    apply inj
    change rat (v (T f g h)) = _
    rw [span v hv _ (ul.mp (tu hf (mem.mp hg).2 (ul.mpr hh))),ct hf χ0 (ul.mpr hh),
      rm,ri,span v hv g hg,mul_assoc]
    rfl

lemma four : IsPrimitive 4 chi4 := by
  intro f hf lt d h
  obtain ⟨ψ,_,_,e⟩ := h
  have t := e 3 (by decide)
  have s : 3 % f = 1 % f := by
    interval_cases f <;> first | decide | contradiction
  rw [ψ.val_periodic _ _ s,one ψ] at t
  exact (by decide : chi4.val 3 ≠ 1) t

end OMA.Aux_mo_283000
open OMA.Aux_mo_283000

theorem OMA.solution : type_of% @OMA.S_mo_283000.main := by
  classical
  refine ⟨?_, fun _ hf => frob hf, ?_, motive, ?_⟩
  · intro n hn χ
    have ex : ∃ f, ∃ ψ, Induces n f ψ χ := ⟨n,χ,hn,dvd_refl _,fun _ _ => rfl⟩
    obtain ⟨ψ,i⟩ := Nat.find_spec ex
    have pr : IsPrimitive (Nat.find ex) ψ := by
      intro g _ lt _ h
      obtain ⟨φ,j⟩ := h
      apply Nat.find_min ex lt
      exact ⟨φ,j.1,dvd_trans j.2.1 i.2.1,fun x hx =>
        (i.2.2 x hx).trans (j.2.2 x ((show x.Coprime n from hx).of_dvd_right i.2.1))⟩
    refine ⟨_,ψ,i,pr,?_⟩
    intro g φ j q
    have eq := Nat.dvd_antisymm (divides hn j q i) (divides hn i pr j)
    subst g
    refine ⟨rfl,?_⟩
    intro a
    by_cases h : a.Coprime (Nat.find ex)
    · obtain ⟨x,hx,e⟩ := liftU hn i.2.1 h
      rw [← φ.val_periodic x a e,← ψ.val_periodic x a e,← j.2.2 x hx,← i.2.2 x hx]
    · rw [φ.val_not_coprime _ h,ψ.val_not_coprime _ h]
  · intro n f _ χ ψ i
    constructor
    · intro e p hp d
      by_contra nf
      have cp := (Nat.prime_def.mpr hp).coprime_iff_not_dvd (n := n)
      have z := χ.val_not_coprime p (fun h => cp.mp h d)
      have s := ψ.val_coprime p ((Nat.prime_def.mpr hp).coprime_iff_not_dvd.mpr nf)
      have nz : ψ.val p ≠ 0 := by omega
      simpa [polyEulerFactor,z,nz] using e p hp
    · intro h p hp
      have pp := Nat.prime_def.mpr hp
      by_cases d : p ∣ n
      · rw [χ.val_not_coprime _ (fun t => pp.coprime_iff_not_dvd.mp t d),
          ψ.val_not_coprime _ (fun t => pp.coprime_iff_not_dvd.mp t (h p hp d))]
      · rw [i.2.2 _ (pp.coprime_iff_not_dvd.mpr d)]
  · have i : Induces 12 4 chi4 chi12 :=
      ⟨by decide,by decide,fun a h => by simp [chi12,h]⟩
    refine ⟨four,i,fun h => h 4 (by decide) (by decide) (by decide) ⟨chi4,i⟩,
      rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    intro h
    exact (by decide : (1 : ℕ) ≠ 2) (congrArg List.length h)
