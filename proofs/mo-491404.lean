import OMAStatements.S_mo_491404
import Mathlib

-- Problem: mo-491404
-- Upstream: https://mathoverflow.net/questions/491404
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_491404
open OMA.S_mo_491404

theorem qi (q a b : Nat) : qInt q (a+b) = qInt q a + q^a * qInt q b := by
  induction a with
  | zero => simp [qInt]
  | succ a ih => rw [Nat.succ_add, qInt, ih, qInt, pow_succ]; ring

theorem qb (q n k : Nat) (h : k ≤ n) :
    qBinom q n k * qFact q k * qFact q (n-k) = qFact q n := by
  induction n generalizing k with
  | zero => obtain rfl : k = 0 := by omega
            simp [qBinom, qFact]
  | succ n ih =>
    cases k with
    | zero => simp [qBinom, qFact]
    | succ k =>
      rw [qBinom, Nat.succ_sub_succ_eq_sub, add_mul, add_mul]
      have h₂ := ih k (by omega)
      have h₁ : qBinom q n (k+1) * qFact q (k+1) * qFact q (n-k) =
          qInt q (n-k) * qFact q n := by
        by_cases e : k = n
        · simp [e, qInt, show qBinom q n (n+1) = 0 from by
            suffices ∀ i j, i < j → qBinom q i j = 0 from this n _ (by omega)
            intro i
            induction i with
            | zero => rintro (_|j) hj <;> simp_all [qBinom]
            | succ i hi =>
              rintro (_|j) hj
              · omega
              rw [qBinom, hi _ (by omega), hi _ (by omega)]; simp]
        conv => lhs; rhs; rw [show n-k = n-(k+1)+1 by omega, qFact]
        rw [show n-(k+1)+1 = n-k by omega, ← ih (k+1) (by omega)]
        ring
      rw [mul_assoc (q^(k+1)), mul_assoc (q^(k+1)), h₁, qFact.eq_2 q k, qFact.eq_2 q n]
      rw [show qInt q (n+1) = qInt q (k+1) + q^(k+1)*qInt q (n-k) by
        rw [← qi, show k+1+(n-k) = n+1 by omega]]
      conv => rhs; rhs; rw [← h₂]
      rw [← h₂]
      ring

theorem geom (q n : Nat) (h : 1 ≤ q) : q^n = (q-1)*qInt q n + 1 := by
  induction n with
  | zero => simp [qInt]
  | succ n ih =>
    rw [pow_succ, ih, qInt]
    have e : q-1+1 = q := by omega
    nlinarith [congrArg (fun x => x * ((q-1)*qInt q n)) e]

theorem gl (q n i : Nat) (h : 1 ≤ q) (hi : i ≤ n) :
    glOrderAux q n i * qFact q (n-i) =
    (q-1)^i * q^(i*(i-1)/2) * qFact q n := by
  induction i with
  | zero => simp [glOrderAux]
  | succ i ih =>
    have e : q^n - q^i = q^i * ((q-1)*qInt q (n-i)) := by
      conv => lhs; lhs; rw [← Nat.add_sub_of_le (show i ≤ n by omega), pow_add, geom q (n-i) h]
      simp [mul_add]
    have d : (i+1)*(i+1-1)/2 = i*(i-1)/2 + i := by
      rw [Nat.add_sub_cancel, add_mul, one_mul, Nat.mul_sub, mul_one]
      have : i ≤ i*i := Nat.le_mul_self i
      omega
    rw [glOrderAux, e, d, pow_add, pow_succ, show n-i = n-(i+1)+1 by omega]
    specialize ih (by omega)
    rw [show n-i = n-(i+1)+1 by omega, qFact] at ih
    linear_combination (q-1)*q^i * ih

variable (K : FinField)

theorem az (x : Fin K.q) : K.add x K.zero = x := by rw [K.add_comm, K.zero_add]
theorem mo (x : Fin K.q) : K.mul x K.one = x := by rw [K.mul_comm, K.one_mul]
theorem ac (x y z : Fin K.q) (h : K.add x y = K.add x z) : y = z := by
  have e := congrArg (K.add (K.neg x)) h
  simpa only [← K.add_assoc, K.add_comm (K.neg x) x, K.add_neg, K.zero_add] using e
theorem mz (x : Fin K.q) : K.mul x K.zero = K.zero := by
  apply ac K (K.mul x K.zero)
  rw [← K.left_distrib, K.zero_add, az]
theorem zm (x : Fin K.q) : K.mul K.zero x = K.zero := by rw [K.mul_comm, mz]
theorem mulz (x y : Fin K.q) : K.mul x y = K.zero ↔ x = K.zero ∨ y = K.zero := by
  constructor
  · intro h
    by_cases e : x = K.zero
    · exact .inl e
    right
    rw [← K.one_mul y, ← K.mul_inv x e, K.mul_comm x, K.mul_assoc, h, mz]
  · rintro (rfl|rfl)
    · exact zm K _
    · exact mz K _

theorem solve (a b x : Fin K.q) (hb : b ≠ K.zero) :
    K.add a (K.mul x b) = K.zero ↔ x = K.mul (K.neg a) (K.inv b) := by
  constructor
  · intro h
    have e : K.mul x b = K.neg a := ac K a _ _ (h.trans (K.add_neg a).symm)
    rw [← e, K.mul_assoc, K.mul_inv b hb, mo]
  · rintro rfl
    rw [K.mul_assoc, K.mul_comm (K.inv b), K.mul_inv b hb, mo, K.add_neg]

theorem lin (m : Partition3) (v : Vec3 K) :
    LineInv K m v ↔ nilpOp K m v = (K.zero,K.zero,K.zero) := by
  constructor
  · rintro ⟨c,h⟩
    by_cases e : c = K.zero
    · rw [h,e]; simp [smul3, zm]; rfl
    cases m <;> simp only [nilpOp, smul3] at * <;>
      grind [mulz]
  · intro h
    exact ⟨K.zero, by rw [h]; simp [smul3, zm]; rfl⟩

theorem plane (m : Partition3) (w : Vec3 K) (hw : IsNormVec3 K w) :
    PlaneInv K m w ↔ match m with
      | .p3 => w.1 = K.zero ∧ w.2.1 = K.zero
      | .p21 => w.1 = K.zero
      | .p111 => True := by
  have hf (h : ∀ x : Vec3 K, dot3 K w x = K.zero → K.mul w.1 x.2.1 = K.zero ∨
      K.add (K.mul w.1 x.2.1) (K.mul w.2.1 x.2.2) = K.zero) : w.1 = K.zero := by
    rcases hw with e|e|e
    · specialize h (K.neg w.2.1,K.one,K.zero) (by
        simp only [dot3,e,K.one_mul,mo,mz,az,K.add_comm (K.neg _),K.add_neg])
      simpa only [mo,mz,az,or_self] using h
    · exact e.1
    · exact e.1
  cases m with
  | p111 => simp [PlaneInv, nilpOp, dot3, mz, K.zero_add]
  | p21 =>
    constructor
    · intro h
      exact hf fun x hx => .inl (by simpa only [nilpOp,dot3,mz,az] using h x hx)
    · intro e
      simp only at e
      simp [PlaneInv, nilpOp, dot3, e, zm, mz, K.zero_add]
  | p3 =>
    constructor
    · intro h
      have e := hf fun x hx => .inr (by simpa only [nilpOp,dot3,mz,az] using h x hx)
      refine ⟨e, ?_⟩
      rcases hw with a|a|a
      · exact (K.one_ne_zero (a.symm.trans e)).elim
      · specialize h (K.zero,K.neg w.2.2,K.one) (by
          simp only [dot3,a.2,K.one_mul,mo,mz,K.zero_add,K.add_comm (K.neg _),K.add_neg])
        simpa only [dot3,nilpOp,e,zm,K.zero_add,mo,mz,az] using h
      · exact a.2.1
    · rintro ⟨e,f⟩
      simp [PlaneInv,nilpOp,dot3,e,f,zm,mz,K.zero_add]

theorem count {A B C : Type} (g : A → C) (hg : Function.Injective g)
    (f : B → C) (hf : Function.Injective f)
    (good : ∀ b, ∃ a, g a = f b) (full : ∀ a, ∃ b, f b = g a) :
    Nat.card A = Nat.card B := by
  have e : Set.range g = Set.range f := by
    ext x
    constructor
    · rintro ⟨a,rfl⟩; exact full a
    · rintro ⟨b,rfl⟩; exact good b
  rw [Nat.card_congr (Equiv.ofInjective g hg), e, ← Nat.card_congr (Equiv.ofInjective f hf)]

theorem finish {A : Type} [Finite A] {n : Nat} (h : Nat.card A = n) : EquivFin A n := by
  subst n
  let e := Finite.equivFin A
  exact ⟨e,e.symm,e.left_inv,e.right_inv⟩

abbrev L (m : Partition3) := {l : Line3 K // LineInv K m l.val}
abbrev W (m : Partition3) (v : Vec3 K) :=
  {w : Plane3 K // PlaneInv K m w.val ∧ dot3 K w.val v = K.zero}

theorem lines (m : Partition3) : Nat.card (L K m) = spalt12Count m K.q := by
  have ne := K.one_ne_zero
  have en {B : Type} (f : B → Vec3 K) (hf : Function.Injective f)
      (good : ∀ b, IsNormVec3 K (f b) ∧ LineInv K m (f b))
      (full : ∀ v, IsNormVec3 K v → LineInv K m v → ∃ b, f b = v) :
      Nat.card (L K m) = Nat.card B :=
    count (fun l : L K m => l.val.val) (by intro a b h; exact Subtype.ext (Subtype.ext h))
      f hf (fun b => ⟨⟨⟨_,(good b).1⟩,(good b).2⟩,rfl⟩)
      (fun a => full _ a.val.property a.property)
  cases m with
  | p3 =>
    rw [en (fun _ : Unit => (K.one,K.zero,K.zero)) (by exact fun _ _ _ => Subsingleton.elim _ _)]
    · simp [spalt12Count,kfTilde]
    · intro _; exact ⟨by simp [IsNormVec3], (lin K _ _).mpr rfl⟩
    · rintro ⟨x,y,z⟩
      erw [lin]
      simp [IsNormVec3,Vec3,nilpOp]
      grind
  | p21 =>
    rw [en (Sum.elim (fun z : Fin K.q => (K.one,K.zero,z))
      (fun _ : Unit => (K.zero,K.zero,K.one))) (by
        rintro (a|a) (b|b) <;> simp [Vec3,ne,Ne.symm ne])]
    · simp [spalt12Count,kfTilde,add_comm]
    · rintro (a|a)
      all_goals exact ⟨by simp [IsNormVec3,Vec3], (lin K _ _).mpr rfl⟩
    · rintro ⟨x,y,z⟩ h i
      erw [lin] at i
      simp [nilpOp,Vec3] at i
      rcases h with h|h|h
      · exact ⟨.inl z,by simp_all [Vec3]⟩
      · grind
      · exact ⟨.inr (),by simp_all [Vec3]⟩
  | p111 =>
    rw [en (Sum.elim (fun p : Fin K.q × Fin K.q => (K.one,p.1,p.2))
      (Sum.elim (fun z : Fin K.q => (K.zero,K.one,z))
        (fun _ : Unit => (K.zero,K.zero,K.one)))) (by
          rintro (⟨a,b⟩|a|a) (⟨c,d⟩|c|c) <;> simp [Vec3,ne,Ne.symm ne])]
    · simp [spalt12Count,kfTilde]; ring
    · rintro (a|a|a)
      all_goals exact ⟨by simp [IsNormVec3,Vec3], (lin K _ _).mpr rfl⟩
    · rintro ⟨x,y,z⟩ (h|h|h) _
      · exact ⟨.inl (y,z),by simp_all [Vec3]⟩
      · exact ⟨.inr (.inl z),by simp_all [Vec3]⟩
      · exact ⟨.inr (.inr ()),by simp_all [Vec3]⟩

theorem wCount (m : Partition3) (v : Vec3 K) {B : Type} (f : B → Vec3 K)
    (hf : Function.Injective f)
    (good : ∀ b, IsNormVec3 K (f b) ∧ PlaneInv K m (f b) ∧ dot3 K (f b) v = K.zero)
    (full : ∀ w, IsNormVec3 K w → PlaneInv K m w → dot3 K w v = K.zero → ∃ b, f b = w) :
    Nat.card (W K m v) = Nat.card B :=
  count (fun l : W K m v => l.val.val) (by intro a b h; exact Subtype.ext (Subtype.ext h))
    f hf (fun b => ⟨⟨⟨_,(good b).1⟩,(good b).2⟩,rfl⟩)
    (fun a => full _ a.val.property a.property.1 a.property.2)

theorem lastZero (m : Partition3) (hm : m = .p21 ∨ m = .p111) :
    Nat.card (W K m (K.one,K.zero,K.zero)) = K.q + 1 := by
  have ne := K.one_ne_zero
  erw [wCount K m _ (Sum.elim (fun c : Fin K.q => (K.zero,K.one,c))
    (fun _ : Unit => (K.zero,K.zero,K.one))) (by
      rintro (a|a) (b|b) <;> simp [Vec3,ne,Ne.symm ne])]
  · simp
  · rintro (a|a) <;> rcases hm with rfl|rfl <;>
      simp [Vec3,IsNormVec3,PlaneInv,dot3,nilpOp,zm,mz,K.zero_add]
  · rintro ⟨a,b,c⟩ h _ d
    simp [dot3,mo,mz,az] at d
    rcases h with h|h|h
    · grind
    · exact ⟨.inl c,by simp_all [Vec3]⟩
    · exact ⟨.inr (),by simp_all [Vec3]⟩

theorem allW (v : Vec3 K) (hv : IsNormVec3 K v) :
    Nat.card (W K .p111 v) = K.q + 1 := by
  obtain ⟨x,y,z⟩ := v
  have ne := K.one_ne_zero
  by_cases hz : z = K.zero
  · subst z
    by_cases hy : y = K.zero
    · subst y
      have hx : x = K.one := by grind [IsNormVec3]
      subst x
      exact lastZero K _ (.inr rfl)
    erw [wCount K _ _ (Sum.elim (fun c : Fin K.q => (K.one,K.mul (K.neg x) (K.inv y),c))
      (fun _ : Unit => (K.zero,K.zero,K.one))) (by
        rintro (a|a) (b|b) <;> simp [Vec3,ne,Ne.symm ne])]
    · simp
    · rintro (a|a) <;>
        simp [Vec3,IsNormVec3,PlaneInv,nilpOp,dot3,mz,zm,K.one_mul,K.zero_add,az,solve K _ y _ hy]
    · rintro ⟨a,b,c⟩ h _ d
      simp only [dot3,mz,az] at d
      rcases h with h|h|h
      · change a = K.one at h
        rw [h,K.one_mul,solve K _ y _ hy] at d
        exact ⟨.inl c,by simp [Vec3,h,d]⟩
      · dsimp at h; simp [h.1,h.2,zm,K.one_mul,K.zero_add,hy] at d
      · exact ⟨.inr (),by simp_all [Vec3]⟩
  erw [wCount K _ _ (Sum.elim
    (fun b : Fin K.q => (K.one,b,K.mul (K.neg (K.add x (K.mul b y))) (K.inv z)))
    (fun _ : Unit => (K.zero,K.one,K.mul (K.neg y) (K.inv z)))) (by
      rintro (a|a) (b|b) <;> simp [Vec3,ne,Ne.symm ne]; grind)]
  · simp
  · rintro (a|a) <;>
      simp [Vec3,IsNormVec3,PlaneInv,nilpOp,dot3,mz,zm,K.one_mul,K.zero_add,solve K _ z _ hz]
  · rintro ⟨a,b,c⟩ h _ d
    simp only [dot3,solve K _ z _ hz] at d
    rcases h with h|h|h
    · exact ⟨.inl b,by simp_all [Vec3,K.one_mul]⟩
    · exact ⟨.inr (),by simp_all [Vec3,K.one_mul,zm,K.zero_add]⟩
    · dsimp at h; simp [h.1,h.2.1,h.2.2,zm,K.zero_add] at d
      have e := (solve K K.zero z K.one hz).mpr d
      simp [K.zero_add,K.one_mul,hz] at e

def axis : L K .p21 :=
  ⟨⟨(K.one,K.zero,K.zero),.inl rfl⟩,(lin K _ _).mpr rfl⟩

theorem coords (l : L K .p21) :
    l.val.val.2.1 = K.zero ∧ (l.val.val.2.2 = K.zero ↔ l = axis K) := by
  obtain ⟨⟨⟨x,y,z⟩,h⟩,i⟩ := l
  have d := (lin K _ _).mp i
  simp [nilpOp,Vec3] at d
  refine ⟨d,fun hz => ?_,fun e => ?_⟩
  · change z = K.zero at hz
    have ne := K.one_ne_zero
    have hx : x = K.one := by grind [IsNormVec3]
    exact Subtype.ext (Subtype.ext (by simp [axis,Vec3,hx,d,hz]))
  · exact congrArg (fun a : L K .p21 => a.val.val.2.2) e

theorem midW (l : L K .p21) (h : l ≠ axis K) :
    Nat.card (W K .p21 l.val.val) = 1 := by
  have e := (coords K l).1
  have d := mt (coords K l).2.mp h
  rw [wCount K _ _ (fun _ : Unit => (K.zero,K.one,K.zero))
    (fun _ _ _ => Subsingleton.elim _ _)]
  · simp
  · intro _
    simp [IsNormVec3,PlaneInv,nilpOp,dot3,zm,mz,e,K.zero_add]
  · rintro ⟨a,b,c⟩ hn hp hd
    have ha : a = K.zero := (plane K _ _ hn).mp hp
    simp [dot3,ha,e,zm,mz,K.zero_add,mulz,d] at hd
    have ne := K.one_ne_zero
    have hb : b = K.one := by grind [IsNormVec3]
    exact ⟨(),by simp [Vec3,ha,hb,hd]⟩

theorem regW (l : L K .p3) : Nat.card (W K .p3 l.val.val) = 1 := by
  have e := (lin K _ _).mp l.property
  have d : l.val.val.2.2 = K.zero := congrArg (fun v : Vec3 K => v.2.1) e
  rw [wCount K _ _ (fun _ : Unit => (K.zero,K.zero,K.one))
    (fun _ _ _ => Subsingleton.elim _ _)]
  · simp
  · intro _
    simp [IsNormVec3,PlaneInv,nilpOp,dot3,zm,mz,d,K.zero_add]
  · rintro ⟨a,b,c⟩ hn hp _
    have ha : a = K.zero ∧ b = K.zero := (plane K _ _ hn).mp hp
    have ne := K.one_ne_zero
    have hc : c = K.one := by grind [IsNormVec3]
    exact ⟨(),by simp [Vec3,ha,hc]⟩

theorem finiteL (m : Partition3) : Finite (L K m) := by
  let : Finite (Vec3 K) := by unfold Vec3; infer_instance
  let : Finite (Line3 K) := by unfold Line3; infer_instance
  infer_instance

theorem flags (m : Partition3) :
    EquivFin (SpringerFiber3 K m) (springerCount m K.q) := by
  classical
  let := finiteL K m
  let := Fintype.ofFinite (L K m)
  let : ∀ l : L K m, Finite (W K m l.val.val) := by
    intro l
    let : Finite (Vec3 K) := by unfold Vec3; infer_instance
    let : Finite (Plane3 K) := by unfold Plane3; infer_instance
    infer_instance
  let E : SpringerFiber3 K m ≃ Σ l : L K m, W K m l.val.val :=
    { toFun := fun a => ⟨⟨a.val.val.1,a.property.1⟩,
        ⟨a.val.val.2,a.property.2,a.val.property⟩⟩
      invFun := fun a => ⟨⟨(a.1.val,a.2.val),a.2.property.2⟩,a.1.property,a.2.property.1⟩
      left_inv := by rintro ⟨⟨⟨_,_⟩,_⟩,_⟩; rfl
      right_inv := by rintro ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl }
  let := Finite.of_equiv _ E.symm
  apply finish
  rw [Nat.card_congr E,Nat.card_sigma]
  have hc : Fintype.card (L K m) = spalt12Count m K.q := by
    rw [← Nat.card_eq_fintype_card,lines]
  cases m with
  | p3 => simp [regW,hc,spalt12Count,springerCount,fDeg3,kfTilde]
  | p111 =>
    have e (l : L K .p111) := allW K _ l.val.property
    simp [e,hc,spalt12Count,springerCount,fDeg3,kfTilde]
    ring
  | p21 =>
    have e (l : L K .p21) : Nat.card (W K .p21 l.val.val) =
        1 + if l = axis K then K.q else 0 := by
      split
      · subst l
        exact (lastZero K _ (.inl rfl)).trans (Nat.add_comm _ _)
      · simpa using midW K l (by assumption)
    simp [e,Finset.sum_add_distrib,hc,spalt12Count,springerCount,fDeg3,kfTilde]
    ring

theorem hall : EquivFin (HallSub21To11 K) 1 ∧ EquivFin (HallSub21To2 K) K.q := by
  classical
  let : Finite (InvLine3 K .p21) := finiteL K _
  let P := fun l : InvLine3 K .p21 => QuotZero K .p21 l.val.val
  change EquivFin {l // P l} 1 ∧ EquivFin {l // ¬ P l} K.q
  have ha : P (axis K) := by
    intro x
    exact ⟨x.2.1,by simp [axis,nilpOp,smul3,mo,mz,Vec3]⟩
  have he (l : InvLine3 K .p21) (h : P l) : l = axis K := by
    obtain ⟨c,hc⟩ := h (K.zero,K.one,K.zero)
    simp [nilpOp,smul3,Vec3] at hc
    have hn : c ≠ K.zero := by
      intro e
      exact K.one_ne_zero (hc.1.trans (by rw [e,zm]))
    exact (coords K l).2.mp (((mulz K _ _).mp hc.2.2.symm).resolve_left hn)
  have one : Nat.card {l // P l} = 1 := by
    rw [count (fun l : {l // P l} => l.val) Subtype.val_injective
      (fun _ : Unit => (axis K : InvLine3 K .p21)) (fun _ _ _ => Subsingleton.elim _ _)
      (fun _ => ⟨⟨_,ha⟩,rfl⟩) (fun l => ⟨(),(he _ l.property).symm⟩)]
    simp
  refine ⟨finish one,finish ?_⟩
  have hc := Nat.card_congr (Equiv.sumCompl P)
  rw [Nat.card_sum,one] at hc
  have hl : Nat.card (InvLine3 K .p21) = 1 + K.q := lines K .p21
  omega

end OMA.Aux_mo_491404

open OMA.S_mo_491404 OMA.Aux_mo_491404

theorem OMA.solution : type_of% @OMA.S_mo_491404.main := by
  refine ⟨?_,?_,?_,?_,hall,?_,rfl,rfl⟩
  · intro l t x y z
    cases l <;>
      simp only [part3Tuple,hlAlternant,hlTerm,vLam3,vdm3,hlP3,schur3,kfHomog,monSym3] <;>
      repeat' apply And.intro
    all_goals first | exact True.intro | ring
  · intro l m q
    cases l <;> cases m <;> constructor <;> intros <;>
      simp [kfHomog,kfTilde,nPart3] <;> ring
  · intro t x y z
    simp only [hlAlternant,hlTerm,vdm3,hlP2,hlP11,hlP1,hlP3,monSym3]
    repeat' apply And.intro
    all_goals ring
  · intro K m
    let : Finite (InvLine3 K m) := finiteL K m
    exact ⟨flags K m,finish (lines K m)⟩
  · intro q n k
    exact ⟨qb q n k,fun h => by simpa [glOrder,qFact] using gl q n n h le_rfl⟩
