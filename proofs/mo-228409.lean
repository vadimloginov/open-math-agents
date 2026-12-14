import OMAStatements.S_mo_228409
import Mathlib

-- Problem: mo-228409
-- Upstream: https://mathoverflow.net/questions/228409
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_228409
open OMA.S_mo_228409 PowerSeries
noncomputable section

local instance : AddCommGroup Poly3 := inferInstanceAs (AddCommGroup (ℕ → ℕ → ℕ → ℤ))
lemma plus (f g : Poly3) (i j k : ℕ) : (f+g) i j k = f i j k + g i j k := rfl
abbrev T := PowerSeries (PowerSeries (PowerSeries ℤ))
def enc (f : Poly3) : T := mk fun i => mk fun j => mk (f i j)
def dec (f : T) : Poly3 := fun i j k => coeff k (coeff j (coeff i f))

lemma back (f : Poly3) : dec (enc f) = f := by
  funext i j k
  simp only [dec, enc, coeff_mk]

lemma forth (f : T) : enc (dec f) = f := by
  apply PowerSeries.ext
  intro i
  apply PowerSeries.ext
  intro j
  apply PowerSeries.ext
  intro k
  simp only [enc, dec, coeff_mk]

lemma folds (n : ℕ) (f : ℕ → ℤ) :
    (List.range n).foldl (fun s i => s + f i) 0 = ∑ i ∈ Finset.range n, f i := by
  simpa only [List.toFinset_range, List.sum_eq_foldl, List.foldl_map] using
    (List.sum_toFinset f (List.nodup_range (n := n))).symm

lemma conv (f g : Poly3) (a b c : ℕ) :
    poly3Mul f g a b c = ∑ i ∈ Finset.range (a+1), ∑ j ∈ Finset.range (b+1),
      ∑ k ∈ Finset.range (c+1), f i j k * g (a-i) (b-j) (c-k) := by
  simp only [poly3Mul, folds]

lemma cmul {A : Type} [Semiring A] (n : ℕ) (f g : PowerSeries A) :
    coeff n (f*g) = ∑ i ∈ Finset.range (n+1), coeff i f * coeff (n-i) g := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g) n

lemma em (f g : Poly3) : enc (poly3Mul f g) = enc f * enc g := by
  rw [← forth (enc f * enc g)]
  apply congrArg enc
  funext a b c
  simp only [dec, cmul, map_sum, enc, coeff_mk, conv]

lemma ei : Function.Injective enc := Function.LeftInverse.injective back

lemma ea (f g : Poly3) : enc (f+g) = enc f + enc g := by
  rw [← forth (enc f + enc g)]
  apply congrArg enc
  funext i j k
  simp only [dec, map_add, enc, coeff_mk, plus]

lemma eo : enc (mon3 0 0 0) = 1 := by
  rw [← forth 1]
  apply congrArg enc
  funext i j k
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> simp [mon3, dec, coeff_one, hi, hj, hk]

def ring3 : CRing Poly3 where
  zero := 0
  one := mon3 0 0 0
  add := (· + ·)
  neg := (- ·)
  mul := poly3Mul
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  mul_assoc := by intros; apply ei; simp only [em, mul_assoc]
  mul_comm := by intros; apply ei; simp only [em, mul_comm]
  one_mul := by intros; apply ei; rw [em, eo, one_mul]
  left_distrib := by intros; apply ei; simp only [em, ea, mul_add]

lemma fs {n : ℕ} (f : Fin n → Poly3) : finSum ring3 f = ∑ i, f i := by
  simpa only [List.toFinset_finRange, List.sum_eq_foldl, List.foldl_map, finSum, ring3] using
    (List.sum_toFinset f (List.nodup_finRange n)).symm

abbrev Pred3 := ℕ → ℕ → ℕ → Prop
def D (a b c : ℕ) : Pred3 := fun i j k => a ≤ i ∧ b ≤ j ∧ c ≤ k
def S (P : Pred3) (f : Poly3) := ∀ i j k, f i j k ≠ 0 → P i j k
def Up (P : Pred3) := ∀ i j k a b c, P i j k → P (i+a) (j+b) (k+c)

lemma shift (f : Poly3) (a b c i j k : ℕ) :
    poly3Mul f (mon3 a b c) i j k =
    if a ≤ i ∧ b ≤ j ∧ c ≤ k then f (i-a) (j-b) (k-c) else 0 := by
  change ring3.mul f _ _ _ _ = _
  rw [ring3.mul_comm]
  change poly3Mul _ _ _ _ _ = _
  rw [conv]
  simp [mon3, ite_and, Finset.sum_ite_irrel]

lemma moved (f : Poly3) (a b c i j k : ℕ) :
    poly3Mul f (mon3 a b c) (i+a) (j+b) (k+c) = f i j k := by
  simp [shift]

lemma single (a b c : ℕ) (f : Poly3) :
    S (D a b c) f ↔ ∃ r, f = poly3Mul r (mon3 a b c) := by
  constructor
  · intro h
    let r : Poly3 := fun i j k => f (i+a) (j+b) (k+c)
    refine ⟨r, ?_⟩
    funext i j k
    rw [shift]
    split
    · next e => unfold r; rw [Nat.sub_add_cancel e.1, Nat.sub_add_cancel e.2.1, Nat.sub_add_cancel e.2.2]
    · next e => exact Classical.byContradiction fun hn => e (h i j k hn)
  · rintro ⟨r,rfl⟩ i j k
    rw [shift]
    split
    · exact fun _ => by assumption
    · simp

lemma unionS (P Q : Pred3) (f : Poly3) :
    S (fun i j k => P i j k ∨ Q i j k) f ↔
      ∃ g h : Poly3, f = g + h ∧ S P g ∧ S Q h := by
  classical
  constructor
  · intro hf
    let u : Poly3 := fun i j k => if P i j k then f i j k else 0
    let v : Poly3 := fun i j k => if P i j k then 0 else f i j k
    refine ⟨u,v,?_,?_,?_⟩
    · funext i j k
      rw [plus]
      unfold u v
      split <;> simp
    · intro i j k
      unfold u
      split <;> simp_all
    · intro i j k
      unfold v
      split
      · simp
      · next hp => exact fun hn => (hf i j k hn).resolve_left hp
  · rintro ⟨g,h,rfl,hg,hh⟩ i j k hn
    by_cases e : g i j k = 0
    · exact Or.inr (hh i j k (by simpa [plus,e] using hn))
    · exact Or.inl (hg i j k e)

lemma headS (a b c : ℕ) (Q : Pred3) (f : Poly3) :
    S (fun i j k => D a b c i j k ∨ Q i j k) f ↔
      ∃ r h, f = poly3Mul r (mon3 a b c) + h ∧ S Q h := by
  rw [unionS]
  constructor
  · rintro ⟨g,h,e,hg,hh⟩
    obtain ⟨r,rfl⟩ := (single _ _ _ _).mp hg
    exact ⟨r,h,e,hh⟩
  · rintro ⟨r,h,e,hh⟩
    exact ⟨_,h,e,(single _ _ _ _).mpr ⟨r,rfl⟩,hh⟩

lemma gen {n : ℕ} (a b c : Fin n → ℕ) (f : Poly3) :
    S (fun i j k => ∃ s, D (a s) (b s) (c s) i j k) f ↔
    finGenMem ring3 (fun s => mon3 (a s) (b s) (c s)) f := by
  induction n generalizing f with
  | zero =>
    simp only [finGenMem, fs, Finset.univ_eq_empty, Finset.sum_empty, exists_const_iff]
    constructor
    · intro h
      refine ⟨⟨Fin.elim0⟩, ?_⟩
      funext i j k
      exact Classical.byContradiction fun hn => by obtain ⟨s,_⟩ := h i j k hn; exact Fin.elim0 s
    · rintro ⟨_,rfl⟩ i j k hn
      exact (hn rfl).elim
  | succ n ih =>
    simp only [Fin.exists_fin_succ, headS, ih, finGenMem, fs, Fin.sum_univ_succ]
    constructor
    · rintro ⟨r,h,e,t,rfl⟩
      exact ⟨Fin.cons r t, by simp only [Fin.cons_zero, Fin.cons_succ]; exact e⟩
    · rintro ⟨t,rfl⟩
      exact ⟨t 0,_,rfl,fun i => t i.succ,rfl⟩

def K (a b c : ℕ) : Pred3 := fun i j k =>
  D a 0 0 i j k ∨ D 0 b 0 i j k ∨ D 0 0 c i j k

lemma three (a b c : ℕ) (f : Poly3) :
    S (K a b c) f ↔ ideal3Mem ring3 (mon3 a 0 0) (mon3 0 b 0) (mon3 0 0 c) f := by
  unfold K
  rw [headS]
  simp only [headS, single]
  constructor
  · rintro ⟨r,h,e,s,l,d,t,rfl⟩
    subst h
    exact ⟨r,s,t,e⟩
  · rintro ⟨r,s,t,rfl⟩
    exact ⟨r,_,rfl,s,_,rfl,t,rfl⟩

lemma prodS {P Q W : Pred3} {f g : Poly3} (hf : S P f) (hg : S Q g)
    (h : ∀ i j k l m n, P i j k → Q l m n → W (i+l) (j+m) (k+n)) :
    S W (poly3Mul f g) := by
  intro a b c hn
  rw [conv] at hn
  obtain ⟨i,hi,hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨j,hj,hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi'
  obtain ⟨k,hk,hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj'
  simp only [Finset.mem_range, Nat.lt_succ_iff] at hi hj hk
  obtain ⟨u,v⟩ := mul_ne_zero_iff.mp hk'
  simpa only [Nat.add_sub_of_le hi, Nat.add_sub_of_le hj, Nat.add_sub_of_le hk] using
    h _ _ _ _ _ _ (hf _ _ _ u) (hg _ _ _ v)

def idealS (P : Pred3) (hp : Up P) : OMA.S_mo_228409.Ideal ring3 where
  mem := S P
  zero_mem := fun _ _ _ hn => (hn rfl).elim
  add_mem := by
    intro f g hf hg i j k hn
    by_cases e : f i j k = 0
    · exact hg i j k (by change f i j k + g i j k ≠ 0 at hn; simpa [e] using hn)
    · exact hf i j k e
  mul_mem_left := by
    intro r f hf
    rw [ring3.mul_comm]
    exact prodS hf (P := P) (Q := fun _ _ _ => True) (fun _ _ _ _ => trivial)
      (fun i j k l m n h _ => hp i j k l m n h)

lemma monoS {P : Pred3} {a b c : ℕ} (h : P a b c) : S P (mon3 a b c) := by
  intro i j k hn
  simp [mon3] at hn
  obtain ⟨rfl,rfl,rfl⟩ := hn
  exact h

lemma two (a b : ℕ) (f : Poly3) :
    S (fun i j k => D a 0 0 i j k ∨ D 0 b 0 i j k) f ↔
      ∃ r s, f = poly3Mul r (mon3 a 0 0) + poly3Mul s (mon3 0 b 0) := by
  rw [headS]
  simp only [single]
  constructor
  · rintro ⟨r,h,e,s,rfl⟩
    exact ⟨r,s,e⟩
  · rintro ⟨r,s,rfl⟩
    exact ⟨r,_,rfl,s,rfl⟩

lemma regular (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IsRegularSeq3 ring3 (mon3 a 0 0) (mon3 0 b 0) (mon3 0 0 c) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro r h
    funext i j k
    exact (moved r a 0 0 i j k).symm.trans (congrFun (congrFun (congrFun h (i+a)) j) k)
  · intro r h
    apply (single a 0 0 r).mp
    have H := (single a 0 0 (poly3Mul r (mon3 0 b 0))).mpr h
    intro i j k hn
    have e := H (i+0) (j+b) (k+0) (by rw [moved]; exact hn)
    exact ⟨e.1,Nat.zero_le _,Nat.zero_le _⟩
  · intro r h
    apply (two a b r).mp
    have H := (two a b (poly3Mul r (mon3 0 0 c))).mpr h
    intro i j k hn
    have e := H (i+0) (j+0) (k+c) (by rw [moved]; exact hn)
    unfold D at *
    omega
  · intro h
    have e := (three a b c (mon3 0 0 0)).mpr h 0 0 0 (by simp [mon3])
    unfold K D at e
    omega

lemma link {a b c : ℕ} {P Q : Pred3} (hp : Up P) (hq : Up Q)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (sub : ∀ i j k, K a b c i j k → P i j k ∧ Q i j k)
    (mul : ∀ i j k l m n, P i j k → Q l m n → K a b c (i+l) (j+m) (k+n))
    (left : ∀ i j k, (∀ l m n, Q l m n → K a b c (i+l) (j+m) (k+n)) → P i j k)
    (right : ∀ i j k, (∀ l m n, P l m n → K a b c (i+l) (j+m) (k+n)) → Q i j k) :
    DirectlyLinked ring3 (mon3 a 0 0) (mon3 0 b 0) (mon3 0 0 c)
      (idealS P hp) (idealS Q hq) := by
  refine ⟨regular a b c ha hb hc, ?_, ?_, ?_, ?_⟩
  · exact fun f h i j k hn => (sub i j k ((three a b c f).mpr h i j k hn)).1
  · exact fun f h i j k hn => (sub i j k ((three a b c f).mpr h i j k hn)).2
  · intro f
    constructor
    · intro hf g hg
      rw [ring3.mul_comm]
      exact (three a b c _).mp (prodS hg hf mul)
    · intro h i j k hn
      apply right i j k
      intro l m n e
      exact (three a b c (poly3Mul f (mon3 l m n))).mpr (h _ (monoS e))
        (i+l) (j+m) (k+n) (by rw [moved]; exact hn)
  · intro f
    constructor
    · exact fun hf g hg => (three a b c _).mp (prodS hf hg mul)
    · intro h i j k hn
      apply left i j k
      intro l m n e
      exact (three a b c (poly3Mul f (mon3 l m n))).mpr (h _ (monoS e))
        (i+l) (j+m) (k+n) (by rw [moved]; exact hn)

def J : Pred3 := fun i j k => 1 ≤ i ∨ 2 ≤ j+k
def A : Pred3 := fun i j k => 2 ≤ i ∨ 2 ≤ j ∨ 2 ≤ k ∨ (1 ≤ i ∧ 1 ≤ j+k)
def B : Pred3 := fun i j k => 1 ≤ i ∨ 3 ≤ j+k

lemma uj : Up J := by unfold Up J; intros; omega
lemma ua : Up A := by unfold Up A; intros; omega
lemma ub : Up B := by unfold Up B; intros; omega

lemma linkA : DirectlyLinked ring3 (mon3 2 0 0) (mon3 0 2 0) (mon3 0 0 2)
    (idealS A ua) (idealS J uj) := by
  apply link ua uj (by decide) (by decide) (by decide)
  · unfold K D A J; intros; omega
  · unfold K D A J; intros; omega
  · intro i j k h
    have e := h 1 0 0 (by unfold J; omega)
    have d := h 0 1 1 (by unfold J; omega)
    unfold K D at e d
    unfold A
    omega
  · intro i j k h
    have e := h 1 1 0 (by unfold A; omega)
    have d := h 1 0 1 (by unfold A; omega)
    unfold K D at e d
    unfold J
    omega

lemma linkB : DirectlyLinked ring3 (mon3 1 0 0) (mon3 0 3 0) (mon3 0 0 3)
    (idealS B ub) (idealS J uj) := by
  apply link ub uj (by decide) (by decide) (by decide)
  · unfold K D B J; intros; omega
  · unfold K D B J; intros; omega
  · intro i j k h
    have e := h 0 2 0 (by unfold J; omega)
    have d := h 0 1 1 (by unfold J; omega)
    have u := h 0 0 2 (by unfold J; omega)
    unfold K D at e d u
    unfold B
    omega
  · intro i j k h
    have e := h 0 2 1 (by unfold B; omega)
    have d := h 0 1 2 (by unfold B; omega)
    unfold K D at e d
    unfold J
    omega

lemma atMin (f g : Poly3) (hg : S J g) (a b c : ℕ)
    (small : (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b+c = 2)) :
    poly3Mul f g a b c = f 0 0 0 * g a b c := by
  change ring3.mul f g a b c = _
  rw [ring3.mul_comm]
  change poly3Mul g f a b c = _
  rw [conv, Finset.sum_eq_single_of_mem a (by simp),
    Finset.sum_eq_single_of_mem b (by simp), Finset.sum_eq_single_of_mem c (by simp)]
  · simp [mul_comm]
  · intro k hk ne
    rw [show g a b k = 0 from by
      by_contra hn
      have e := hg a b k hn
      unfold J at e
      simp at hk
      omega, zero_mul]
  · intro j hj ne
    apply Finset.sum_eq_zero
    intro k hk
    rw [show g a j k = 0 from by
      by_contra hn
      have e := hg a j k hn
      unfold J at e
      simp at hj hk
      omega, zero_mul]
  · intro i hi ne
    apply Finset.sum_eq_zero
    intro j hj
    apply Finset.sum_eq_zero
    intro k hk
    rw [show g i j k = 0 from by
      by_contra hn
      have e := hg i j k hn
      unfold J at e
      simp at hi hj hk
      omega, zero_mul]

def X : Fin 4 → ℕ := ![1,0,0,0]
def Y : Fin 4 → ℕ := ![0,2,1,0]
def Z : Fin 4 → ℕ := ![0,0,1,2]

lemma entries (f : Fin 3 → Poly3) (a b c : ℕ) :
    (∑ i, f i) a b c = ∑ i, f i a b c := by
  simp only [Fin.sum_univ_three, plus]

lemma impossible : ¬ ∃ g : Fin 3 → Poly3, ∀ x, (idealS J uj).mem x ↔ finGenMem ring3 g x := by
  rintro ⟨g,h⟩
  have hg (i : Fin 3) : S J (g i) := by
    apply (h _).mpr
    refine ⟨fun j => if j = i then ring3.one else ring3.zero, ?_⟩
    rw [fs, Finset.sum_eq_single i]
    · simp only [if_true, ring3.one_mul]
    · intro j _ ne
      simp only [if_neg ne]
      change poly3Mul 0 _ = 0
      funext a b c
      rw [conv]
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => zero_mul _
    · simp
  have hm (i : Fin 4) := (h (mon3 (X i) (Y i) (Z i))).mp
    (monoS (P := J) (by fin_cases i <;> simp [X,Y,Z,J]))
  unfold finGenMem at hm
  choose t ht using hm
  let L : Matrix (Fin 4) (Fin 3) ℤ := fun i j => t i j 0 0 0
  let R : Matrix (Fin 3) (Fin 4) ℤ := fun i j => g i (X j) (Y j) (Z j)
  have he : L * R = 1 := by
    ext i j
    have e := ht i
    rw [fs] at e
    have d := congrArg (fun f : Poly3 => f (X j) (Y j) (Z j)) e
    change mon3 _ _ _ _ _ _ = (∑ k, poly3Mul (t i k) (g k)) (X j) (Y j) (Z j) at d
    rw [entries] at d
    have sm : (X j = 1 ∧ Y j = 0 ∧ Z j = 0) ∨ (X j = 0 ∧ Y j + Z j = 2) := by
      fin_cases j <;> simp [X,Y,Z]
    simp only [fun k => atMin (t i k) (g k) (hg k) _ _ _ sm] at d
    rw [Matrix.mul_apply]
    apply d.symm.trans
    fin_cases i <;> fin_cases j <;> simp [mon3,X,Y,Z]
  have e := (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width
  rw [he, Matrix.rank_one] at e
  simp at e

lemma gens {n : ℕ} (P : Pred3) (a b c : Fin n → ℕ) (g : Fin n → Poly3)
    (e : ∀ i, g i = mon3 (a i) (b i) (c i))
    (d : ∀ i j k, P i j k ↔ ∃ s, D (a s) (b s) (c s) i j k) :
    ∀ f, S P f ↔ finGenMem ring3 g f := by
  intro f
  rw [funext e, ← gen]
  simp only [S, d]

def jg : Fin 4 → Poly3 := fun i => match i.1 with
  | 0 => mon3 1 0 0 | 1 => mon3 0 2 0 | 2 => mon3 0 1 1 | _ => mon3 0 0 2

lemma gj : ∀ f, S J f ↔ finGenMem ring3 jg f := by
  apply gens J X Y Z
  · intro i; fin_cases i <;> rfl
  · intro i j k
    simp [J, X, Y, Z, D, Fin.exists_fin_succ]
    omega

def ag : Fin 5 → Poly3 := fun i => match i.1 with
  | 0 => mon3 2 0 0 | 1 => mon3 0 2 0 | 2 => mon3 0 0 2
  | 3 => mon3 1 1 0 | _ => mon3 1 0 1

lemma ga : ∀ f, S A f ↔ finGenMem ring3 ag f := by
  apply gens A ![2,0,0,1,1] ![0,2,0,1,0] ![0,0,2,0,1]
  · intro i; fin_cases i <;> rfl
  · intro i j k
    simp [A, D, Fin.exists_fin_succ]
    omega

def bg : Fin 5 → Poly3 := ![mon3 1 0 0, mon3 0 3 0, mon3 0 2 1, mon3 0 1 2, mon3 0 0 3]

lemma gb : ∀ f, S B f ↔ finGenMem ring3 bg f := by
  apply gens B ![1,0,0,0,0] ![0,3,2,1,0] ![0,0,1,2,3]
  · intro i; fin_cases i <;> rfl
  · intro i j k
    simp [B, D, Fin.exists_fin_succ]
    omega

lemma mz {R : Type} (cr : CRing R) (y : R) : cr.mul y cr.zero = cr.zero := by
  have h : cr.add (cr.mul y cr.zero) (cr.mul y cr.zero) = cr.mul y cr.zero := by
    rw [← cr.left_distrib, cr.zero_add]
  have e := congrArg (fun z => cr.add z (cr.neg (cr.mul y cr.zero))) h
  rw [cr.add_assoc, cr.add_neg, cr.add_comm _ cr.zero, cr.zero_add] at e
  exact e

lemma fz {R : Type} (cr : CRing R) {n : ℕ} (f : Fin n → R) :
    finSum cr (fun i => cr.mul (f i) cr.zero) = cr.zero := by
  simp only [finSum, mz]
  induction List.finRange n with
  | nil => rfl
  | cons i l ih => simp only [List.foldl_cons, cr.zero_add, ih]

def complex {R : Type} (cr : CRing R) {n : ℕ} (f : Fin n → R) (m t : ℕ) :
    FreeComplex3 cr n m t where
  d1 := f
  d2 := fun _ _ => cr.zero
  d3 := fun _ _ => cr.zero
  d1_d2 := fun _ => fz cr f
  d2_d3 := fun _ _ => fz cr (fun _ : Fin m => cr.zero)

end
end OMA.Aux_mo_228409

open OMA.Aux_mo_228409

theorem OMA.solution : type_of% @OMA.S_mo_228409.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R cr b1 b2 t x1 x2 x3 F M
    let f : Fin (t+3) → R := fun i =>
      if h : i.val < t then M.a3 ⟨i.val,h⟩ 0
      else if i.val = t then x3 else if i.val = t+1 then cr.neg x2 else x1
    refine ⟨complex cr f (b2+3) b1, ?_, ?_, ?_, ?_⟩
    · intro k
      simp [complex, f, k.isLt]
    · simp [complex, f]
    · simp [complex, f]
    · simp [complex, f]
  · rintro R cr x y z I J ⟨a,b,c,d,e⟩
    exact ⟨a,c,b,e,d⟩
  · exact fun _ _ _ _ _ h _ e j hj => e j (h j hj)
  · exact ⟨ring3, idealS A ua, idealS J uj, rfl, rfl, linkA, ga, gj, impossible⟩
  · exact ⟨ring3, idealS B ub, idealS J uj, complex ring3 bg 7 3, rfl, rfl, gb,
      linkB, gj, impossible⟩
