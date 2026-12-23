import OMAStatements.S_oeis_a188789_gf
-- oeis-a188789-gf
-- 2026-12-23T04:35:50Z
-- 6b3da971f56d83d223abc7640e93a4e2397571e7
-- Model: GPT-6

open OMA.S_oeis_a188789_gf PowerSeries
namespace Walks
abbrev V := Fin 4 → ℤ
def dirs : List V := [![1,0,0,0],![-1,0,0,0],![0,1,0,0],![0,-1,0,0],![0,0,1,0],![0,0,-1,0],![0,0,0,1],![0,0,0,-1]]
def width (a b c d e : ℤ) := (max 0 (max a (max b (max c (max d e))) ) - min 0 (min a (min b (min c (min d e))))).toNat
def eqv (a b : V) : Bool := a 0 == b 0 && a 1 == b 1 && a 2 == b 2 && a 3 == b 3
def valid (a b c d e : V) : Bool :=
  !(eqv 0 a || eqv 0 b || eqv 0 c || eqv 0 d || eqv 0 e || eqv a b || eqv a c || eqv a d || eqv a e || eqv b c || eqv b d || eqv b e || eqv c d || eqv c e || eqv d e)
def count (n : ℕ) (a b c d e : V) : ℕ :=
  if valid a b c d e then
    let l := fun i => n - width (a i) (b i) (c i) (d i) (e i)
    l 0 * l 1 * l 2 * l 3
  else 0
def total (n : ℕ) : ℕ :=
  (dirs.map fun a => (dirs.map fun b => (dirs.map fun c => (dirs.map fun d => (dirs.map fun e =>
    count n a (a+b) (a+b+c) (a+b+c+d) (a+b+c+d+e)).sum).sum).sum).sum).sum
abbrev D := V × V × V × V × V
abbrev W (n : ℕ) := Fin 6 → Fin 4 → Fin n
def pt {n} (w : W n) (i : Fin 6) : V := fun j => (w i j).val
def steps {n} (w : W n) : D :=
  (pt w 1 - pt w 0, pt w 2 - pt w 1, pt w 3 - pt w 2, pt w 4 - pt w 3, pt w 5 - pt w 4)
def ds := dirs.toFinset
def allD := ds ×ˢ ds ×ˢ ds ×ˢ ds ×ˢ ds

set_option maxHeartbeats 2000000 in
lemma unit (v : V) : v ∈ ds ↔ ∑ i, (v i).natAbs = 1 := by
  simp [ds, dirs, funext_iff, Fin.forall_fin_succ, Fin.sum_univ_succ]
  omega

-- A walk is determined by its five increments and its starting cell.
lemma adj {n} (w : W n) (i j : Fin 6) :
    pt w j - pt w i ∈ ds ↔ GridAdj (w i) (w j) := by
  rw [unit]
  unfold GridAdj
  apply iff_of_eq; congr 1
  apply Finset.sum_congr rfl
  intro x _
  simp [pt]
  omega

lemma moves {n} (w : W n) :
    steps w ∈ allD ↔ ∀ i : Fin 5, GridAdj (w i.castSucc) (w i.succ) := by
  simp [allD, steps, adj, Fin.forall_fin_succ]

def pos (a b c d e : V) : Fin 6 → V := ![0,a,b,c,d,e]
lemma eqv_iff (a b : V) : eqv a b = true ↔ a = b := by
  simp [eqv, funext_iff, Fin.forall_fin_succ, and_assoc]

set_option maxHeartbeats 2000000 in
lemma ok (a b c d e : V) : valid a b c d e = true ↔ Function.Injective (pos a b c d e) := by
  have he (x y : V) : eqv x y = false ↔ x ≠ y := by
    rw [← Bool.not_eq_true, eqv_iff]
  simp [valid, he, Function.Injective, Fin.forall_fin_succ, pos, and_assoc]
  grind

noncomputable def loc (p : Fin 6 → V) (n : ℕ) (j : Fin 4) :=
  Finset.Ico (-min 0 (min (p 1 j) (min (p 2 j) (min (p 3 j) (min (p 4 j) (p 5 j))))))
    ((n : ℤ) - max 0 (max (p 1 j) (max (p 2 j) (max (p 3 j) (max (p 4 j) (p 5 j))))))
lemma bounds {p : Fin 6 → V} (hp : p 0 = 0) (n : ℕ) (j : Fin 4) (x : ℤ) :
    x ∈ loc p n j ↔ ∀ i, 0 ≤ x + p i j ∧ x + p i j < (n : ℤ) := by
  simp [loc, Fin.forall_fin_succ, hp]
  omega

lemma size (a b c d e : V) (n : ℕ) (j : Fin 4) :
    (loc (pos a b c d e) n j).card = n - width (a j) (b j) (c j) (d j) (e j) := by
  simp [loc, Int.card_Ico, pos, width]
  omega

lemma ptInj {n} (w : W n) (i k) : pt w i = pt w k ↔ w i = w k := by
  simp [funext_iff, pt, Fin.ext_iff]

def dif (p : Fin 6 → V) : D := (p 1 - p 0,p 2 - p 1,p 3 - p 2,p 4 - p 3,p 5 - p 4)

lemma translate {n} (w : W n) (p : Fin 6 → V) (hp : p 0 = 0) :
    steps w = dif p ↔ ∀ i, pt w i = pt w 0 + p i := by
  simp only [steps, dif, Prod.mk.injEq]
  constructor
  · rintro ⟨h1,h2,h3,h4,h5⟩ i
    rw [hp,sub_zero] at h1
    rw [sub_eq_iff_eq_add] at h1 h2 h3 h4 h5
    fin_cases i <;> simp [h5,h4,h3,h2,h1,hp] <;> abel
  · intro h
    simp [h 1,h 2,h 3,h 4,h 5,hp]

open scoped Classical in
noncomputable def fiber (n : ℕ) (p : Fin 6 → V) :=
  Finset.univ.filter (fun w : W n => Function.Injective w ∧ steps w = dif p)

lemma links {n} {p : Fin 6 → V} (hp : p 0 = 0) (w : W n) :
    w ∈ fiber n p ↔ Function.Injective p ∧ ∀ i, pt w i = pt w 0 + p i := by
  simp only [fiber,Finset.mem_filter,Finset.mem_univ,true_and,translate w p hp]
  apply and_congr_left
  intro h
  constructor
  · intro hin i j hij; apply hin; rw [← ptInj,h i,h j,hij]
  · intro hin i j hij; apply hin; apply add_left_cancel (a := pt w 0); rw [← h i, ← h j,ptInj]; exact hij

lemma num (n : ℕ) (a b c d e : V) :
    (fiber n (pos a b c d e)).card = count n a b c d e := by
  classical
  let p := pos a b c d e
  have hp : p 0 = 0 := rfl
  unfold count
  simp only [ok]
  split
  next hin =>
    let T := (j : Fin 4) → ↥(loc p n j)
    have hcard : Fintype.card T = _ := Fintype.card_pi
    simp only [p, size, Fintype.card_coe, Fin.prod_univ_succ, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one] at hcard
    rw [mul_assoc, mul_assoc]
    refine Eq.trans ?_ hcard
    rw [← Finset.card_univ]
    have start (w : W n) (h : w ∈ fiber n p) (j : Fin 4) : pt w 0 j ∈ loc p n j := by
      rw [bounds hp]
      intro i
      rw [← Pi.add_apply, ← (links hp w |>.mp h).2 i]
      exact ⟨by simp [pt], by simp [pt]⟩
    apply Finset.card_bij (fun w h j => (⟨pt w 0 j,start w h j⟩ : ↥(loc p n j)))
    · intros; exact Finset.mem_univ _
    · intro w hw v hv eq
      have h0 : pt w 0 = pt v 0 := funext fun j => congrArg Subtype.val (congrFun eq j)
      funext i j
      have hi := congrArg (fun x : V => x j) (((links hp w).mp hw).2 i |>.trans
        ((congrArg (· + p i) h0).trans (((links hp v).mp hv).2 i).symm))
      simpa [pt, Fin.ext_iff] using hi
    · intro x _
      have hx (i : Fin 6) (j : Fin 4) := (bounds hp n j _).mp (x j).property i
      let w : W n := fun i j => ⟨((x j).val + p i j).toNat, by have := hx i j; omega⟩
      have hw (i j) : pt w i j = (x j).val + p i j :=
        Int.toNat_of_nonneg (hx i j).1
      refine ⟨w,(links hp w).mpr ⟨hin, ?_⟩, ?_⟩
      · intro i; funext j; simp [hw,hp]
      · funext j; apply Subtype.ext; simp [hw,hp]
  next h =>
    apply Finset.card_eq_zero.mpr
    exact Finset.eq_empty_of_forall_notMem fun w hw => h ((links hp w).mp hw).1

lemma nodup : dirs.Nodup := by decide
lemma sumD (f : V → ℕ) : (dirs.map f).sum = ∑ x ∈ ds, f x := (List.sum_toFinset f nodup).symm
def weight (n : ℕ) (d : D) : ℕ :=
  let (a,b,c,d,e) := d
  count n a (a+b) (a+b+c) (a+b+c+d) (a+b+c+d+e)

lemma formula (n : ℕ) : a n = ∑ d ∈ allD, weight n d := by
  classical
  unfold a
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let s := Finset.univ.filter (fun w : W n => Function.Injective w ∧
    ∀ i : Fin 5, GridAdj (w i.castSucc) (w i.succ))
  have hm : Set.MapsTo (@steps n) ↑s ↑allD := fun w h =>
    (moves w).mpr (Finset.mem_filter.mp h).2.2
  rw [Finset.card_eq_sum_card_fiberwise hm]
  apply Finset.sum_congr rfl
  rintro ⟨a,b,c,d,e⟩ h
  let p := pos a (a+b) (a+b+c) (a+b+c+d) (a+b+c+d+e)
  have he : dif p = (a,b,c,d,e) := by simp [dif,p,pos]
  change _ = count n a (a+b) (a+b+c) (a+b+c+d) (a+b+c+d+e)
  rw [← num]
  congr 1
  ext w
  simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, fiber, ← moves]
  grind

lemma tot (n : ℕ) : a n = total n := by
  rw [formula]
  simp only [total, sumD, allD, Finset.sum_product, weight]
-- Signed coordinate permutations leave the number of placements invariant.
def pair (n : ℕ) (a b : V) :=
  (dirs.map fun c => (dirs.map fun d => (dirs.map fun e =>
    count n a (a+b) (a+b+c) (a+b+c+d) (a+b+c+d+e)).sum).sum).sum
def fast (n : ℕ) := 8 * (pair n ![1,0,0,0] ![1,0,0,0] + 6 * pair n ![1,0,0,0] ![0,1,0,0])
def tr (π : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool) : V ≃+ V where
  toFun x i := if s i then - x (π i) else x (π i)
  invFun x i := if s (π.symm i) then - x (π.symm i) else x (π.symm i)
  left_inv x := by ext i; simp; split <;> simp
  right_inv x := by ext i; simp; split <;> simp
  map_add' x y := by ext i; simp; split <;> simp [add_comm]
variable (π : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool)
lemma trmem (x : V) : x ∈ ds ↔ tr π s x ∈ ds := by
  rw [unit,unit, ← Equiv.sum_comp π (fun i => (x i).natAbs)]
  simp [tr, apply_ite Int.natAbs]

lemma trvalid (a b c d e : V) :
    valid (tr π s a) (tr π s b) (tr π s c) (tr π s d) (tr π s e) = valid a b c d e := by
  have hh (x y : V) : eqv (tr π s x) (tr π s y) = eqv x y := by
    apply Bool.eq_iff_iff.mpr
    simp [eqv_iff]
  have hz (x : V) : eqv 0 (tr π s x) = eqv 0 x := by simpa using hh 0 x
  simp only [valid,hz,hh]

lemma wn (a b c d e : ℤ) : width (-a) (-b) (-c) (-d) (-e) = width a b c d e := by
  have mn (x y : ℤ) : min (-x) (-y) = -max x y := by omega
  have mx (x y : ℤ) : max (-x) (-y) = -min x y := by omega
  simp only [width, mn, mx]
  omega

lemma tc (n : ℕ) (a b c d e : V) :
    count n (tr π s a) (tr π s b) (tr π s c) (tr π s d) (tr π s e) = count n a b c d e := by
  let l := fun i => n - width (a i) (b i) (c i) (d i) (e i)
  have he (i : Fin 4) : width (tr π s a i) (tr π s b i) (tr π s c i) (tr π s d i) (tr π s e i) =
      width (a (π i)) (b (π i)) (c (π i)) (d (π i)) (e (π i)) := by
    simp [tr]; split; exact wn _ _ _ _ _; rfl
  simp only [count, trvalid, he]
  split
  · simpa [Fin.prod_univ_succ,l,mul_assoc] using Equiv.prod_comp π l
  · rfl

lemma tp (n : ℕ) (a b : V) : pair n a b = pair n (tr π s a) (tr π s b) := by
  simp only [pair,sumD]
  apply Finset.sum_bijective _ (tr π s).bijective (trmem π s)
  intro c _
  apply Finset.sum_bijective _ (tr π s).bijective (trmem π s)
  intro d _
  apply Finset.sum_bijective _ (tr π s).bijective (trmem π s)
  intro e _
  simp only [← map_add, tc]

def first (n : ℕ) (a : V) := (dirs.map (pair n a)).sum
lemma tf (n : ℕ) (a : V) : first n a = first n (tr π s a) := by
  simp only [first,sumD]
  exact Finset.sum_bijective _ (tr π s).bijective (trmem π s) (fun b _ => tp π s n a b)
set_option maxHeartbeats 3000000 in
lemma reduce (n : ℕ) : total n = fast n := by
  have t01 := tf (Equiv.swap 0 0) (fun j => decide (j = 0)) n ![1,0,0,0]
  rw [show tr (Equiv.swap 0 0) (fun j => decide (j = 0)) ![1,0,0,0] = ![-1,0,0,0] by decide +kernel] at t01
  have t02 := tf (Equiv.swap 0 1) (fun j => false) n ![1,0,0,0]
  rw [show tr (Equiv.swap 0 1) (fun j => false) ![1,0,0,0] = ![0,1,0,0] by decide +kernel] at t02
  have t03 := tf (Equiv.swap 0 1) (fun j => decide (j = 1)) n ![1,0,0,0]
  rw [show tr (Equiv.swap 0 1) (fun j => decide (j = 1)) ![1,0,0,0] = ![0,-1,0,0] by decide +kernel] at t03
  have t04 := tf (Equiv.swap 0 2) (fun j => false) n ![1,0,0,0]
  rw [show tr (Equiv.swap 0 2) (fun j => false) ![1,0,0,0] = ![0,0,1,0] by decide +kernel] at t04
  have t05 := tf (Equiv.swap 0 2) (fun j => decide (j = 2)) n ![1,0,0,0]
  rw [show tr (Equiv.swap 0 2) (fun j => decide (j = 2)) ![1,0,0,0] = ![0,0,-1,0] by decide +kernel] at t05
  have t06 := tf (Equiv.swap 0 3) (fun j => false) n ![1,0,0,0]
  rw [show tr (Equiv.swap 0 3) (fun j => false) ![1,0,0,0] = ![0,0,0,1] by decide +kernel] at t06
  have t07 := tf (Equiv.swap 0 3) (fun j => decide (j = 3)) n ![1,0,0,0]
  rw [show tr (Equiv.swap 0 3) (fun j => decide (j = 3)) ![1,0,0,0] = ![0,0,0,-1] by decide +kernel] at t07
  have t13 := tp (Equiv.swap 1 1) (fun j => decide (j = 1)) n ![1,0,0,0] ![0,1,0,0]
  rw [show tr (Equiv.swap 1 1) (fun j => decide (j = 1)) ![1,0,0,0] = ![1,0,0,0] by decide +kernel] at t13
  rw [show tr (Equiv.swap 1 1) (fun j => decide (j = 1)) ![0,1,0,0] = ![0,-1,0,0] by decide +kernel] at t13
  have t14 := tp (Equiv.swap 1 2) (fun j => false) n ![1,0,0,0] ![0,1,0,0]
  rw [show tr (Equiv.swap 1 2) (fun j => false) ![1,0,0,0] = ![1,0,0,0] by decide +kernel] at t14
  rw [show tr (Equiv.swap 1 2) (fun j => false) ![0,1,0,0] = ![0,0,1,0] by decide +kernel] at t14
  have t15 := tp (Equiv.swap 1 2) (fun j => decide (j = 2)) n ![1,0,0,0] ![0,1,0,0]
  rw [show tr (Equiv.swap 1 2) (fun j => decide (j = 2)) ![1,0,0,0] = ![1,0,0,0] by decide +kernel] at t15
  rw [show tr (Equiv.swap 1 2) (fun j => decide (j = 2)) ![0,1,0,0] = ![0,0,-1,0] by decide +kernel] at t15
  have t16 := tp (Equiv.swap 1 3) (fun j => false) n ![1,0,0,0] ![0,1,0,0]
  rw [show tr (Equiv.swap 1 3) (fun j => false) ![1,0,0,0] = ![1,0,0,0] by decide +kernel] at t16
  rw [show tr (Equiv.swap 1 3) (fun j => false) ![0,1,0,0] = ![0,0,0,1] by decide +kernel] at t16
  have t17 := tp (Equiv.swap 1 3) (fun j => decide (j = 3)) n ![1,0,0,0] ![0,1,0,0]
  rw [show tr (Equiv.swap 1 3) (fun j => decide (j = 3)) ![1,0,0,0] = ![1,0,0,0] by decide +kernel] at t17
  rw [show tr (Equiv.swap 1 3) (fun j => decide (j = 3)) ![0,1,0,0] = ![0,0,0,-1] by decide +kernel] at t17
  have back : pair n ![1,0,0,0] ![-1,0,0,0] = 0 := by
    have hh (c d e : V) : count n ![1,0,0,0] (![1,0,0,0] + ![-1,0,0,0]) c d e = 0 := by
      have h : eqv 0 (![1,0,0,0] + ![-1,0,0,0]) = true := by decide
      simp only [count,valid,h]; simp
    simp only [pair,hh]; simp [dirs]
  change (dirs.map (first n)).sum = _
  have aux : first n ![1,0,0,0] = pair n ![1,0,0,0] ![1,0,0,0] + 6 * pair n ![1,0,0,0] ![0,1,0,0] := by
    simp only [first, dirs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,back,← t13,← t14,← t15,← t16,← t17]
    ring
  simp only [dirs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,fast,← t01,← t02,← t03,← t04,← t05,← t06,← t07,aux]
  ring
-- All five increments are unit vectors, so from side length five each term is quartic.
lemma small {a : V} (ha : a ∈ ds) (i : Fin 4) : (a i).natAbs ≤ 1 := by
  rw [← (unit a).mp ha]
  exact Finset.single_le_sum (f := fun j => (a j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

set_option maxHeartbeats 1500000 in
lemma span (a b c d e : ℤ) (ha : a.natAbs ≤ 1) (hb : b.natAbs ≤ 1)
    (hc : c.natAbs ≤ 1) (hd : d.natAbs ≤ 1) (he : e.natAbs ≤ 1) :
    width a (a+b) (a+b+c) (a+b+c+d) (a+b+c+d+e) ≤ 5 := by
  unfold width
  rw [Int.toNat_le, sub_le_iff_le_add]
  simp only [max_le_iff]
  omega

set_option maxHeartbeats 2000000 in
lemma diff (n a b c d : ℕ) (hn : 10 ≤ n) (ha : a ≤ 5) (hb : b ≤ 5)
    (hc : c ≤ 5) (hd : d ≤ 5) :
    let f := fun k : ℕ => ((k-a)*(k-b)*(k-c)*(k-d) : ℕ)
    (f n : ℤ) = 5 * f (n-1) - 10 * f (n-2) + 10 * f (n-3) - 5 * f (n-4) + f (n-5) := by
  dsimp only
  simp (disch := omega) only [Nat.cast_mul, Nat.cast_sub, Nat.cast_ofNat, Nat.cast_one]
  ring

lemma recu (formula : ∀ n, a n = ∑ d ∈ allD, weight n d)
    (n : ℕ) (hn : 10 ≤ n) :
    (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5) := by
  simp only [formula, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨a,b,c,d,e⟩ h
  simp only [allD,Finset.mem_product] at h
  obtain ⟨ha,hb,hc,hd,he⟩ := h
  have hw (i : Fin 4) := span _ _ _ _ _ (small ha i) (small hb i) (small hc i) (small hd i) (small he i)
  simp only [weight,count,Pi.add_apply]
  split
  · exact diff n _ _ _ _ hn (hw 0) (hw 1) (hw 2) (hw 3)
  · norm_num
set_option maxHeartbeats 3000000 in
lemma gf (low : (List.range 10).map a = [0,0,4224,174720,1141248,3974784,10183872,21725776,41004288,70869216])
    (recurr : ∀ n : ℕ, 10 ≤ n →
        (a n : ℤ) = 5 * a (n - 1) - 10 * a (n - 2) + 10 * a (n - 3) - 5 * a (n - 4) + a (n - 5)) :
    PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℚ)) * (1 - X) ^ 5 =
        16 * X ^ 2 * (264 + 9600 * X + 19368 * X ^ 2 - 1656 * X ^ 3 - 228 * X ^ 4 + 697 * X ^ 5 -
          137 * X ^ 6 - 32 * X ^ 7) := by
  let p := PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℚ))
  have lhs : p * (1-X)^5 = p - (5:ℕ) • (p * X^1) + (10:ℕ) • (p * X^2) -
      (10:ℕ) • (p * X^3) + (5:ℕ) • (p * X^4) - p * X^5 := by
    simp only [nsmul_eq_mul,Nat.cast_ofNat]; ring
  have rhs : (16 * X ^ 2 * (264 + 9600 * X + 19368 * X ^ 2 - 1656 * X ^ 3 - 228 * X ^ 4 + 697 * X ^ 5 -
          137 * X ^ 6 - 32 * X ^ 7) : PowerSeries ℚ) =
      (4224:ℕ) • X^2 + (153600:ℕ) • X^3 + (309888:ℕ) • X^4 - (26496:ℕ) • X^5 -
      (3648:ℕ) • X^6 + (11152:ℕ) • X^7 - (2192:ℕ) • X^8 - (512:ℕ) • X^9 := by
    simp only [nsmul_eq_mul,Nat.cast_ofNat]; ring
  rw [lhs,rhs]
  ext n
  simp only [map_sub,map_add,map_nsmul,coeff_mul_X_pow',coeff_X_pow,p,coeff_mk]
  simp only [nsmul_eq_mul]
  by_cases hn : 10 ≤ n
  · have h := congrArg (Int.cast : ℤ → ℚ) (recurr n hn)
    push_cast at h
    simp (disch := omega) [if_pos,if_neg]
    linarith
  · rw [show List.range 10 = [0,1,2,3,4,5,6,7,8,9] by decide] at low
    simp only [List.map_cons,List.map_nil,List.cons.injEq] at low
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,_⟩ := low
    interval_cases n <;> norm_num [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9]
-- The first step has eight choices. There are one straight and six turning continuations.
set_option maxHeartbeats 0 in
lemma initial : (List.range 10).map fast =
    [0,0,4224,174720,1141248,3974784,10183872,21725776,41004288,70869216] := by
  decide +kernel

end Walks

theorem OMA.solution : type_of% @OMA.S_oeis_a188789_gf.main := by
  have hr := Walks.recu Walks.formula
  refine ⟨Walks.gf ?_ hr, hr⟩
  have h : a = Walks.fast := funext fun n => (Walks.tot n).trans (Walks.reduce n)
  rw [h]
  exact Walks.initial
