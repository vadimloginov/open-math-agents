import OMAStatements.S_mo_206362
import Mathlib

-- Problem: mo-206362
-- Upstream: https://mathoverflow.net/questions/206362
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_206362
open OMA.S_mo_206362 HahnSeries
variable {K : Type} [Field K]

def H (f : OMA.S_mo_206362.LaurentSeries K) : HahnSeries ℤ K :=
  ⟨f.coeff, Set.IsWF.isPWO (show BddBelow (Function.support f.coeff) from
    ⟨f.bound, fun i hi => le_of_not_gt fun h => hi (f.zero_lt i h)⟩).wellFoundedOn_lt⟩

lemma eqH {f g : OMA.S_mo_206362.LaurentSeries K} : laurentEq f g ↔ H f = H g :=
  ⟨fun h => HahnSeries.ext (funext h), fun h i => congrArg (fun x => x.coeff i) h⟩

lemma fs (n : ℕ) (f : ℕ → K) : finSum n f = ∑ i ∈ Finset.range n, f i := by
  induction n <;> simp_all [finSum, Finset.sum_range_succ]

lemma hm (f g : OMA.S_mo_206362.LaurentSeries K) :
    H (laurentMul f g) = H f * H g := by
  classical
  ext k
  rw [coeff_mul]
  let e : ℕ ↪ ℤ × ℤ := ⟨fun j => (f.bound + j, k - (f.bound + j)), by
    intro i j h
    have := congrArg Prod.fst h
    simpa using this⟩
  let s := (Finset.range (k + 1 - (f.bound + g.bound)).toNat).map e
  trans ∑ p ∈ s, (H f).coeff p.1 * (H g).coeff p.2
  · rw [Finset.sum_map]
    change (laurentMul f g).coeff k = _
    simp only [laurentMul]
    split
    · rw [show (k + 1 - (f.bound + g.bound)).toNat = 0 by omega]
      simp
    · rw [fs, show (k + 1 - (f.bound + g.bound)).toNat =
        (k - (f.bound + g.bound)).toNat + 1 by omega]
      rfl
  symm
  apply Finset.sum_subset
  · rintro ⟨i,j⟩ hij
    simp only [Finset.mem_antidiagonal, mem_support] at hij
    have a := le_of_not_gt fun h => hij.1 (f.zero_lt i h)
    have b := le_of_not_gt fun h => hij.2.1 (g.zero_lt j h)
    obtain ⟨_,_,rfl⟩ := hij
    exact Finset.mem_map.mpr ⟨(i - f.bound).toNat, Finset.mem_range.mpr (by omega),
      Prod.ext (by change f.bound + ((i - f.bound).toNat : ℤ) = i; omega) (by change i+j-(f.bound + ((i-f.bound).toNat : ℤ)) = j; omega)⟩
  · intro p hp h
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hp
    contrapose! h
    exact Finset.mem_antidiagonal.mpr ⟨(ne_zero_and_ne_zero_of_mul h).1,
      (ne_zero_and_ne_zero_of_mul h).2, by change f.bound + (j : ℤ) + (k - (f.bound + j)) = k; omega⟩

lemma ha (f g : OMA.S_mo_206362.LaurentSeries K) :
    H (laurentAdd f g) = H f + H g := rfl

noncomputable def stretch (n : ℕ) (hn : 0 < n) : ℤ ↪o ℤ :=
  OrderEmbedding.ofStrictMono (fun i : ℤ => (n : ℤ) * i)
    (fun _ _ h => mul_lt_mul_of_pos_left h (by positivity))

lemma hs (n : ℕ) (hn : 0 < n) (f : OMA.S_mo_206362.LaurentSeries K) :
    H (laurentScale n hn f) = embDomain (stretch n hn) (H f) := by
  ext i
  by_cases h : i ∈ Set.range (stretch n hn)
  · obtain ⟨j,rfl⟩ := h
    rw [embDomain_coeff]
    change (laurentScale n hn f).coeff ((n : ℤ) * j) = f.coeff j
    simp [laurentScale, Int.mul_ediv_cancel_left _ (show (n : ℤ) ≠ 0 by positivity)]
  rw [embDomain_of_notMem_range h]
  change (laurentScale n hn f).coeff i = 0
  apply if_neg
  intro he
  obtain ⟨j,hj⟩ := Int.dvd_of_emod_eq_zero he
  exact h ⟨j,hj.symm⟩

def frac (n : ℕ) (hn : 0 < n) : ℤ ↪o ℚ :=
  OrderEmbedding.ofStrictMono (fun i : ℤ => (i : ℚ) / n)
    (fun _ _ h => div_lt_div_of_pos_right (by exact_mod_cast h) (by positivity))

noncomputable def P (p : PuiseuxRep K) := embDomain (frac p.deg p.deg_pos) (H p.series)

lemma compatP (p q : PuiseuxRep K) :
    embDomain (frac (p.deg*q.deg) (Nat.mul_pos p.deg_pos q.deg_pos))
      (H (laurentScale q.deg q.deg_pos p.series)) = P p := by
  rw [hs]
  let a := frac (p.deg*q.deg) (Nat.mul_pos p.deg_pos q.deg_pos)
  let b := stretch q.deg q.deg_pos
  have he (i : ℤ) : a (b i) = frac p.deg p.deg_pos i := by
    change (((q.deg : ℤ) * i : ℤ) : ℚ) / ((p.deg*q.deg : ℕ) : ℚ) = (i : ℚ) / p.deg
    have := q.deg_pos
    push_cast
    field_simp
  ext k
  unfold P
  by_cases h : k ∈ Set.range (frac p.deg p.deg_pos)
  · obtain ⟨i,rfl⟩ := h
    rw [embDomain_coeff, ← he, embDomain_coeff, embDomain_coeff]
  rw [embDomain_of_notMem_range h, embDomain_notin_image_support]
  rintro ⟨j,hj,rfl⟩
  obtain ⟨i,_,rfl⟩ := support_embDomain_subset hj
  exact h ⟨i,(he i).symm⟩

lemma swapP (p q : PuiseuxRep K) :
    embDomain (frac (p.deg*q.deg) (Nat.mul_pos p.deg_pos q.deg_pos))
      (H (laurentScale p.deg p.deg_pos q.series)) = P q := by
  convert compatP q p using 2; simp [Nat.mul_comm]

lemma pm (p q : PuiseuxRep K) : P (puiseuxMul p q) = P p * P q := by
  conv => lhs; unfold P puiseuxMul
  dsimp only
  rw [hm, embDomain_mul _ _ , compatP, swapP]
  intro i j
  change ((i+j : ℤ) : ℚ) / _ = (i : ℚ) / _ + (j : ℚ) / _
  simp [add_div]

lemma pa (p q : PuiseuxRep K) : P (puiseuxAdd p q) = P p + P q := by
  conv => lhs; unfold P puiseuxAdd
  dsimp only
  rw [ha, embDomain_add, compatP, swapP]

lemma rel {p q : PuiseuxRep K} (h : P p = P q) : PuiseuxRel K p q := by
  apply eqH.mpr
  rw [← compatP p q, ← swapP p q] at h
  exact embDomain_injective h

lemma ht (i : ℤ) : H (laurentT (K := K) i) = single i 1 := by
  ext j
  rw [coeff_single]
  by_cases h : j = i <;> simp [H, laurentT, h]

lemma po : P (puiseuxOne K) = 1 := by
  change embDomain (frac 1 Nat.zero_lt_one) (H (laurentT 0)) = _
  rw [ht, embDomain_single]
  change single ((0 : ℤ) / (1 : ℚ)) (1 : K) = _
  simp

lemma pz : P (puiseuxZero K) = 0 := by
  change embDomain (frac 1 Nat.zero_lt_one) (0 : HahnSeries ℤ K) = _
  simp

lemma pp (p : PuiseuxRep K) (n : ℕ) : P (puiseuxPow p n) = P p ^ n := by
  induction n with
  | zero => rw [puiseuxPow, po, pow_zero]
  | succ n ih => rw [puiseuxPow, pm, ih, pow_succ]

lemma rootpow (n : ℕ) (hn : 0 < n) :
    P (puiseuxRoot K n hn) ^ n = P (puiseuxX K) := by
  unfold P puiseuxRoot puiseuxX
  dsimp only
  rw [ht, embDomain_single, embDomain_single, single_pow, one_pow]
  congr 1
  apply congrArg single
  change n • (((1 : ℤ) : ℚ) / n) = ((1 : ℤ) : ℚ) / (1 : ℕ)
  simp [nsmul_eq_mul, hn.ne']

def poly (l : List K) : PuiseuxRep K := ⟨1, Nat.zero_lt_one, polyToLaurent l⟩

lemma tailpoly (p : PuiseuxRep K) (n : ℕ) :
    P (evalPolyOverKX (List.replicate n [] ++ [[1]]) p) = P p ^ n := by
  have he : poly ([] : List K) = puiseuxZero K := by
    unfold poly puiseuxZero
    congr 1
    unfold polyToLaurent laurentZero
    congr 1
    funext k
    simp
  have hu : P (poly [(1 : K)]) = 1 := by
    rw [← po]
    apply congrArg (embDomain (frac 1 Nat.zero_lt_one))
    ext k
    change (polyToLaurent [(1 : K)]).coeff k = (laurentOne K).coeff k
    by_cases h : k < 0
    · simp [polyToLaurent, laurentOne, h, h.ne]
    obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt h)
    cases i <;> simp [polyToLaurent, laurentOne]; omega
  induction n with
  | zero =>
    change P (evalPolyOverKX [[1]] p) = _
    rw [evalPolyOverKX, evalPolyOverKX, pa, pm, pz, mul_zero, add_zero, pow_zero]
    exact hu
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, evalPolyOverKX, pa, pm, ih, pow_succ']
    change P (poly []) + _ = _
    rw [he, pz, zero_add]

lemma alg (n : ℕ) (hn : 0 < n) : IsAlgOverRat K (puiseuxRoot K n hn) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine ⟨[0,-1] :: (List.replicate m [] ++ [[1]]), ⟨[1], by simp, 1, by simp, one_ne_zero⟩, rel ?_⟩
  have hx : H (polyToLaurent [0,(-1 : K)]) = single 1 (-1) := by
    ext k
    rw [coeff_single]
    change (polyToLaurent [0,(-1 : K)]).coeff k = _
    by_cases h : k < 0
    · simp [polyToLaurent, h, show k ≠ 1 by omega]
    obtain ⟨i,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt h)
    cases i with
    | zero => simp [polyToLaurent]
    | succ i => cases i <;> simp [polyToLaurent]; omega
  rw [evalPolyOverKX, pa, pm, tailpoly, ← pow_succ', rootpow, pz]
  unfold P puiseuxX
  dsimp only
  rw [hx, ht, embDomain_single, embDomain_single]
  simp

lemma prim (n : ℕ) (z : K) (h : OMA.S_mo_206362.IsPrimitiveRoot n z) :
    _root_.IsPrimitiveRoot z n := by
  refine ⟨h.2.1, fun l hl => Nat.dvd_of_mod_eq_zero ?_⟩
  by_contra hn
  apply h.2.2 _ (Nat.pos_of_ne_zero hn) (Nat.mod_lt l h.1)
  conv at hl => lhs; rhs; rw [← Nat.mod_add_div l n]
  simpa [_root_.pow_add, pow_mul, h.2.1] using hl

lemma fixed (n : ℕ) (hn : 0 < n) (z : K) (h : _root_.IsPrimitiveRoot z n)
    (f : OMA.S_mo_206362.LaurentSeries K) :
    laurentEq (kummerAut z f) f ↔ ∃ g, laurentEq f (laurentScale n hn g) := by
  constructor
  · intro hf
    let g : OMA.S_mo_206362.LaurentSeries K :=
      ⟨fun i => f.coeff (n * i), min f.bound 0, fun i hi => f.zero_lt _ (by
        have hi' : i < 0 := by omega
        have := mul_le_mul_of_nonpos_right (show (1 : ℤ) ≤ n by omega) hi'.le
        omega)⟩
    refine ⟨g, fun i => ?_⟩
    change f.coeff i = if i % (n : ℤ) = 0 then f.coeff (n * (i / n : ℤ)) else 0
    split
    · rename_i he
      rw [Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero he)]
    · rename_i he
      by_contra hi
      have hh : z ^ i * f.coeff i = f.coeff i := hf i
      exact he (Int.emod_eq_zero_of_dvd ((h.zpow_eq_one_iff_dvd i).mp
        (mul_right_cancel₀ hi (hh.trans (one_mul _).symm))))
  · rintro ⟨g,hg⟩ i
    change z ^ i * f.coeff i = f.coeff i
    rw [hg i]
    simp only [laurentScale]
    split
    · rename_i he
      rw [(h.zpow_eq_one_iff_dvd i).mpr (Int.dvd_of_emod_eq_zero he), one_mul]
    · rw [mul_zero]

lemma km (z : K) (hz : z ≠ 0) (f g : OMA.S_mo_206362.LaurentSeries K) :
    laurentEq (kummerAut z (laurentMul f g)) (laurentMul (kummerAut z f) (kummerAut z g)) := by
  intro i
  simp only [kummerAut, laurentMul, fs]
  split
  · rw [mul_zero]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show z ^ (i - (f.bound + j)) = z ^ i / z ^ (f.bound + j) by rw [zpow_sub₀ hz]]
  field_simp

variable {I G : Type} [Group G]

lemma gen (f : I → G) (x : I) : freeLift f (freeGen x) = f x := mul_one _

lemma uniq (a b : FreeGrp I →* G) (h : ∀ i, a (freeGen i) = b (freeGen i)) : a = b := by
  apply MonoidHom.ext
  intro x
  refine Quot.inductionOn x ?_
  intro l
  induction l with
  | nil => exact a.map_one.trans b.map_one.symm
  | cons c t ih =>
    let w : FreeGrp I := Quot.mk (FreeStep I) t
    change a w = b w at ih
    cases c with
    | inl i =>
      change a (freeGen i * w) = b (freeGen i * w)
      rw [map_mul, map_mul, h, ih]
    | inr i =>
      change a ((freeGen i)⁻¹ * w) = b ((freeGen i)⁻¹ * w)
      rw [map_mul, map_mul, map_inv, map_inv, h, ih]

lemma central (a : FreeGrp Unit →* G) (g : G)
    (h : g * a (freeGen ()) = a (freeGen ()) * g) (x : FreeGrp Unit) :
    g * a x = a x * g := by
  have hh : (MulAut.conj g).toMonoidHom.comp a = a := by
    apply uniq
    intro i
    change g * a (freeGen ()) * g⁻¹ = a (freeGen ())
    rw [h, mul_inv_cancel_right]
  exact mul_inv_eq_iff_eq_mul.mp (show g * a x * g⁻¹ = a x from DFunLike.congr_fun hh x)

lemma pc (x y : ProfiniteCompletion (FreeGrp Unit)) : x * y = y * x := by
  have aux (w : ProfiniteCompletion (FreeGrp Unit)) (m : ℕ) [Group (FinCarrier m)]
      (a : FreeGrp Unit →* FinCarrier m) (g : FinCarrier m)
      (h : g * a (freeGen ()) = a (freeGen ()) * g) :
      g * w.proj m a = w.proj m a * g := by
    have hh : (MulAut.conj g).toMonoidHom.comp a = a := by
      apply uniq
      intro i
      exact mul_inv_eq_of_eq_mul h
    have hw := w.compat a (MulAut.conj g).toMonoidHom
    rw [hh] at hw
    exact mul_inv_eq_iff_eq_mul.mp hw.symm
  cases x
  cases y
  change ProfiniteCompletion.mk _ _ = ProfiniteCompletion.mk _ _
  congr
  funext m inst a
  rename_i xp xc yp yc
  exact aux ⟨yp,yc⟩ m a (xp m a) (aux ⟨xp,xc⟩ m a _ rfl).symm

lemma noncomm [DecidableEq I] (x y : I) (h : x ≠ y) :
    ∃ a b : FreeGrp I, toProfinite _ a * toProfinite _ b ≠ toProfinite _ b * toProfinite _ a := by
  classical
  let S := Equiv.Perm (Fin 3)
  let m := Fintype.card S
  let e : FinCarrier m ≃ S :=
    (show FinCarrier m ≃ Fin m from ⟨FinCarrier.val, FinCarrier.mk, fun _ => rfl, fun _ => rfl⟩).trans
      (Fintype.equivFin S).symm
  let : Group (FinCarrier m) := e.group
  let a : S := Equiv.swap 0 1
  let b : S := Equiv.swap 1 2
  let f : I → FinCarrier m := fun i => e.symm (if i = x then a else b)
  refine ⟨freeGen x, freeGen y, fun he => ?_⟩
  have hh := DFunLike.congr_fun (congrArg (fun w => e (profiniteEval m (freeLift f) w)) he) (0 : Fin 3)
  change e (freeLift f (freeGen x) * freeLift f (freeGen y)) 0 =
    e (freeLift f (freeGen y) * freeLift f (freeGen x)) 0 at hh
  have em (u v : FinCarrier m) : e (u*v) = e u * e v := e.mulEquiv.map_mul u v
  rw [em, em, gen, gen] at hh
  simp [f, h.symm] at hh
  revert hh
  decide

def maps (I G : Type) [Group G] : (FreeGrp I →* G) ≃ (I → G) where
  toFun a i := a (freeGen i)
  invFun := freeLift
  left_inv _ := uniq _ _ (gen _)
  right_inv f := funext (gen f)

lemma rank (m n : ℕ) (h : m ≠ n) : ¬ GrpIso (FreeGrp (Fin m)) (FreeGrp (Fin n)) := by
  rintro ⟨a,hi,hs⟩
  let e := MulEquiv.ofBijective a ⟨fun _ _ => hi _ _, hs⟩
  let T := Multiplicative (ZMod 2)
  let d : (FreeGrp (Fin m) →* T) ≃ (FreeGrp (Fin n) →* T) :=
    ⟨fun f => f.comp e.symm.toMonoidHom, fun f => f.comp e.toMonoidHom,
      fun f => MonoidHom.ext fun x => by simp, fun f => MonoidHom.ext fun x => by simp⟩
  have hc := Fintype.card_congr (((maps (Fin m) T).symm.trans d).trans (maps (Fin n) T))
  have ht : Fintype.card T = 2 := ZMod.card 2
  apply h
  apply (pow_right_strictMono₀ (show 1 < (2 : ℕ) by decide)).injective
  simpa [Fintype.card_fun, ht] using hc

end OMA.Aux_mo_206362

open OMA.S_mo_206362 OMA.Aux_mo_206362

theorem OMA.solution : type_of% @OMA.S_mo_206362.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ⟨?_, pc⟩, rank⟩
  · intro K _ _
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro f ⟨i,hi⟩
      have hf : H f ≠ 0 := fun h => hi (congrArg (fun x => x.coeff i) h)
      let x := (H f)⁻¹
      let g : OMA.S_mo_206362.LaurentSeries K :=
        ⟨x.coeff, x.order, fun _ h => HahnSeries.coeff_eq_zero_of_lt_order h⟩
      have hg : H g = (H f)⁻¹ := rfl
      have ho : H (laurentOne K) = 1 := (ht 0).trans (by simp)
      exact ⟨g, eqH.mpr (by rw [hm, hg, ho, mul_inv_cancel₀ hf]),
        eqH.mpr (by rw [hm, hg, ho, inv_mul_cancel₀ hf])⟩
    · intro n hn
      refine ⟨?_, ?_, ?_⟩
      · intro f g h
        rw [eqH, hs, hs] at h
        exact eqH.mpr (HahnSeries.embDomain_injective h)
      · intro f g
        rw [eqH, ha, hs, hs, hs, ha, HahnSeries.embDomain_add]
      · intro f g
        rw [eqH, hm, hs, hs, hs, hm]
        exact HahnSeries.embDomain_mul _ (fun i j => mul_add (n : ℤ) i j) _ _
    · intro n hn
      exact ⟨rel ((pp _ _).trans (rootpow n hn)), alg n hn⟩
    · rintro n hn ⟨f,h⟩
      have he := h 1
      simp [laurentScale, puiseuxRoot, laurentT,
        show ¬ (n : ℤ) ∣ 1 by exact_mod_cast (show ¬ n ∣ 1 by simp; omega)] at he
  · intro K _ n hn z hz
    have h := prim n z hz
    have h0 := h.ne_zero hn.ne'
    refine ⟨fun f g => ⟨fun i => mul_add _ _ _, km z h0 f g⟩, ?_, ?_, fixed n hn z h⟩
    · intro f
      constructor <;> intro i <;> simp [kummerAut, ← mul_assoc, zpow_ne_zero i h0]
    · intro a b
      constructor
      · intro he
        exact Fin.ext (h.pow_inj a.isLt b.isLt (by simpa [kummerAut, laurentT] using he 1))
      · rintro rfl i
        rfl
  · intro I G _ f
    exact ⟨gen f, fun a ha => uniq _ _ fun i => (ha i).trans (gen f i).symm⟩
  · intro I m _ f x
    exact gen f x
  · intro I J p s h y
    let a := freeLift (fun j => freeGen (s j))
    have he : (freeForget p).comp a = MonoidHom.id _ := by
      apply uniq
      intro j
      simp [a, freeForget, gen, h]
    exact ⟨a y, DFunLike.congr_fun he y⟩
  · intro I J L p q
    apply uniq
    intro i
    cases hi : p i <;> simp [freeForget, gen, hi]
  · intro I m _ p s h
    let f := fun i => (p i).getD 1
    have he (y) : freeLift f (freeGen (s y)) = y := by rw [gen]; simp [f,h]
    exact ⟨⟨freeLift f, fun y => ⟨_, he y⟩⟩,
      ⟨profiniteEval m (freeLift f), fun y => ⟨toProfinite _ (freeGen (s y)), he y⟩⟩⟩
  · intro I _ x y h
    obtain ⟨a,b,hab⟩ := noncomm x y h
    refine ⟨⟨a,b,fun e => hab (by rw [← map_mul, ← map_mul, e])⟩,
      ⟨_,_,hab⟩, ?_⟩
    rintro ⟨φ,hi,_⟩
    exact hab (hi _ _ (by rw [map_mul, map_mul, pc]))
  · intro a b
    exact central (MonoidHom.id _) a (central (MonoidHom.id _) (freeGen ()) rfl a).symm b
