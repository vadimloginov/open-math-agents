import OMAStatements.S_mo_260723
import Mathlib

-- Problem: mo-260723
-- Upstream: https://mathoverflow.net/questions/260723
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_260723
open MvPolynomial OMA.S_mo_260723
noncomputable section
variable {K : Type} [Field K] [CharZero K] {n m : ℕ}

abbrev M (n : ℕ) (K : Type) [Field K] := MvPolynomial (Fin n) K

omit [CharZero K] in
lemma ev (x : Fin n → K) (u : Fin m → M n K) (p : M m K) :
    eval x (aeval u p) = eval (fun i => eval x (u i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X]

def V (p : M n K) (x : Fin n → K) := eval (fun i => x i + (i : K)) p

lemma extV {p q : M n K} (h : ∀ x, V p x = V q x) : p = q := by
  apply MvPolynomial.funext
  intro x
  simpa [V] using h (fun i => x i - (i : K))

lemma sym {p : M n K} : isShiftedSymmetric p ↔
    ∀ (x : Fin n → K) (e : Equiv.Perm (Fin n)), V p (x ∘ e) = V p x := by
  constructor
  · intro h x e
    simpa only [map_add, map_sub, eval_C, eval_X, add_sub_cancel_right, eval_rename, ev, V] using congrArg (eval x) (h e)
  · intro h e
    apply MvPolynomial.funext
    intro x
    simpa only [map_add, map_sub, eval_C, eval_X, add_sub_cancel_right, eval_rename, ev, V] using h x e

lemma tr {p : M n K} : isTranslationInvariant p ↔
    ∀ (x : Fin n → K) (c : K), V p (fun i => x i + c) = V p x := by
  constructor
  · intro h x c
    simpa only [map_add, map_sub, eval_C, eval_X, add_sub_cancel_right, V, ev, add_right_comm] using congrArg (eval (fun i => x i + (i : K))) (h c)
  · intro h c
    apply extV
    intro x
    simpa only [map_add, map_sub, eval_C, eval_X, add_sub_cancel_right, V, ev, add_right_comm] using h x c

def E (x : Fin n → K) (k : ℕ) := eval x (esymm (Fin n) K k)

omit [CharZero K] in
lemma permE (x : Fin n → K) (e : Equiv.Perm (Fin n)) (k : ℕ) :
    E (x ∘ e) k = E x k := by
  rw [E, E, ← eval_rename, esymm_isSymmetric _ _ _ e]

omit [CharZero K] in
lemma reprSym (p : M n K) (hp : isShiftedSymmetric p) :
    ∃ P : M n K, ∀ x, V p x = eval (fun i : Fin n => E x (i.val + 1)) P := by
  obtain ⟨P,hP⟩ := (esymmAlgHom_fin_bijective K n).2 ⟨_,hp⟩
  have h := congrArg Subtype.val hP
  rw [esymmAlgHom_apply] at h
  refine ⟨P, fun x => ?_⟩
  unfold isShiftedSymmetric at hp
  simpa only [map_add, map_sub, eval_C, eval_X, add_sub_cancel_right, ev, V, E] using congrArg (eval x) h.symm

omit [CharZero K] in
lemma snocE (x : Fin n → K) (k : ℕ) :
    E (Fin.snoc x (0 : K)) (k+1) = E x (k+1) := by
  unfold E
  rw [← aeval_eq_eval, ← aeval_eq_eval, aeval_esymm_eq_multiset_esymm,
    aeval_esymm_eq_multiset_esymm, Fin.univ_castSuccEmb]
  simp only [Finset.cons_val, Finset.map_val, Multiset.map_cons, Multiset.map_map, Function.comp_def, Fin.coe_castSuccEmb, Fin.snoc_castSucc, Fin.snoc_last, Multiset.esymm, Multiset.powersetCard_cons]
  simp

omit [CharZero K] in
lemma topE (x : Fin n → K) : E x (n+1) = 0 := by
  unfold E esymm
  rw [Finset.powersetCard_eq_empty.mpr (by simp)]
  simp

def avg (x : Fin n → K) := (n : K)⁻¹ * ∑ i, x i
def ctr (x : Fin n → K) := fun i => x i - avg x

omit [CharZero K] in
lemma vc (x : Fin n → K) (k : ℕ) :
    V (centeredShiftedEsymm n k) x = E (ctr x) k := by
  simp only [map_sum, map_mul, map_sub, eval_C, eval_X, add_sub_cancel_right, V, centeredShiftedEsymm, ev, E]
  rfl

omit [CharZero K] in
lemma vb (x : Fin n → K) (P : M (n-1) K) :
    V (slBasisMap n P) x = eval (fun i : Fin (n-1) => E (ctr x) (i.val+2)) P := by
  unfold slBasisMap V
  rw [ev]
  simp only [← vc, V]

omit [CharZero K] in
lemma vs (x : Fin n → K) (p : M (n+1) K) (a : K) :
    V (constSpec n a p) x = V p (Fin.snoc x (a - n)) := by
  unfold V constSpec
  rw [ev]
  congr 2
  funext i
  cases i using Fin.lastCases <;> simp

lemma liftConst (a : K) (g : M n K) (hg : isShiftedSymmetric g) :
    ∃ f : M (n+1) K, isShiftedSymmetric f ∧ constSpec n a f = g := by
  let b := a - (n : K)
  let q : M n K := aeval (fun i => X i + C b) g
  have vq (x : Fin n → K) : V q x = V g (fun i => x i + b) := by
    simp only [map_add, eval_C, eval_X, V, q, ev, add_right_comm]
  have hq : isShiftedSymmetric q := by
    apply sym.mpr
    intro x e
    rw [vq, vq]
    exact sym.mp hg (fun i => x i + b) e
  obtain ⟨P,hP⟩ := reprSym q hq
  let f : M (n+1) K := aeval (fun j : Fin n =>
    aeval (fun i : Fin (n+1) => X i - C (i : K) - C b)
      (esymm (Fin (n+1)) K (j.val+1))) P
  have vf (x : Fin (n+1) → K) :
      V f x = eval (fun j : Fin n => E (fun i => x i - b) (j.val+1)) P := by
    simp only [map_sub, eval_C, eval_X, add_sub_cancel_right, V, f, ev, E]
  refine ⟨f, sym.mpr ?_, extV ?_⟩
  · intro x e
    rw [vf, vf]
    congr 2
    funext j
    exact permE (fun i => x i - b) e _
  · intro x
    rw [vs, vf]
    have he : (fun i => (Fin.snoc x b : Fin (n+1) → K) i - b) = Fin.snoc (fun i => x i - b) (0 : K) := by
      funext i
      cases i using Fin.lastCases <;> simp
    change eval (fun j : Fin n => E (fun i => (Fin.snoc x b : Fin (n+1) → K) i - b) (j.val+1)) P = _
    simp only [he, snocE, ← hP, vq, sub_add_cancel]

lemma obstruction (a : K) (f : M (n+1) K) (hf : isSlCenter f)
    (hs : isSlCenter (constSpec n a f)) : ∃ c : K, f = C c := by
  let g := constSpec n a f
  have red (x : Fin (n+1) → K) : V f x = V g (fun i : Fin n => x i.castSucc) := by
    let c := a - (n : K) - x (Fin.last n)
    rw [← tr.mp hf.2 x c, ← tr.mp hs.2 (fun i : Fin n => x i.castSucc) c, vs]
    congr 1
    funext i
    cases i using Fin.lastCases <;> simp [c]
  have one (x y : Fin (n+1) → K) (j : Fin (n+1)) (h : ∀ i, i ≠ j → x i = y i) :
      V f x = V f y := by
    let e := Equiv.swap j (Fin.last n)
    rw [← sym.mp hf.1 x e, ← sym.mp hf.1 y e, red, red]
    congr 1
    funext i
    apply h
    intro he
    have hh : e i.castSucc = e (Fin.last n) := by rw [he]; simp [e]
    exact Fin.castSucc_ne_last i (e.injective hh)
  have many (s : Finset (Fin (n+1))) (x : Fin (n+1) → K) (h : ∀ i, i ∉ s → x i = 0) :
      V f x = V f 0 := by
    induction s using Finset.induction_on generalizing x with
    | empty =>
      have hx : x = 0 := by funext i; exact h i (by simp)
      rw [hx]
    | @insert j s _ ih =>
      refine (one x (Function.update x j 0) j (by intro i hi; simp [hi])).trans (ih _ ?_)
      intro i hi
      by_cases hij : i = j
      · simp [hij]
      · simp [hij, h i (by simp [hij, hi])]
  refine ⟨V f 0, extV fun x => ?_⟩
  rw [many Finset.univ x (by simp)]
  simp [V]

omit [CharZero K] in
lemma ctrPerm (x : Fin n → K) (e : Equiv.Perm (Fin n)) :
    ctr (x ∘ e) = ctr x ∘ e := by
  funext i
  simp [ctr, avg, Equiv.sum_comp e x]

lemma ctrTr (hn : 1 ≤ n) (x : Fin n → K) (c : K) :
    ctr (fun i => x i + c) = ctr x := by
  have hn' : (n : K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  funext i
  simp [ctr, avg, Finset.sum_add_distrib, mul_add, hn']

lemma ctrSum (hn : 1 ≤ n) (x : Fin n → K) : E (ctr x) 1 = 0 := by
  have hn' : (n : K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp [E, esymm_one, ctr, avg, hn']

lemma rangeSL (hn : 1 ≤ n) (f : M n K) :
    isSlCenter f ↔ ∃ P : M (n-1) K, slBasisMap n P = f := by
  constructor
  · intro hf
    obtain ⟨P,hP⟩ := reprSym f hf.1
    cases n with
    | zero => omega
    | succ n =>
      let u : Fin (n+1) → M n K := Fin.cons 0 (fun i => X i)
      refine ⟨aeval u P, extV fun x => ?_⟩
      have ht : V f (ctr x) = V f x := by
        unfold ctr
        simpa [sub_eq_add_neg] using tr.mp hf.2 x (-avg x)
      rw [vb, ev, ← ht, hP]
      congr 2
      funext i
      cases i using Fin.cases with
      | zero => simp [u, ctrSum hn]
      | succ i => simp [u]
  · rintro ⟨P,rfl⟩
    refine ⟨sym.mpr fun x e => ?_, tr.mpr fun x c => ?_⟩
    · simp only [vb, ctrPerm, permE]
    · rw [vb, vb, ctrTr hn]

def first (n : ℕ) (K : Type) [Field K] := esymm (Fin n) K 1

omit [CharZero K] in
lemma divCtr (p : M n K) :
    first n K ∣ p - aeval (fun i => X i - C (n : K)⁻¹ * first n K) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X, mul_sub, ← sub_add, ← sub_mul]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)

omit [CharZero K] in
lemma reflectDiv (P : M (n+1) K)
    (hd : first (n+1) K ∣ (esymmAlgHom (Fin (n+1)) K (n+1) P).val) :
    X (0 : Fin (n+1)) ∣ P := by
  let A := esymmAlgHom (Fin (n+1)) K (n+1)
  have he : (A (X 0)).val = first (n+1) K := by
    rw [esymmAlgHom_apply, aeval_X]
    rfl
  have hn : first (n+1) K ≠ 0 := by
    intro h
    have hz : A (X 0) = A 0 := by
      rw [map_zero]
      exact Subtype.ext (he.trans h)
    exact X_ne_zero _ ((esymmAlgHom_fin_bijective K _).1 hz)
  obtain ⟨q,hq⟩ := hd
  have hs : IsSymmetric q := by
    intro e
    have hh := (A P).property e
    change rename e (A P).val = (A P).val at hh
    change (A P).val = _ at hq
    rw [hq, map_mul, show rename e (first (n+1) K) = first (n+1) K from
      esymm_isSymmetric _ _ _ e] at hh
    exact mul_left_cancel₀ hn hh
  obtain ⟨Q,hQ⟩ := (esymmAlgHom_fin_bijective K (n+1)).2 ⟨q,hs⟩
  refine ⟨Q, (esymmAlgHom_fin_bijective K _).1 ?_⟩
  rw [map_mul, hQ]
  apply Subtype.ext
  change (A P).val = (A (X 0)).val * q
  rw [he]
  exact hq

lemma injSL (hn : 1 ≤ n) : Function.Injective (slBasisMap (K := K) n) := by
  cases n with
  | zero => omega
  | succ n =>
    intro P Q h
    let R : M (n+1) K := rename Fin.succ (P - Q)
    let p := (esymmAlgHom (Fin (n+1)) K (n+1) R).val
    have hp : aeval (fun i : Fin (n+1) => X i - C ((n+1 : ℕ) : K)⁻¹ * first (n+1) K) p = 0 := by
      apply MvPolynomial.funext
      intro x
      rw [ev, map_zero]
      have hh := congrArg (fun t => V t x) h
      change V _ x = V _ x at hh
      rw [vb, vb] at hh
      unfold p
      rw [esymmAlgHom_apply, ev, show R = rename Fin.succ (P - Q) from rfl, eval_rename, map_sub]
      simp only [map_sub, map_mul, eval_C, eval_X, first, esymm_one, map_sum,
        Function.comp_def, Fin.val_succ]
      exact sub_eq_zero.mpr hh
    have hd := divCtr p
    rw [hp, sub_zero] at hd
    obtain ⟨q,hq⟩ := reflectDiv R hd
    apply MvPolynomial.funext
    intro x
    have hh := congrArg (eval (Fin.cons (0 : K) x : Fin (n+1) → K)) hq
    unfold R at hh
    rw [eval_rename, map_sub, map_mul, eval_X, Fin.cons_zero, zero_mul] at hh
    simpa [Function.comp_def] using sub_eq_zero.mp hh

lemma sumIdx (n : ℕ) :
    2 * (∑ i : Fin n, (i : K)) = (n : K) * (n - 1 : K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_succ]
    ring

lemma vBary (hn : 1 ≤ n) (x : Fin n → K) (f : M (n+1) K) :
    V (barySpec n f) x = V f (Fin.snoc x (avg x)) := by
  have hn' : (n : K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold V barySpec
  rw [ev]
  congr 2
  funext i
  cases i using Fin.lastCases with
  | cast i => simp
  | last =>
    simp [avg, Finset.sum_add_distrib]
    field_simp
    linear_combination sumIdx (K := K) n

lemma ctrSnoc (hn : 1 ≤ n) (x : Fin n → K) :
    ctr (Fin.snoc x (avg x)) = Fin.snoc (ctr x) (0 : K) := by
  have hn' : (n : K) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have he : avg (Fin.snoc x (avg x)) = avg x := by
    unfold avg
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have h1 : ((n+1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp
    push_cast
    ring
  funext i
  unfold ctr
  rw [he]
  cases i using Fin.lastCases <;> simp

lemma baryVal (hn : 1 ≤ n) (x : Fin n → K) (P : M n K) :
    V (barySpec n (slBasisMap (n+1) P)) x =
      eval (fun i : Fin n => E (ctr x) (i.val+2)) P := by
  rw [vBary hn, vb, ctrSnoc hn]
  simp only [snocE]
  rfl

lemma baryDown (hn : 1 ≤ n) (f : M (n+1) K) (hf : isSlCenter f) :
    isSlCenter (barySpec n f) := by
  obtain ⟨P,rfl⟩ := (rangeSL (by omega) f).mp hf
  refine ⟨sym.mpr fun x e => ?_, tr.mpr fun x c => ?_⟩
  · simp only [baryVal hn, ctrPerm, permE]
  · rw [baryVal hn, baryVal hn, ctrTr hn]

lemma baryUp (hn : 1 ≤ n) (g : M n K) (hg : isSlCenter g) :
    ∃ f : M (n+1) K, isSlCenter f ∧ barySpec n f = g := by
  obtain ⟨P,rfl⟩ := (rangeSL hn g).mp hg
  cases n with
  | zero => omega
  | succ n =>
    let Q : M (n+1) K := rename Fin.castSucc P
    refine ⟨slBasisMap (n+2) Q, (rangeSL (by omega) _).mpr ⟨Q,rfl⟩, extV fun x => ?_⟩
    rw [baryVal hn, vb]
    unfold Q
    rw [eval_rename]
    rfl

lemma coherent (hn : 1 ≤ n) (k : ℕ) :
    barySpec n (centeredShiftedEsymm (K := K) (n+1) (k+1)) =
      centeredShiftedEsymm n (k+1) := by
  apply extV
  intro x
  rw [vBary hn, vc, vc, ctrSnoc hn, snocE]

end
end OMA.Aux_mo_260723

open OMA.Aux_mo_260723 in
theorem OMA.solution : type_of% @OMA.S_mo_260723.main := by
  intro K _ _
  refine ⟨fun _ => liftConst, fun _ => obstruction, fun _ hn => ⟨injSL hn, rangeSL hn⟩, ?_⟩
  intro n hn
  refine ⟨baryDown hn, baryUp hn, ?_, ?_⟩
  · rintro (_ | k) hk _
    · omega
    · exact coherent hn k
  · rw [coherent hn]
    apply extV
    intro x
    rw [vc, topE]
    simp [V]
