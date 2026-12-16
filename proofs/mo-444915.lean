import OMAStatements.S_mo_444915
import Mathlib

-- Problem: mo-444915
-- Upstream: https://mathoverflow.net/questions/444915
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_444915

namespace OMA.Aux_mo_444915
open Filter

variable {S : ProfiniteSys}

theorem extE {x y : Elem S} (h : ∀ i, x.val i = y.val i) : x = y := by
  cases x
  cases y
  congr
  exact funext h

instance (S : ProfiniteSys) : Group (Elem S) where
  mul := elemMul S
  one := elemOne S
  inv := elemInv S
  mul_assoc a b c := extE fun i => (S.grp i).mul_assoc _ _ _
  one_mul a := extE fun i => (S.grp i).one_mul _
  mul_one a := extE fun i => (S.grp i).mul_one _
  inv_mul_cancel a := extE fun i => (S.grp i).inv_mul _

theorem down {m k : ℕ} (h : m ≤ k) {x y : Elem S} (e : x.val k = y.val k) :
    x.val m = y.val m := by
  induction h with
  | refl => exact e
  | step h ih => exact ih (by rw [← x.compat, ← y.compat, e])

noncomputable def U := Ultrafilter.of (atTop : Filter ℕ)

theorem large (m : ℕ) : ∀ᶠ i in U, m ≤ i :=
  (eventually_ge_atTop m).filter_mono (Ultrafilter.of_le _)

theorem limitE (a : ℕ → ∀ i, Fin (S.grp i).card)
    (h : ∀ i, ∀ᶠ k in U, S.proj i (a k (i+1)) = a k i) :
    ∃ x : Elem S, ∀ i, ∀ᶠ k in U, a k i = x.val i := by
  have hh (i : ℕ) : ∃ v, ∀ᶠ k in U, a k i = v :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun k => ⟨_, rfl⟩)
  choose v hv using hh
  refine ⟨⟨v, fun i => ?_⟩, hv⟩
  obtain ⟨k, hk, ha, hb⟩ := ((h i).and ((hv i).and (hv (i+1)))).exists
  rwa [← ha, ← hb]

theorem lim (a : ℕ → Elem S) : ∃ x : Elem S, ∀ i, ∀ᶠ k in U, (a k).val i = x.val i :=
  limitE (fun k => (a k).val) fun i => Eventually.of_forall fun k => (a k).compat i

theorem liftE (S : ProfiniteSys) (m : ℕ) (v : Fin (S.grp m).card) :
    ∃ x : Elem S, x.val m = v := by
  have pre (n : ℕ) (w : Fin (S.grp n).card) :
      ∃ a : ∀ i, Fin (S.grp i).card, a n = w ∧ ∀ i < n, S.proj i (a (i+1)) = a i := by
    induction n with
    | zero => exact ⟨Function.update (elemOne S).val 0 w, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨a, ha, hb⟩ := ih (S.proj n w)
      refine ⟨Function.update a (n+1) w, by simp, fun i hi => ?_⟩
      rw [Function.update_of_ne (show i ≠ n+1 by omega)]
      by_cases e : i = n
      · subst i
        rw [Function.update_self, ha]
      rw [Function.update_of_ne (show i+1 ≠ n+1 by omega)]
      exact hb i (by omega)
  have ex (k : ℕ) : ∃ a : ∀ i, Fin (S.grp i).card, a m = v ∧
      ∀ i < m+k, S.proj i (a (i+1)) = a i := by
    induction k with
    | zero => exact pre m v
    | succ k ih =>
      obtain ⟨a, ha, hb⟩ := ih
      obtain ⟨w, hw⟩ := S.proj_surj (m+k) (a (m+k))
      refine ⟨Function.update a (m+k+1) w, by rw [Function.update_of_ne (by omega), ha],
        fun i hi => ?_⟩
      rw [Function.update_of_ne (show i ≠ m+k+1 by omega)]
      by_cases e : i = m+k
      · subst i
        rw [Function.update_self, hw]
      rw [Function.update_of_ne (show i+1 ≠ m+k+1 by omega)]
      exact hb i (by omega)
  choose a ha hb using ex
  obtain ⟨x, hx⟩ := limitE (S := S) a fun i =>
    (large (i+1)).mono fun k hk => hb k i (by omega)
  obtain ⟨k, hk⟩ := (hx m).exists
  exact ⟨x, hk.symm.trans (ha k)⟩

theorem conjLim (x g : Elem S)
    (h : ∀ i, ∃ t : Elem S, (elemConj S t g).val i = x.val i) : ElemConj S x g := by
  choose t ht using h
  obtain ⟨u, hu⟩ := lim t
  refine ⟨u, extE fun i => ?_⟩
  obtain ⟨k, hk, he⟩ := ((large i).and (hu i)).exists
  have e := down hk (ht k)
  change (S.grp i).conj ((t k).val i) (g.val i) = _ at e
  rw [he] at e
  exact e

theorem interiorE (hc : CoveredByCountableConj S) :
    ∃ x : Elem S, x.val 0 = (S.grp 0).one ∧ ∃ m, HasOpenConjClass S x m := by
  obtain ⟨g, hg⟩ := hc
  by_contra hn
  let B := {x : Elem S // x.val 0 = (S.grp 0).one} × ℕ
  have step (n : ℕ) (b : B) : ∃ c : B, b.2 ≤ c.2 ∧ c.1.val.val b.2 = b.1.val.val b.2 ∧
      ∀ t : Elem S, (elemConj S t (g n)).val c.2 ≠ c.1.val.val c.2 := by
    have bad : ∃ y : Elem S, y.val b.2 = b.1.val.val b.2 ∧ ¬ ElemConj S y (g n) := by
      by_contra! h
      obtain ⟨t, ht⟩ := h b.1.val rfl
      refine hn ⟨b.1.val, b.1.property, b.2, fun y hy => ?_⟩
      obtain ⟨u, hu⟩ := h y hy
      refine ⟨u * t⁻¹, ?_⟩
      rw [← ht, ← hu]
      change u * t⁻¹ * (t * g n * t⁻¹) * (u * t⁻¹)⁻¹ = u * g n * u⁻¹
      group
    obtain ⟨y, hy, hny⟩ := bad
    have hh := mt (conjLim y (g n)) hny
    push Not at hh
    obtain ⟨i, hi⟩ := hh
    exact ⟨(⟨y, (down (Nat.zero_le _) hy).trans b.1.property⟩, max b.2 i),
      le_max_left _ _, hy, fun t e => hi t (down (le_max_right b.2 i) e)⟩
  choose f hf using step
  let b : ℕ → B := Nat.rec (motive := fun _ => B) (⟨elemOne S, rfl⟩, 0) f
  have stay (i k : ℕ) (h : i ≤ k) :
      (b i).2 ≤ (b k).2 ∧ (b k).1.val.val (b i).2 = (b i).1.val.val (b i).2 := by
    induction h with
    | refl => exact ⟨le_rfl, rfl⟩
    | @step k _ ih =>
      exact ⟨ih.1.trans (hf k (b k)).1, (down ih.1 (hf k (b k)).2.1).trans ih.2⟩
  obtain ⟨x, hx⟩ := lim fun i => (b i).1.val
  obtain ⟨n, t, ht⟩ := hg x
  obtain ⟨k, hk, he⟩ := ((large (n+1)).and (hx (b (n+1)).2)).exists
  apply (hf n (b n)).2.2 t
  rw [ht]
  exact he.symm.trans (stay _ _ hk).2

def C (G : FinGrp) := Fin G.card

instance (G : FinGrp) : Finite (C G) := inferInstanceAs (Finite (Fin G.card))

instance (G : FinGrp) : Group (C G) where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.inv_mul

def ev (S : ProfiniteSys) (i : ℕ) : Elem S →* C (S.grp i) where
  toFun x := x.val i
  map_one' := rfl
  map_mul' _ _ := rfl

def pr (S : ProfiniteSys) (i : ℕ) : C (S.grp (i+1)) →* C (S.grp i) where
  toFun := S.proj i
  map_one' := (elemOne S).compat i
  map_mul' := S.proj_mul i

def wrap (G : FinGrp) (g : Fin G.card) : C G := g

theorem countC (G : FinGrp) (g : Fin G.card) :
    G.centCard g = Nat.card {t : C G // t * wrap G g * t⁻¹ = wrap G g} := by
  change _ = Nat.card {t : Fin G.card // G.conj t g = g}
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, FinGrp.centCard,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _), List.toFinset_filter]
  congr 1
  ext
  simp

theorem countMap {A B : Type} [Group A] [Finite A] [Finite B] (f : A → B)
    (P : B → Prop) (sur : ∀ b, P b → ∃ t, f t = b)
    (eq : ∀ t x, f (t * x) = f t ↔ f x = f 1) :
    Nat.card {x // P (f x)} =
      Nat.card {b // P b} * Nat.card {x // f x = f 1} := by
  classical
  let F : {x // P (f x)} → {b // P b} := fun x => ⟨f x, x.property⟩
  let := Fintype.ofFinite {b // P b}
  have fib (b : {b // P b}) : Nat.card {x // F x = b} = Nat.card {x // f x = f 1} := by
    obtain ⟨t, ht⟩ := sur b b.property
    symm
    apply Nat.card_congr
    have e (x : {x // f x = f 1}) : f (t * x.val) = b.val :=
      ((eq t _).mpr x.property).trans ht
    refine ⟨fun x => ⟨⟨t * x.val, (e x).symm ▸ b.property⟩, Subtype.ext (e x)⟩,
      fun y => ⟨t⁻¹ * y.val.val, (eq t _).mp ?_⟩, ?_, ?_⟩
    · rw [mul_inv_cancel_left, ht]
      exact congrArg Subtype.val y.property
    · intro x
      exact Subtype.ext (inv_mul_cancel_left t x.val)
    · intro y
      exact Subtype.ext (Subtype.ext (mul_inv_cancel_left t y.val.val))
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv F), Nat.card_sigma]
  simp only [fib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]

theorem stepC (g : Elem S) (m : ℕ) (ho : HasOpenConjClass S g m) (i : ℕ) (hi : m ≤ i) :
    (S.grp (i+1)).centCard (g.val (i+1)) = (S.grp i).centCard (g.val i) := by
  let p := pr S i
  let a := ev S (i+1) g
  let b := ev S i g
  have ep : p a = b := g.compat i
  let f := fun t : C (S.grp (i+1)) => t * a * t⁻¹
  have sur : ∀ y, p y = b → ∃ t, f t = y := by
    intro y hy
    obtain ⟨x, hx⟩ := liftE S (i+1) y
    have e : x.val i = g.val i := by rw [← x.compat, hx]; exact hy
    obtain ⟨t, ht⟩ := ho x (down hi e)
    exact ⟨ev S (i+1) t, (congrArg (ev S (i+1)) ht).trans hx⟩
  have h := countMap f (fun y => p y = b) sur (by
    intro t x
    simp [f, ← mul_assoc]
    rw [mul_assoc t x a, mul_assoc t (x * a), mul_left_cancel_iff])
  have j := countMap p (fun y => y * b * y⁻¹ = b) (fun y _ => S.proj_surj i y)
    (by intro t x; simp)
  have ea : f 1 = a := by simp [f]
  rw [ea] at h
  have eqp : (fun x => p (f x) = b) = (fun x => p x * b * (p x)⁻¹ = b) := by
    funext x
    simp [f, ep]
  rw [eqp] at h
  have c := h.symm.trans j
  have d := countMap p (fun y => y = b) (fun y _ => S.proj_surj i y)
    (by intro t x; simp)
  have one : Nat.card {y // y = b} = 1 := by simp
  rw [one, one_mul] at d
  rw [d, mul_comm] at c
  rw [countC, countC]
  have : Nonempty {x // p x = p 1} := ⟨1, rfl⟩
  exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := {x // p x = p 1})) c

theorem stable (g : Elem S) (m : ℕ) (ho : HasOpenConjClass S g m) (k : ℕ) (hk : m ≤ k) :
    (S.grp k).centCard (g.val k) = (S.grp m).centCard (g.val m) := by
  induction hk with
  | refl => rfl
  | @step i hi ih => exact (stepC g m ho i hi).trans ih

theorem factorial (n : ℕ) : fact n = n.factorial := by
  induction n <;> simp_all [fact, Nat.factorial]

theorem bound (G : FinGrp) (a : C G) : orderOf a ≤ G.centCard a := by
  rw [countC G a]
  let f : Fin (orderOf a) → {t : C G // t * a * t⁻¹ = a} :=
    fun i => ⟨a ^ i.val, by rw [(Commute.refl a).pow_left i.val |>.eq, mul_inv_cancel_right]⟩
  have inj : Function.Injective f := fun i j h =>
    Fin.ext (pow_injOn_Iio_orderOf (x := a) i.isLt j.isLt (congrArg Subtype.val h))
  simpa [wrap] using Nat.card_le_card_of_injective f inj

theorem tors (g : Elem S) (m : ℕ) (ho : HasOpenConjClass S g m) :
    elemPow S g (fact ((S.grp m).centCard (g.val m))) = elemOne S := by
  have powE (n : ℕ) : elemPow S g n = g ^ n := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih => rw [elemPow, ih, pow_succ']; rfl
  rw [powE, factorial]
  apply extE
  intro i
  let k := max m i
  apply down (le_max_right m i)
  change ev S k (g ^ _) = 1
  rw [map_pow, ← stable g m ho k (le_max_left _ _)]
  exact orderOf_dvd_iff_pow_eq_one.mp
    (Nat.dvd_factorial (orderOf_pos _) (bound _ (ev S k g)))

theorem fullC (G : FinGrp) (a : Fin G.card) (h : ∀ t, G.conj t a = a) :
    G.centCard a = G.card := by
  simp [FinGrp.centCard, h]

theorem noFull (hi : IsInfiniteSys S) (g : Elem S) (m : ℕ) (ho : HasOpenConjClass S g m)
    (h : ∀ i t, (S.grp i).conj t (g.val i) = g.val i) : False := by
  obtain ⟨k, hk⟩ := hi m
  have hm : m ≤ k := by
    by_contra! e
    have sur : Function.Surjective (fun v : Fin (S.grp m).card => (Classical.choose (liftE S m v)).val k) := by
      intro v
      obtain ⟨x, hx⟩ := liftE S k v
      exact ⟨x.val m, (down e.le (Classical.choose_spec (liftE S m (x.val m)))).trans hx⟩
    have := Fintype.card_le_of_surjective _ sur
    simp at this
    omega
  have := stable g m ho k hm
  rw [fullC _ _ (h k), fullC _ _ (h m)] at this
  omega

theorem abel (hi : IsInfiniteSys S) (ha : IsAbelianSys S) : ¬ CoveredByCountableConj S := by
  intro hc
  obtain ⟨x, _, m, ho⟩ := interiorE hc
  apply noFull hi x m ho
  intro i t
  rw [FinGrp.conj, ha i t, (S.grp i).mul_assoc, (S.grp i).mul_inv, (S.grp i).mul_one]

theorem quotientE (S A : ProfiniteSys) (hi : IsInfiniteSys A) (ha : IsAbelianSys A)
    (f : Elem S → Elem A) (hm : ∀ x y, f (elemMul S x y) = elemMul A (f x) (f y))
    (hs : Function.Surjective f) : ¬ CoveredByCountableConj S := by
  let F : Elem S →* Elem A := MonoidHom.mk' f hm
  rintro ⟨g, hg⟩
  apply abel hi ha
  refine ⟨fun i => F (g i), fun y => ?_⟩
  obtain ⟨x, rfl⟩ := hs y
  obtain ⟨i, t, rfl⟩ := hg x
  refine ⟨i, F t, ?_⟩
  change F t * F (g i) * (F t)⁻¹ = F (t * g i * t⁻¹)
  rw [map_mul, map_mul, map_inv]

theorem sndMk (G H : FinGrp) (a : Fin G.card) (b : Fin H.card) :
    pairSnd G H (pairMk G H a b) = b := by
  apply Fin.ext
  dsimp only [pairMk, pairSnd]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]

theorem prodE (F : ℕ → FinGrp) (h : ∀ k, 2 ≤ (F k).card) :
    ¬ CoveredByCountableConj (prodSys F) := by
  classical
  rintro ⟨g, hg⟩
  let q (i : ℕ) (x : Elem (prodSys F)) := pairSnd (prodFinGrp F i) (F i) (x.val (i+1))
  have ne (i : ℕ) : ∃ v : Fin (F i).card, v ≠ (F i).one := by
    have := h i
    by_contra! e
    have he := (e ⟨0, by omega⟩).trans (e ⟨1, by omega⟩).symm
    exact Nat.zero_ne_one (congrArg Fin.val he)
  choose v hv using ne
  let w (i : ℕ) := if q i (g i) = (F i).one then v i else (F i).one
  let a := Nat.rec (motive := fun i => Fin (prodFinGrp F i).card)
    (prodFinGrp F 0).one (fun i z => pairMk (prodFinGrp F i) (F i) z (w i))
  let x : Elem (prodSys F) := ⟨a, fun i => by
    change pairFst _ _ (pairMk (prodFinGrp F i) (F i) (a i) (w i)) = _
    apply Fin.ext
    dsimp only [pairFst, pairMk]
    rw [Nat.mul_comm, Nat.mul_add_div (F i).card_pos, Nat.div_eq_of_lt (w i).isLt, Nat.add_zero]⟩
  obtain ⟨i, t, ht⟩ := hg x
  have he : (F i).conj (q i t) (q i (g i)) = w i := by
    have e := congrArg (q i) ht
    have ex : q i x = w i := sndMk _ _ (a i) (w i)
    rw [ex] at e
    dsimp only [q, elemConj, elemMul, elemInv, prodSys, prodFinGrp, pairFinGrp] at e
    simp only [sndMk] at e
    exact e
  unfold w at he
  split at he
  next e =>
    rw [e, FinGrp.conj, (F i).mul_one, (F i).mul_inv] at he
    exact hv i he.symm
  next e =>
    apply e
    let u := wrap (F i) (q i t)
    let z := wrap (F i) (q i (g i))
    change u * z * u⁻¹ = 1 at he
    change z = 1
    simpa [mul_assoc] using congrArg (fun y => u⁻¹ * y * u) he

theorem signE (x : Elem dih3Sys) (i : ℕ) :
    (x.val i).val / 3^(i+1) = (x.val 0).val / 3 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← ih, ← x.compat i]
    dsimp only [dih3Sys, dihMk]
    have h : 0 < 3^(i+1) := by positivity
    rw [Nat.mul_comm, Nat.mul_add_div h, Nat.div_eq_of_lt (Nat.mod_lt _ h)]
    rfl

theorem halfE (n : ℕ) (b : ℕ) (hb : b < 3^(n+1)) :
    ∃ a : ℕ, a < 3^(n+1) ∧ (b + (3^(n+1) - a)) % 3^(n+1) = a := by
  let N := 3^(n+1)
  have hn : 0 < N := by unfold N; positivity
  let f : Fin N → Fin N := fun a => ⟨(2*a.val)%N, Nat.mod_lt _ hn⟩
  have inj : Function.Injective f := by
    intro x y he
    have hc : N.Coprime 2 := (show Nat.Coprime 3 2 by decide).pow_left _
    have h : x.val ≡ y.val [MOD N] :=
      Nat.ModEq.cancel_left_of_coprime hc (congrArg Fin.val he)
    exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using h)
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective inj ⟨b, hb⟩
  have he : (2*a.val)%N = b := congrArg Fin.val ha
  refine ⟨a.val, a.isLt, ?_⟩
  change (b + (N - a.val)) % N = a.val
  rw [← he, Nat.mod_add_mod, show 2*a.val + (N-a.val) = a.val + N by have := a.isLt; omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

theorem flipE : HasOpenConjClass dih3Sys dih3Flip 0 := by
  intro x hx
  apply conjLim
  intro i
  let N := 3^(i+1)
  have hn : 0 < N := by unfold N; positivity
  have hs : (x.val i).val / N = 1 := by
    unfold N
    rw [signE x i, show x.val 0 = dih3Flip.val 0 from hx]
    rfl
  obtain ⟨a, ha, he⟩ := halfE i _ (Nat.mod_lt (x.val i).val hn)
  let t : Fin (dih3Sys.grp i).card := ⟨a, by change a < 2 * N; change a < N at ha; omega⟩
  obtain ⟨u, hu⟩ := liftE dih3Sys i t
  refine ⟨u, ?_⟩
  have eq : (dih3Sys.grp i).mul t (dih3Flip.val i) = (dih3Sys.grp i).mul (x.val i) t := by
    apply Fin.ext
    dsimp only [dih3Sys, dihGrp, dih3Flip, dihMk, dihMulCoord, t]
    change a < N at ha
    change ((x.val i).val % N + (N - a)) % N = a at he
    unfold N at *
    simp only [Nat.one_mul, Nat.add_zero, Nat.div_self hn, Nat.mod_self, hs,
      Nat.div_eq_of_lt ha, Nat.mod_eq_of_lt ha, Nat.zero_add, ↓reduceIte, he, Nat.one_ne_zero]
  change (dih3Sys.grp i).mul ((dih3Sys.grp i).mul (u.val i) (dih3Flip.val i))
    ((dih3Sys.grp i).inv (u.val i)) = _
  rw [hu, eq, (dih3Sys.grp i).mul_assoc, (dih3Sys.grp i).mul_inv, (dih3Sys.grp i).mul_one]

theorem rotC (N : ℕ) (hn : 0 < N) (x : Fin (dihGrp N hn).card) (hx : x.val / N = 0) :
    N ≤ (dihGrp N hn).centCard x := by
  let G := dihGrp N hn
  have e (a : Fin N) : G.conj ⟨a.val, by change a.val < 2*N; have := a.isLt; omega⟩ x = x := by
    let t : Fin G.card := ⟨a.val, by change a.val < 2*N; have := a.isLt; omega⟩
    have comm : G.mul t x = G.mul x t := by
      apply Fin.ext
      dsimp only [G, dihGrp, dihMk, dihMulCoord, t]
      simp only [hx, Nat.div_eq_of_lt a.isLt, ↓reduceIte, Nat.add_comm]
    change G.mul (G.mul t x) (G.inv t) = x
    rw [comm, G.mul_assoc, G.mul_inv, G.mul_one]
  rw [countC]
  change N ≤ Nat.card {t : Fin G.card // G.conj t x = x}
  let f : Fin N → {t : Fin G.card // G.conj t x = x} := fun a => ⟨_, e a⟩
  have inj : Function.Injective f := fun _ _ h =>
    Fin.ext (congrArg (fun y => y.val.val) h)
  simpa using Nat.card_le_card_of_injective f inj

theorem noDih : ¬ CoveredByCountableConj dih3Sys := by
  intro hc
  obtain ⟨x, hx, m, ho⟩ := interiorE hc
  let c := (dih3Sys.grp m).centCard (x.val m)
  let k := m + c
  have hs : (x.val k).val / 3^(k+1) = 0 := by rw [signE, hx]; rfl
  have h : 3^(k+1) ≤ (dih3Sys.grp k).centCard (x.val k) :=
    rotC _ (by positivity) _ hs
  rw [stable x m ho k (Nat.le_add_right _ _)] at h
  have hl := Nat.lt_pow_self (n := k+1) (show 1 < 3 by decide)
  change 3^(k+1) ≤ c at h
  omega

theorem noZ : ¬ CoveredByCountableConj z2Sys := by
  apply abel
  · intro i
    refine ⟨i+1, ?_⟩
    change 2^(i+1) < 2^(i+1+1)
    exact pow_lt_pow_right₀ (by decide) (by omega)
  · intro i a b
    apply Fin.ext
    dsimp only [z2Sys, cyclicGrp]
    rw [Nat.add_comm]

end OMA.Aux_mo_444915

open OMA.Aux_mo_444915

theorem OMA.solution : type_of% @OMA.S_mo_444915.main := by
  refine ⟨⟨fun _ g m h => ⟨stable g m h, tors g m h⟩, ?_⟩, ?_, ⟨flipE, noDih⟩,
    prodE, ?_, fun h => noZ ⟨natToZ2, h⟩, noZ⟩
  · intro S hi hf hc
    obtain ⟨x, _, m, ho⟩ := interiorE hc
    have e : x = elemOne S := by
      by_contra hn
      exact hf x hn _ (by rw [factorial]; exact Nat.factorial_pos _) (tors x m ho)
    subst x
    apply noFull hi _ m ho
    intro i t
    change (S.grp i).conj t (S.grp i).one = _
    rw [FinGrp.conj, (S.grp i).mul_one, (S.grp i).mul_inv]
    rfl
  · rintro S A hi ha ⟨f, hm, hs⟩
    exact quotientE S A hi ha f hm hs
  · intro m x
    let n := (x.val m).val
    refine ⟨n, natToZ2 n, ⟨1, ?_⟩, ?_⟩
    · change (1 : Elem z2Sys) * natToZ2 n * 1⁻¹ = _
      simp
    · apply Fin.ext
      exact Nat.mod_eq_of_lt (x.val m).isLt
