import OMAStatements.S_mo_309387
import Mathlib

-- Problem: mo-309387
-- Upstream: https://mathoverflow.net/questions/309387
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_309387
open OMA.S_mo_309387
variable {A : Type*} [CommRing A] {n : ℕ}
abbrev M (n : ℕ) := Fin n → Bool
abbrev V (A : Type*) (n : ℕ) := M n → A
def sn (s : M n) (b : Bool) : M (n+1) := Fin.snoc s b
def cut (f : V A (n+1)) (b : Bool) : V A n := fun s => f (sn s b)
def pre (x : Fin (n+1) → A) : Fin n → A := fun i => x i.castSucc
def P (f : V A n) : V A n := fun s => koszulSign (extDeg s) * f s
omit [CommRing A] in
theorem splitEq {f g : V A (n+1)} (a : cut f false = cut g false)
    (b : cut f true = cut g true) : f = g := by
  funext s
  have h : ∀ c, cut f c = cut g c := by rintro (_|_) <;> assumption
  simpa [cut, sn] using congrFun (h (s (Fin.last n))) (Fin.init s)

theorem deg (s : M n) (b : Bool) :
    extDeg (sn s b) = extDeg s + if b then 1 else 0 := by
  unfold extDeg
  rw [Fin.sum_univ_castSucc]
  simp [sn]

theorem sg (i j : ℕ) : koszulSign (A := A) (i+j) = koszulSign i * koszulSign j := by
  unfold koszulSign
  split_ifs <;> first | omega | ring

theorem dc (x : Fin (n+1) → A) (f : V A (n+1)) (b : Bool) :
    cut (koszulDiff x f) b = koszulDiff (pre x) (cut f b) +
      if b then 0 else x (Fin.last n) • P (cut f true) := by
  funext s
  have ht (i : Fin n) : toggleMask (sn s b) i.castSucc true = sn (toggleMask s i true) b := by
    funext j
    cases j using Fin.lastCases <;> simp [toggleMask, sn, (Fin.castSucc_lt_last i).ne']
  have hl : toggleMask (sn s b) (Fin.last n) true = sn s true := by
    funext j
    cases j using Fin.lastCases <;> simp [toggleMask, sn]
  have hp (i : Fin n) : signPos (sn s b) i.castSucc = signPos s i := by
    unfold signPos
    rw [Fin.sum_univ_castSucc]
    simp [sn, (Fin.castSucc_lt_last i).not_gt]
  have he : signPos (sn s b) (Fin.last n) = extDeg s := by
    unfold signPos extDeg
    rw [Fin.sum_univ_castSucc]
    simp [sn]
  change koszulDiff x f (sn s b) = _
  rw [koszulDiff, Fin.sum_univ_castSucc, Pi.add_apply]
  congr 1
  · simp only [hp, ht]
    simp only [koszulDiff, pre, cut, sn, Fin.snoc_castSucc]
  · rw [he, hl]
    cases b <;> simp [sn, P, cut]; ring

theorem masks (F G : M n → A) (a : A) :
    sumMasks (fun s => F s + a * G s) = sumMasks F + a * sumMasks G := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumMasks, ih, ih, sumMasks, sumMasks]
    ring

theorem mz : sumMasks (fun _ : M n => (0:A)) = 0 := by
  induction n <;> simp [sumMasks, *]

theorem wc (f g : V A (n+1)) (b : Bool) :
    cut (wedge f g) b = wedge (cut f false) (cut g b) +
      if b then wedge (cut f true) (P (cut g false)) else 0 := by
  funext u
  have hd (s : M n) (c : Bool) :
      diffMask (sn u b) (sn s c) = sn (diffMask u s) (b && !c) := by
    funext j
    cases j using Fin.lastCases <;> simp [sn, diffMask]
  have hi (s t : M n) (c d : Bool) :
      invCount (sn s c) (sn t d) = invCount s t + if c then extDeg t else 0 := by
    unfold invCount
    rw [Fin.sum_univ_castSucc]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [Fin.sum_univ_castSucc]
      simp [sn, (Fin.castSucc_lt_last i).not_gt]
    · rw [Fin.sum_univ_castSucc]
      cases c <;> simp [sn, extDeg]
  have hs (s : M n) (c : Bool) :
      (∀ i, sn s c i = true → sn u b i = true) ↔
      (∀ i, s i = true → u i = true) ∧ (c = true → b = true) := by
    rw [Fin.forall_fin_succ']
    simp [sn]
  change wedge f g (sn u b) = _
  rw [wedge, sumMasks, Pi.add_apply]
  change sumMasks (fun s : M n => if ∀ i, sn s false i = true → sn u b i = true then
    koszulSign (invCount (sn s false) (diffMask (sn u b) (sn s false))) *
    f (sn s false) * g (diffMask (sn u b) (sn s false)) else 0) +
    sumMasks (fun s : M n => if ∀ i, sn s true i = true → sn u b i = true then
    koszulSign (invCount (sn s true) (diffMask (sn u b) (sn s true))) *
    f (sn s true) * g (diffMask (sn u b) (sn s true)) else 0) = _
  simp only [hd, hi, hs]
  cases b <;> simp [wedge, cut, P, mz, sg, mul_assoc, mul_left_comm, mul_comm]

theorem ca (f g : V A (n+1)) (b : Bool) : cut (f+g) b = cut f b + cut g b := rfl
theorem cs (f : V A (n+1)) (a : A) (b : Bool) : cut (a • f) b = a • cut f b := rfl
theorem cz (b : Bool) : cut (0 : V A (n+1)) b = 0 := rfl
theorem cn (f : V A (n+1)) (b : Bool) : cut (-f) b = -cut f b := rfl
theorem cp (f : V A (n+1)) (b : Bool) : cut (P f) b = if b then -P (cut f b) else P (cut f b) := by
  funext s
  cases b <;> simp [cut, P, deg, sg, show koszulSign (A:=A) 1 = -1 by simp [koszulSign]]

theorem pp (f : V A n) :
    P (P f) = f := by
  induction n with
  | zero =>
    funext s
    simp [P, extDeg, koszulSign]
  | succ n ih =>
    apply splitEq <;>
      simp only [cp, Bool.false_eq_true, if_false, if_true,
        ih, show ∀ f : V A n, P (-f) = -P f by intro f; funext s; simp [P], neg_neg]

theorem pa (f g : V A n) :
    P (f+g) = P f + P g := by
  induction n with
  | zero =>
    funext s
    simp [P, extDeg, koszulSign]
  | succ n ih =>
    apply splitEq <;>
      simp only [ca, cp, Bool.false_eq_true, if_false, if_true,
        ih, neg_add]

theorem ps (a : A) (f : V A n) :
    P (a • f) = a • P f := by
  induction n with
  | zero =>
    funext s
    simp [P, extDeg, koszulSign, Pi.smul_apply]
  | succ n ih =>
    apply splitEq <;>
      simp only [cs, cp, Bool.false_eq_true, if_false, if_true,
        ih, smul_neg]

theorem pn (f : V A n) :
    P (-f) = -P f := by
  induction n with
  | zero =>
    funext s
    simp [P, extDeg, koszulSign]
  | succ n ih =>
    apply splitEq <;>
      simp only [cn, cp, Bool.false_eq_true, if_false, if_true,
        ih, neg_neg]

theorem da (x : Fin n → A) (f g : V A n) :
    koszulDiff x (f+g) = koszulDiff x f + koszulDiff x g := by
  induction n with
  | zero =>
    funext s
    simp [koszulDiff, koszulSign]
  | succ n ih =>
    apply splitEq <;>
      simp only [ca, dc, Bool.false_eq_true, if_false, if_true,
        add_zero, ih, pa, smul_add]; abel

theorem ds (x : Fin n → A) (a : A) (f : V A n) :
    koszulDiff x (a • f) = a • koszulDiff x f := by
  induction n with
  | zero =>
    funext s
    simp [koszulDiff, koszulSign, Pi.smul_apply]
  | succ n ih =>
    apply splitEq <;>
      simp only [cs, dc, Bool.false_eq_true, if_false, if_true,
        add_zero, ih, ps, smul_add, smul_comm a]

theorem dn (x : Fin n → A) (f : V A n) : koszulDiff x (-f) = -koszulDiff x f := by
  simpa using ds x (-1) f

theorem dp (x : Fin n → A) (f : V A n) :
    koszulDiff x (P f) = -P (koszulDiff x f) := by
  induction n with
  | zero =>
    funext s
    simp [koszulDiff, P, extDeg, koszulSign]
  | succ n ih =>
    apply splitEq <;>
      simp only [cn, cp, dc, Bool.false_eq_true, if_false, if_true,
        add_zero, ih, pa, ps, pn, pp, dn, neg_add, smul_neg]

theorem dd (x : Fin n → A) (f : V A n) :
    koszulDiff x (koszulDiff x f) = 0 := by
  induction n with
  | zero =>
    funext s
    simp [koszulDiff, koszulSign]
  | succ n ih =>
    apply splitEq <;>
      simp only [cz, dc, Bool.false_eq_true, if_false, if_true,
        add_zero, zero_add, ih, da, ds, dp, smul_neg]; abel

theorem wal (f g h : V A n) :
    wedge (f+g) h = wedge f h + wedge g h := by
  induction n with
  | zero =>
    funext s
    simp [wedge, invCount, koszulSign, sumMasks]; ring
  | succ n ih =>
    apply splitEq <;>
      simp only [ca, wc, Bool.false_eq_true, if_false, if_true,
        add_zero, ih]; abel

theorem wsl (a : A) (f g : V A n) :
    wedge (a • f) g = a • wedge f g := by
  induction n with
  | zero =>
    funext s
    simp [wedge, invCount, koszulSign, sumMasks, Pi.smul_apply]; ring
  | succ n ih =>
    apply splitEq <;>
      simp only [cs, wc, Bool.false_eq_true, if_false, if_true,
        add_zero, ih, smul_add]

theorem war (f g h : V A n) :
    wedge f (g+h) = wedge f g + wedge f h := by
  induction n with
  | zero =>
    funext s
    simp [wedge, invCount, koszulSign, sumMasks]; ring
  | succ n ih =>
    apply splitEq <;>
      simp only [ca, wc, Bool.false_eq_true, if_false, if_true,
        add_zero, ih, pa]; abel

theorem wsr (a : A) (f g : V A n) :
    wedge f (a • g) = a • wedge f g := by
  induction n with
  | zero =>
    funext s
    simp [wedge, invCount, koszulSign, sumMasks, Pi.smul_apply]; ring
  | succ n ih =>
    apply splitEq <;>
      simp only [cs, wc, Bool.false_eq_true, if_false, if_true,
        add_zero, ih, ps, smul_add]

theorem wn (f g : V A n) : wedge (-f) g = -wedge f g := by
  simpa using wsl (-1) f g
theorem wnr (f g : V A n) : wedge f (-g) = -wedge f g := by
  simpa using wsr (-1) f g

theorem pw (f g : V A n) :
    P (wedge f g) = wedge (P f) (P g) := by
  induction n with
  | zero =>
    funext s
    simp [wedge, P, extDeg, invCount, koszulSign, sumMasks]
  | succ n ih =>
    apply splitEq <;>
      simp only [cp, wc, Bool.false_eq_true, if_false, if_true,
        add_zero, ih, pa, pp, wn, wnr, neg_add]

theorem dw (x : Fin n → A) (f g : V A n) :
    koszulDiff x (wedge f g) = wedge (koszulDiff x f) g + wedge (P f) (koszulDiff x g) := by
  induction n with
  | zero =>
    funext s
    simp [koszulDiff, wedge, P, extDeg, invCount, koszulSign, sumMasks]
  | succ n ih =>
    apply splitEq <;>
      simp only [ca, cp, dc, wc, Bool.false_eq_true, if_false, if_true,
        add_zero, ih, pa, ps, da, dp, pw, wal, war, wsl, wsr, wn, wnr, pp, smul_neg, smul_add] <;> abel

theorem up (s : M n) (i : Fin n) (h : s i = false) :
    extDeg (toggleMask s i true) = extDeg s + 1 := by
  unfold extDeg
  conv_rhs => rhs; rw [show (1:ℕ) = ∑ j : Fin n, if j = i then 1 else 0 by simp]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : j = i
  · subst j; simp [toggleMask, h]
  · simp [toggleMask, e]

theorem de : extDeg (emptyMask : M n) = 0 := by simp [extDeg, emptyMask]
theorem one (i : Fin n) : toggleMask emptyMask i true = singletonMask i := by
  funext j
  simp [toggleMask, singletonMask, emptyMask]
theorem d1 (i : Fin n) : extDeg (singletonMask i) = 1 := by
  simpa [one, de] using up emptyMask i rfl

theorem shift (x : Fin n → A) (f : V A n) (q : ℕ) (h : isHomog q f)
    (s : M n) (hs : extDeg s + 1 ≠ q) : koszulDiff x f s = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  split
  next e => rw [h _ (by rwa [up s i e]), mul_zero]
  · rfl

theorem atE (x : Fin n → A) (f : V A n) :
    koszulDiff x f emptyMask = ∑ i, f (singletonMask i) * x i := by
  have he (i : Fin n) : signPos emptyMask i = 0 := by simp [signPos, emptyMask]
  simp only [koszulDiff, show ∀ i : Fin n, emptyMask i = false from fun _ => rfl,
    if_true, he, one]
  simp [koszulSign, mul_comm]

theorem nz {s : M n} (h : s ≠ emptyMask) : ∃ i, s i = true := by
  by_contra! e
  exact h (funext fun i => by simpa [emptyMask] using e i)

theorem pos {s : M n} (h : s ≠ emptyMask) : extDeg s ≠ 0 := by
  obtain ⟨i, hi⟩ := nz h
  unfold extDeg
  simp
  aesop

theorem scalarD (x : Fin n → A) (a : A) : koszulDiff x (scalarElem a) = 0 := by
  funext s
  apply shift x _ 0 _ s (by omega)
  intro t ht
  simp [scalarElem, show t ≠ emptyMask by rintro rfl; exact ht de]

theorem genD (x : Fin n → A) (j : Fin n) :
    koszulDiff x (basisElem (singletonMask j)) = scalarElem (x j) := by
  funext s
  by_cases e : s = emptyMask
  · subst s
    have eq (i : Fin n) : singletonMask i = singletonMask j ↔ i = j := by
      constructor
      · intro h; simpa [singletonMask] using (congrFun h i).symm
      · exact congrArg singletonMask
    simp [atE, scalarElem, basisElem, eq]
  · rw [shift x _ 1 _ s (by have := pos e; omega)]
    · simp [scalarElem, e]
    · intro t ht
      simp [basisElem, show t ≠ singletonMask j by rintro rfl; exact ht (d1 j)]

theorem leib (x : Fin n → A) (q : ℕ) (f g : V A n) (h : isHomog q f) :
    koszulDiff x (wedge f g) = wedge (koszulDiff x f) g +
      koszulSign (A:=A) q • wedge f (koszulDiff x g) := by
  have e : P f = koszulSign (A:=A) q • f := by
    funext s
    by_cases v : extDeg s = q
    · simp [P, v]
    · simp [P, h s v]
  rw [dw, e, wsl]

theorem exactD (x : Fin n → A) (hr : isRegularSeq x) (f : V A n)
    (hf : koszulDiff x f = 0) (he : inIdeal x (f emptyMask)) :
    ∃ g, koszulDiff x g = f := by
  induction n with
  | zero =>
    obtain ⟨c,hc⟩ := he
    refine ⟨0, ?_⟩
    funext s
    rw [Subsingleton.elim s emptyMask, hc]
    simp [koszulDiff]
  | succ n ih =>
    have reg : isRegularSeq (pre x) := fun k a h => hr k.castSucc a h
    have low := congrArg (fun z => cut z false) hf
    have high := congrArg (fun z => cut z true) hf
    simp [dc, cz] at low high
    let a := x (Fin.last n)
    have ideal : inIdeal (pre x) (cut f true emptyMask) := by
      apply hr (Fin.last n)
      refine ⟨fun i => -(cut f false (singletonMask i)), ?_⟩
      have e := congrFun low emptyMask
      simp only [Pi.add_apply, atE, Pi.smul_apply, smul_eq_mul, P, de,
        show koszulSign (A:=A) 0 = 1 by rfl, one_mul, Pi.zero_apply] at e
      simp only [neg_mul, Finset.sum_neg_distrib]
      exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans e)
    obtain ⟨u,hu⟩ := ih _ reg _ high ideal
    obtain ⟨c,hc⟩ := he
    let v : V A n := u + scalarElem (c (Fin.last n) - u emptyMask)
    have hv : koszulDiff (pre x) v = cut f true := by
      unfold v
      rw [da, hu, scalarD, add_zero]
    have ve : v emptyMask = c (Fin.last n) := by simp [v, scalarElem]
    let w := cut f false + -(a • P v)
    have hw : koszulDiff (pre x) w = 0 := by
      unfold w
      rw [da, dn, ds, dp, hv, smul_neg, neg_neg]
      exact low
    have we : inIdeal (pre x) (w emptyMask) := by
      refine ⟨pre c, ?_⟩
      have se : sn (emptyMask : M n) false = emptyMask := by
        funext i
        cases i using Fin.lastCases <;> simp [sn, emptyMask]
      rw [Fin.sum_univ_castSucc] at hc
      simp only [w, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, P, ve,
        de, show koszulSign (A:=A) 0 = 1 by rfl, one_mul, cut, se, hc, pre, a]
      ring
    obtain ⟨z,hz⟩ := ih _ reg _ hw we
    let g : V A (n+1) := fun s => if s (Fin.last n) then v (Fin.init s) else z (Fin.init s)
    have gl : cut g false = z := by funext s; simp [cut,g,sn]
    have gh : cut g true = v := by funext s; simp [cut,g,sn]
    refine ⟨g, splitEq ?_ ?_⟩
    · simp [dc, gl, gh, hz, w, a]
    · simp [dc, gh, hv]

theorem delta (s : M n) (F : M n → A) :
    sumMasks (fun t => if t = s then F t else 0) = F s := by
  induction n with
  | zero =>
    rw [sumMasks, if_pos (Subsingleton.elim _ s)]
    exact congrArg F (Subsingleton.elim _ _)
  | succ n ih =>
    have aux (t : M n) (b : Bool) : sn t b = s ↔ t = Fin.init s ∧ b = s (Fin.last n) := by
      constructor
      · rintro rfl; simp [sn]
      · rintro ⟨rfl,rfl⟩; simp [sn]
    rw [sumMasks]
    change sumMasks (fun t => if sn t false = s then F (sn t false) else 0) +
      sumMasks (fun t => if sn t true = s then F (sn t true) else 0) = _
    have hh : sn (Fin.init s) (s (Fin.last n)) = s := Fin.snoc_init_self _
    cases h : s (Fin.last n) <;> rw [h] at hh <;> simp [aux,h,mz,ih,hh]

theorem factor (s : M n) (i : Fin n) (hi : s i = true) :
    wedge (basisElem (singletonMask i)) (basisElem (toggleMask s i false)) =
    koszulSign (A:=A) (invCount (singletonMask i) (toggleMask s i false)) • basisElem (A:=A) s := by
  funext u
  unfold wedge
  let F : M n → A := fun t => if ∀ j, t j = true → u j = true then
      koszulSign (invCount t (diffMask u t)) * basisElem (toggleMask s i false) (diffMask u t)
    else 0
  trans sumMasks (fun t => if t = singletonMask i then F t else 0)
  · apply congrArg sumMasks
    funext t
    by_cases h : t = singletonMask i <;> simp [F, basisElem, h]
  rw [delta]
  have sub : (∀ j, singletonMask i j = true → u j = true) ↔ u i = true := by
    simp [singletonMask]
  have diff : diffMask s (singletonMask i) = toggleMask s i false := by
    funext j
    by_cases e : j = i <;> simp [diffMask, singletonMask, toggleMask, e]
  unfold F
  rw [if_congr sub rfl rfl]
  by_cases e : u = s
  · subst u; simp [hi, diff, basisElem]
  · simp only [Pi.smul_apply, smul_eq_mul, basisElem, if_neg e, mul_zero]
    split
    next hu =>
      have ne : diffMask u (singletonMask i) ≠ toggleMask s i false := by
        intro he
        apply e
        funext j
        by_cases h : j = i
        · simp [h, hu, hi]
        · simpa [diffMask, singletonMask, toggleMask, h] using congrFun he j
      simp [ne]
    · rfl

theorem uniq (x : Fin n → A) (D : V A n → V A n)
    (ad : ∀ f g, D (f+g) = D f + D g)
    (sm : ∀ (a : A) f, D (a • f) = a • D f)
    (un : D (basisElem emptyMask) = 0)
    (ge : ∀ i, D (basisElem (singletonMask i)) = scalarElem (x i))
    (le : ∀ q f g, isHomog q f → D (wedge f g) = wedge (D f) g +
      koszulSign (A:=A) q • wedge f (D g)) (f : V A n) : D f = koszulDiff x f := by
  have eq (s : M n) : D (basisElem s) = koszulDiff x (basisElem s) := by
    induction s using WellFounded.induction (measure (fun t : M n => extDeg t)).wf with
    | h s ih =>
      by_cases e : s = emptyMask
      · subst s; rw [un]; exact (scalarD x 1).symm
      obtain ⟨i,hi⟩ := nz e
      let t := toggleMask s i false
      have ht : extDeg t < extDeg s := by
        have h := up t i (by simp [t,toggleMask])
        have r : toggleMask t i true = s := by
          funext j
          by_cases b : j = i <;> simp [toggleMask,t,b,hi]
        rw [r] at h
        omega
      have hom : isHomog 1 (basisElem (A:=A) (singletonMask i)) := by
        intro u hu
        simp [basisElem, show u ≠ singletonMask i by rintro rfl; exact hu (d1 i)]
      have h := le 1 _ (basisElem t) hom
      rw [ge, ih t ht, ← genD x, ← leib x 1 _ _ hom] at h
      unfold t at h
      rw [factor s i hi, sm, ds] at h
      unfold koszulSign at h
      split at h <;> simpa using h
  have rep : f = ∑ s : M n, f s • basisElem (A:=A) s := by
    funext t
    simp [Finset.sum_apply, basisElem]
  let L := AddMonoidHom.mk' D ad
  let R := AddMonoidHom.mk' (koszulDiff x) (da x)
  change L f = R f
  rw [rep, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  change D _ = koszulDiff x _
  rw [sm, ds, eq]

theorem proj (x : Fin n → A) (q : ℕ) (f g : V A n) (h : isHomog q f)
    (e : ∀ s, extDeg s = q → koszulDiff x g s = f s) :
    ∃ u, isHomog (q+1) u ∧ koszulDiff x u = f := by
  let u : V A n := fun s => if extDeg s = q+1 then g s else 0
  have hu : isHomog (q+1) u := by intro s hs; simp [u,hs]
  refine ⟨u,hu,?_⟩
  funext s
  by_cases hs : extDeg s = q
  · rw [← e s hs]
    apply Finset.sum_congr rfl
    intro i _
    split
    next hi => simp [u, up s i hi, hs]
    · rfl
  · rw [h s hs, shift x u _ hu s (by omega)]

theorem idealD (x : Fin n → A) (a : A) :
    (∃ f, isHomog 1 f ∧ koszulDiff x f = scalarElem a) ↔ inIdeal x a := by
  constructor
  · rintro ⟨f,_,h⟩
    refine ⟨fun i => f (singletonMask i), ?_⟩
    simpa [atE, scalarElem] using (congrFun h emptyMask).symm
  · rintro ⟨c,hc⟩
    let g : V A n := fun s => ∑ i, if s i then c i else 0
    apply proj x 0 _ g
    · intro s hs
      simp [scalarElem, show s ≠ emptyMask by rintro rfl; exact hs de]
    · intro s hs
      have e : s = emptyMask := by by_contra he; exact pos he hs
      subst s
      simp [atE, scalarElem, g, singletonMask, hc]

theorem lattice {r : ℕ} (Q : (Fin n → ℤ) → (Fin r → ℤ)) (t : Fin r → A)
    (add : ∀ v w, Q (v+w) = Q v + Q w)
    (mul : ∀ (c : ℤ) v, Q (fun j => c * v j) = fun a => c * Q v a)
    (v : Fin n → ℤ) : inIdeal (transgressionImages Q t) (evalChar t (Q v)) := by
  let L := AddMonoidHom.mk' Q add
  have rep : v = ∑ j : Fin n, fun i => v j * charBasis j i := by
    funext i
    simp [Finset.sum_apply, charBasis]
  have dec : Q v = ∑ j : Fin n, fun a => v j * Q (charBasis j) a := by
    change L v = _
    conv_lhs => rw [rep, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact mul _ _
  refine ⟨fun i => (v i : A), ?_⟩
  rw [dec]
  simp only [evalChar, Finset.sum_apply, Int.cast_sum, Int.cast_mul, Finset.sum_mul,
    transgressionImages, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

end OMA.Aux_mo_309387

open OMA.Aux_mo_309387 OMA.S_mo_309387

theorem OMA.solution : type_of% @OMA.S_mo_309387.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A inst m r k Q I t ha hm hk
    refine ⟨genD _, scalarD _, ?_, fun j => (hk _).mpr ⟨_,rfl⟩⟩
    intro χ hχ
    obtain ⟨v,rfl⟩ := (hk χ).mp hχ
    exact lattice Q t ha hm v
  · intro A inst m x f
    refine ⟨?_, ?_, dd x f⟩
    · intro h
      funext s
      exact shift x f 0 h s (by omega)
    · intro q h s hs
      exact shift x f _ h s (by omega)
  · intro A inst m x
    exact ⟨leib x, uniq x⟩
  · intro A inst m x a
    exact idealD x a
  · intro A inst m x hr q f hom cyc
    have he : inIdeal x (f emptyMask) := by
      refine ⟨fun _ => 0, ?_⟩
      rw [hom _ (by rw [de]; omega)]
      simp
    obtain ⟨g,hg⟩ := exactD x hr f cyc he
    exact proj x _ f g hom (fun s _ => congrFun hg s)
