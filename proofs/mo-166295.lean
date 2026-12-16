import OMAStatements.S_mo_166295
import Mathlib

-- Problem: mo-166295
-- Upstream: https://mathoverflow.net/questions/166295
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_166295
open OMA.S_mo_166295 InCoinvSubgroup
variable {G : GroupData} {g : Nat} {b : Bool}

lemma foldShift {α : Type} (f : Int → α → Int)
    (h : ∀ a b t, f (a+b) t = a + f b t) (l : List α) (a : Int) :
    l.foldl f a = a + l.foldl f 0 := by
  simpa using List.foldl_hom (a + ·) (g₁ := f) (g₂ := f) (l := l) (init := 0) (h a)

lemma ec (c : Int) (r s : G.Carrier) (i k : Fin g) (x : FreePi2 G g) :
    evalCoord ((c,r,i)::x) s k =
    (letI := G.decEq; if r = s ∧ i = k then c else 0) + evalCoord x s k := by
  let := G.decEq
  unfold evalCoord
  simp only [List.foldl_cons, Int.zero_add]
  apply foldShift
  intros
  split <;> omega

lemma ac (c : Int) (r : G.Carrier) (i : Fin g) (x : FreePi2 G g) :
    totalAug ((c,r,i)::x) = c + totalAug x := by
  unfold totalAug
  simp only [List.foldl_cons, Int.zero_add]
  apply foldShift
  intros
  omega

lemma en (s : G.Carrier) (k : Fin g) : evalCoord (G := G) [] s k = 0 := rfl
lemma an : totalAug (G := G) (g := g) [] = 0 := rfl

lemma ea (x y : FreePi2 G g) (s : G.Carrier) (k : Fin g) :
    evalCoord (x ++ y) s k = evalCoord x s k + evalCoord y s k := by
  induction x with
  | nil => simp [en]
  | cons t x ih => obtain ⟨c,r,i⟩ := t; simp only [List.cons_append, ec, ih, Int.add_assoc]

lemma aa (x y : FreePi2 G g) :
    totalAug (x ++ y) = totalAug x + totalAug y := by
  induction x with
  | nil => simp [an]
  | cons t x ih => obtain ⟨c,r,i⟩ := t; simp only [List.cons_append, ac, ih, Int.add_assoc]

lemma negCoordinate (x : FreePi2 G g) (s : G.Carrier) (k : Fin g) :
    evalCoord (freeNeg x) s k = -evalCoord x s k := by
  induction x with
  | nil => simp [freeNeg, en]
  | cons t x ih =>
    obtain ⟨c,r,i⟩ := t
    simp only [freeNeg, List.map_cons, ec] at ih ⊢
    rw [ih]
    split <;> omega

lemma am (x : FreePi2 G g) : totalAug (freeNeg x) = -totalAug x := by
  induction x with
  | nil => simp [freeNeg, an]
  | cons t x ih =>
    obtain ⟨c,r,i⟩ := t
    simp only [freeNeg, List.map_cons, ac] at ih ⊢
    omega

variable {α : Type}

def tot (l : List α) (f : α → Int) := (l.map f).sum

lemma plus (l : List α) (f h : α → Int) :
    tot l (fun a => f a + h a) = tot l f + tot l h := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [tot, List.map_cons, List.sum_cons] at ih ⊢
    omega

lemma constantSum (l : List α) (c : Int) :
    tot l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [tot]
  | cons a l ih =>
    simp only [tot, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, List.length_cons, Int.natCast_succ, Int.add_mul, Int.one_mul, Int.add_comm]

lemma spike [DecidableEq α] (l : List α) (hl : l.Nodup) (a : α) (c : Int) :
    tot l (fun t => if a = t then c else 0) = if a ∈ l then c else 0 := by
  induction l with
  | nil => simp [tot]
  | cons t l ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hl
    specialize ih hd
    simp only [tot, List.map_cons, List.sum_cons, List.mem_cons] at ih ⊢
    rw [ih]
    by_cases h : a = t
    · subst a; simp [hn]
    · simp [h]

lemma cover [DecidableEq α] (l : List α) :
    ∃ s : List α, s.Nodup ∧ ∀ a ∈ l, a ∈ s := by
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons a l ih =>
    obtain ⟨s,hs,h⟩ := ih
    by_cases ha : a ∈ s
    · refine ⟨s,hs,?_⟩
      simp only [List.mem_cons]
      rintro t (rfl|ht)
      · exact ha
      · exact h t ht
    · refine ⟨a::s,List.nodup_cons.mpr ⟨ha,hs⟩,?_⟩
      simp only [List.mem_cons]
      exact fun t ht => ht.imp_right (h t)

lemma augSum (x : FreePi2 G g) (s : List G.Carrier) (hs : s.Nodup)
    (hx : ∀ t ∈ x, t.2.1 ∈ s) :
    totalAug x = tot s (fun r => tot (List.finRange g) (evalCoord x r)) := by
  let := G.decEq
  induction x with
  | nil =>
    simp only [an, show evalCoord (G := G) (g := g) [] = fun _ _ => 0 from rfl,
      constantSum, Int.mul_zero]
  | cons t x ih =>
    obtain ⟨c,r,i⟩ := t
    have hr : r ∈ s := hx _ (.head _)
    rw [ac, ih (fun t ht => hx t (.tail _ ht))]
    have e (u : G.Carrier) : tot (List.finRange g) (evalCoord ((c,r,i)::x) u) =
        (if r = u then c else 0) + tot (List.finRange g) (evalCoord x u) := by
      conv => lhs; arg 2; ext k; rw [ec]
      rw [plus]
      by_cases h : r = u
      · simp only [h, true_and, ↓reduceIte, spike _ (List.nodup_finRange g), List.mem_finRange]
      · simp [h, constantSum]
    simp only [e, plus, spike s hs, if_pos hr]

lemma nullDvd (i : Fin g) (x : FreePi2 G g) (h : Pi2Eq x []) :
    (g : Int) ∣ totalAug x := by
  let := G.decEq
  obtain ⟨s,hs,hm⟩ := cover (x.map fun t => t.2.1)
  rw [augSum x s hs (fun t ht => hm _ (List.mem_map.mpr ⟨t,ht,rfl⟩))]
  have e (r : G.Carrier) : evalCoord x r = fun _ => evalCoord x r i := by
    funext j
    simpa [en] using h r j i
  conv => rhs; arg 2; ext r; rw [e r, constantSum, List.length_finRange]
  clear hs hm
  induction s with
  | nil => exact Int.dvd_zero _
  | cons a s ih => exact Int.dvd_add (Int.dvd_mul_right _ _) ih

def unitAut (G : GroupData) : GroupAut G :=
  ⟨id,id,rfl,fun _ _ => rfl,fun _ => rfl,fun _ => rfl⟩

def unitPerm (g : Nat) : FinPerm g :=
  ⟨id,id,fun _ => rfl,fun _ => rfl⟩

lemma autEq (p : GroupAut G) (r s : G.Carrier) :
    p.toFun r = s ↔ r = p.invFun s :=
  ⟨fun h => h ▸ (p.left_inv r).symm, fun h => h ▸ p.right_inv s⟩

lemma permCoord (x : FreePi2 G g) (p : GroupAut G) (q : FinPerm g)
    (s : G.Carrier) (k : Fin g) :
    evalCoord (permAct q p x) s k = evalCoord x (p.invFun s) (q.invFun k) := by
  have eq (i : Fin g) : q.toFun i = k ↔ i = q.invFun k :=
    ⟨fun h => h ▸ (q.left_inv i).symm, fun h => h ▸ q.right_inv k⟩
  let := G.decEq
  induction x with
  | nil => rfl
  | cons t x ih =>
    obtain ⟨c,r,i⟩ := t
    simp only [permAct, List.map_cons, ec] at ih ⊢
    rw [ih]; simp only [autEq p r s, eq i]

lemma rightInv (r : G.Carrier) : G.mul r (G.inv r) = G.one := by
  calc
    _ = G.mul G.one (G.mul r (G.inv r)) := (G.one_mul _).symm
    _ = G.one := by
      rw [← G.mul_left_inv (G.inv r), G.mul_assoc, ← G.mul_assoc (G.inv r) r,
        G.mul_left_inv r, G.one_mul, G.mul_left_inv]

lemma shiftEq (p : GroupAut G) (r a s : G.Carrier) :
    G.mul (p.toFun r) a = s ↔ r = p.invFun (G.mul s (G.inv a)) := by
  rw [← autEq]
  constructor
  · intro h
    rw [← h, G.mul_assoc, rightInv, G.mul_one]
  · intro h
    rw [h, G.mul_assoc, G.mul_left_inv, G.mul_one]

lemma slideCoord (x : FreePi2 G g) (p : GroupAut G) (a s : G.Carrier)
    (i j k : Fin g) (h : i ≠ j) :
    evalCoord (slideAct i j a p x) s k =
      if k = i then
        evalCoord x (p.invFun (G.mul s (G.inv a))) i -
        evalCoord x (p.invFun (G.mul s (G.inv a))) j + evalCoord x (p.invFun s) j
      else evalCoord x (p.invFun s) k := by
  let := G.decEq
  induction x with
  | nil => simp [slideAct, en]
  | cons t x ih =>
    obtain ⟨c,r,l⟩ := t
    simp only [slideAct, List.flatMap_cons] at ih ⊢
    by_cases hl : l = i
    · subst l
      simp only [↓reduceIte, List.cons_append, List.nil_append, ec, ih]
      by_cases hk : k = i
      · subst k; simp [h, shiftEq p r a s]; omega
      · simp [hk, Ne.symm hk]
    by_cases hj : l = j
    · subst l
      simp only [hl, ↓reduceIte, List.cons_append, List.nil_append, ec, ih]
      by_cases hk : k = i
      · subst k; simp [hl, shiftEq p r a s, autEq p r s]; by_cases hh : r = p.invFun (G.mul s (G.inv a)) <;> simp only [hh, ↓reduceIte] <;> omega
      · simp [hk, Ne.symm hk, autEq p r s]
    simp only [hl, hj, ↓reduceIte, List.cons_append, List.nil_append, ec, ih]
    by_cases hk : k = i
    · subst k; simp [hl]
    · simp [hk, autEq p r s]

lemma revEq (p : GroupAut G) (x : FreePi2 G g) :
    orientRevAct p x = freeNeg (permAct (unitPerm g) p x) := by
  simp [orientRevAct, freeNeg, permAct, List.map_map, Function.comp_def, unitPerm]

lemma permAug (x : FreePi2 G g) (p : GroupAut G) (q : FinPerm g) :
    totalAug (permAct q p x) = totalAug x := by
  induction x with
  | nil => rfl
  | cons t x ih =>
    obtain ⟨c,r,i⟩ := t
    simp only [permAct, List.map_cons, ac] at ih ⊢
    rw [ih]

lemma slideAug (x : FreePi2 G g) (p : GroupAut G) (a : G.Carrier) (i j : Fin g) :
    totalAug (slideAct i j a p x) = totalAug x := by
  induction x with
  | nil => rfl
  | cons t x ih =>
    obtain ⟨c,r,k⟩ := t
    simp only [slideAct, List.flatMap_cons, ac] at ih ⊢
    rw [aa, ih]
    split
    · simp [ac, an]
    · split <;> simp only [ac, an] <;> omega

lemma necessary (i : Fin g) (d : Int) (dg : d ∣ g) (dt : b = true → d ∣ 2)
    (x : FreePi2 G g) (h : InCoinvSubgroup G g b x) : d ∣ totalAug x := by
  induction h with
  | of_pi2_zero x hx => exact Int.dvd_trans dg (nullDvd i x hx)
  | @of_pi2_eq x y he _ ih =>
    have hz : Pi2Eq (freeSub x y) [] := by
      intro r j k
      simp only [freeSub, ea, negCoordinate, en]
      have := he r j k
      omega
    have hh := Int.dvd_trans dg (nullDvd i _ hz)
    rw [freeSub, aa, am] at hh
    have := Int.dvd_sub ih hh
    rwa [show totalAug x - (totalAug x + -totalAug y) = totalAug y by omega] at this
  | of_perm q p a =>
    rw [freeSub, aa, am, permAug, Int.add_right_neg]
    exact Int.dvd_zero _
  | of_slide i j _ r p a =>
    rw [freeSub, aa, am, slideAug, Int.add_right_neg]
    exact Int.dvd_zero _
  | of_summand p a =>
    change d ∣ totalAug (freeSub a (permAct (unitPerm g) p a))
    rw [freeSub, aa, am, permAug, Int.add_right_neg]
    exact Int.dvd_zero _
  | of_orientRev hb p a =>
    rw [freeSub, aa, am, revEq, am, permAug, Int.neg_neg, ← Int.two_mul]
    exact Int.dvd_trans (dt hb) (Int.dvd_mul_right _ _)
  | add _ _ h1 h2 => rw [aa]; exact Int.dvd_add h1 h2
  | neg _ ih => rw [am]; exact Int.dvd_neg.mpr ih

lemma transfer {x y : FreePi2 G g} (hx : InCoinvSubgroup G g b x)
    (h : ∀ r k, evalCoord x r k = evalCoord y r k) : InCoinvSubgroup G g b y := by
  apply of_pi2_eq _ hx
  intro r i j
  rw [h r i, h r j]
  omega

def swap (i j k : Fin g) := if k = i then j else if k = j then i else k

lemma swapTwice (i j k : Fin g) : swap i j (swap i j k) = k := by
  by_cases h : k = i
  · subst k; by_cases he : j = i <;> simp [swap, he]
  by_cases he : k = j
  · subst k; simp [swap,h]
  simp [swap,h,he]

lemma reduceOne (hg : 2 ≤ g) (z i : Fin g) (r : G.Carrier) (c : Int) :
    CoinvEq G g b [(c,r,i)] (sphereGen G c z) := by
  let j : Fin g := if i.val = 0 then ⟨1,hg⟩ else ⟨0,by omega⟩
  have hn : i ≠ j := by
    apply Fin.ne_of_val_ne
    unfold j
    split <;> simp <;> omega
  let q : FinPerm g := ⟨swap i z,swap i z,swapTwice i z,swapTwice i z⟩
  have hs := of_slide (G := G) (allowRev := b) i j hn r (unitAut G) (sphereGen G c i)
  have hp := of_perm (G := G) (allowRev := b) q (unitAut G) (sphereGen G c i)
  have es : slideAct i j r (unitAut G) (sphereGen G c i) = [(c,r,i)] := by
    simp [slideAct, sphereGen, unitAut, G.one_mul]
  have ep : permAct q (unitAut G) (sphereGen G c i) = sphereGen G c z := by
    simp [permAct, sphereGen, q, unitAut, swap]
  rw [es] at hs
  rw [ep] at hp
  apply transfer (add (neg hs) hp)
  intro s k
  simp only [freeSub, ea, negCoordinate]
  omega

lemma normalize (hg : 2 ≤ g) (z : Fin g) (x : FreePi2 G g) :
    CoinvEq G g b x (sphereGen G (totalAug x) z) := by
  induction x with
  | nil =>
    apply of_pi2_zero
    intro r i j
    simp [freeSub, sphereGen, negCoordinate, ec, en, an]
  | cons t x ih =>
    obtain ⟨c,r,i⟩ := t
    apply transfer (add (reduceOne (b := b) hg z i r c) ih)
    intro s k
    simp only [freeSub, ea, negCoordinate, sphereGen, ec, en, ac]
    by_cases h : G.one = s ∧ z = k <;> simp only [h, true_and, ↓reduceIte] <;> omega

lemma sameAug (hg : 2 ≤ g) (z : Fin g) {x y : FreePi2 G g}
    (hy : InCoinvSubgroup G g b y) (h : totalAug x = totalAug y) :
    InCoinvSubgroup G g b x := by
  apply transfer (add (normalize hg z x) (add hy (neg (normalize hg z y))))
  intro r k
  simp only [freeSub, ea, negCoordinate, h]
  omega

def row (G : GroupData) (c : Int) (l : List (Fin g)) : FreePi2 G g :=
  l.map fun i => (c,G.one,i)

lemma rowAug (c : Int) (l : List (Fin g)) :
    totalAug (row G c l) = l.length * c := by
  induction l with
  | nil => simp [row, an]
  | cons i l ih =>
    change totalAug ((c,G.one,i)::row G c l) = _
    rw [ac, ih, List.length_cons, Int.natCast_succ, Int.add_mul, Int.one_mul, Int.add_comm]

lemma rowEval (c : Int) (l : List (Fin g)) (r : G.Carrier) (k : Fin g) :
    evalCoord (row G c l) r k =
      tot l (fun i => if k = i then (let := G.decEq; if G.one = r then c else 0) else 0) := by
  let := G.decEq
  induction l with
  | nil => rfl
  | cons i l ih =>
    change evalCoord ((c,G.one,i)::row G c l) r k = _
    rw [ec, ih]
    by_cases h : i = k
    · subst i; simp [tot]
    · simp [tot,h,Ne.symm h]

lemma rowMem (c : Int) : InCoinvSubgroup G g b (row G c (List.finRange g)) := by
  apply of_pi2_zero
  intro r i j
  simp only [rowEval, spike _ (List.nodup_finRange g), List.mem_finRange, ↓reduceIte, en]

lemma evenMem (hg : 2 ≤ g) (z : Fin g) (x : FreePi2 G g) (h : 2 ∣ totalAug x) :
    InCoinvSubgroup G g true x := by
  obtain ⟨c,hc⟩ := h
  apply sameAug hg z (of_orientRev rfl (unitAut G) (sphereGen G c z))
  rw [freeSub, aa, am, revEq, am, permAug, hc]
  simp only [sphereGen, ac, an]
  omega

lemma oddMem (hg : 2 ≤ g) (z : Fin g) (ho : g % 2 = 1) (x : FreePi2 G g) :
    InCoinvSubgroup G g true x := by
  by_cases he : 2 ∣ totalAug x
  · exact evenMem hg z x he
  let y := row G 1 (List.finRange g)
  have hy : totalAug y = g := by unfold y; rw [rowAug, List.length_finRange, Int.mul_one]
  have hh : 2 ∣ totalAug (freeSub x y) := by
    rw [freeSub, aa, am, hy]
    omega
  apply sameAug hg z (add (evenMem hg z _ hh) (rowMem (G := G) (g := g) 1))
  change totalAug x = totalAug (freeSub x y ++ y)
  rw [aa, freeSub, aa, am]
  omega

lemma plusClass (hg : 2 ≤ g) (z : Fin g) (x : FreePi2 G g) :
    InCoinvSubgroup G g false x ↔ (g : Int) ∣ totalAug x := by
  refine ⟨necessary z _ (Int.dvd_refl _) (by simp) x, ?_⟩
  rintro ⟨c,hc⟩
  apply sameAug hg z (rowMem (G := G) (g := g) c)
  rw [rowAug, List.length_finRange, hc]

lemma fullClass (hg : 2 ≤ g) (z : Fin g) (x : FreePi2 G g) :
    InCoinvSubgroup G g true x ↔ (Nat.gcd g 2 : Int) ∣ totalAug x := by
  refine ⟨necessary z _ (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left g 2))
    (fun _ => Int.ofNat_dvd.mpr (Nat.gcd_dvd_right g 2)) x, ?_⟩
  by_cases he : g % 2 = 0
  · rw [Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero he)]
    exact evenMem hg z x
  · exact fun _ => oddMem hg z (by omega) x

lemma testGen (c : Int) (z : Fin g) :
    totalAug (freeSub (sphereGen G c z) []) = c := by
  rw [freeSub, aa, am, sphereGen, ac, an]
  omega

lemma slideDiff (x y : FreePi2 G g) (h : Pi2Eq x y) (i j : Fin g) (hn : i ≠ j)
    (a : G.Carrier) (p : GroupAut G) (s : G.Carrier) (k : Fin g) :
    evalCoord (slideAct i j a p x) s k - evalCoord (slideAct i j a p y) s k =
      evalCoord x (p.invFun s) j - evalCoord y (p.invFun s) j := by
  rw [slideCoord x p a s i j k hn, slideCoord y p a s i j k hn]
  split
  · have := h (p.invFun (G.mul s (G.inv a))) i j
    omega
  · exact h _ _ _

end OMA.Aux_mo_166295

open OMA.S_mo_166295 OMA.Aux_mo_166295

theorem OMA.solution : type_of% @OMA.S_mo_166295.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G g x y h
    have hp (q : FinPerm g) (p : GroupAut G) : Pi2Eq (permAct q p x) (permAct q p y) := by
      intro r i j
      simp only [permCoord]
      exact h _ _ _
    refine ⟨hp, ?_, fun p => hp (unitPerm g) p, ?_⟩
    · intro i j hn a p s k l
      rw [slideDiff x y h i j hn, slideDiff x y h i j hn]
    · intro p r i j
      simp only [revEq, negCoordinate]
      have := hp (unitPerm g) p r i j
      omega
  · intro G g hg z
    refine ⟨plusClass hg z, normalize hg z, ?_⟩
    intro k
    rw [CoinvEq, plusClass hg z, testGen]
  · intro G g hg z
    refine ⟨fullClass hg z, ?_, oddMem hg z⟩
    intro he k
    rw [CoinvEq, fullClass hg z, testGen, Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero he)]
    rfl
  · have h3 := plusClass (G := z3Group) (g := 3) (by decide) ⟨0,by decide⟩
    have h4 := plusClass (G := z3Group) (g := 4) (by decide) ⟨0,by decide⟩
    have f3 := fullClass (G := z3Group) (g := 3) (by decide) ⟨0,by decide⟩
    have f4 := fullClass (G := z3Group) (g := 4) (by decide) ⟨0,by decide⟩
    simp only [CoinvEq, h3, h4, f3, f4, testGen]
    decide
