import OMAStatements.S_mo_420848
import Mathlib

-- Problem: mo-420848
-- Upstream: https://mathoverflow.net/questions/420848
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_420848
abbrev E (n : ℕ) := Fin n → ℕ × ℕ
def subs : (n : ℕ) → E n → List (E n) :=
  Nat.rec (fun _ => [fun i => Fin.elim0 i])
    (fun _n ih α =>
      (List.range ((α 0).1 + 1)).flatMap fun a =>
        (List.range ((α 0).2 + 1)).flatMap fun b =>
          (ih (fun i => α i.succ)).map fun β =>
            Fin.cases (a, b) β)

variable {n : ℕ}
def u (i : Fin n) (p : ℕ × ℕ) : E n := fun k => if k = i then p else 0

lemma sz (n : ℕ) : subs n 0 = [0] := by
  induction n with
  | zero => change [((fun i : Fin 0 => Fin.elim0 i) : E 0)] = [0]; congr 1; funext i; exact Fin.elim0 i
  | succ n ih =>
    change ((List.range 1).flatMap fun a => (List.range 1).flatMap fun b =>
      (subs n 0).map fun β => Fin.cases (motive := fun _ : Fin (n+1) => ℕ × ℕ) (a,b) β) = _
    rw [ih]
    change [Fin.cases (motive := fun _ : Fin (n+1) => ℕ × ℕ) (0,0) 0] = [0]
    congr 1
    funext k
    cases k using Fin.cases <;> simp

lemma su (i : Fin n) (p : ℕ × ℕ) (hp : p = (1,0) ∨ p = (0,1)) :
    subs n (u i p) = [0, u i p] := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    change ((List.range ((u i p 0).1 + 1)).flatMap fun a =>
      (List.range ((u i p 0).2 + 1)).flatMap fun b =>
        (subs n (fun j => u i p j.succ)).map fun β => Fin.cases (motive := fun _ : Fin (n+1) => ℕ × ℕ) (a,b) β) = _
    cases i using Fin.cases with
    | zero =>
      have t : (fun j : Fin n => u (0 : Fin (n+1)) p j.succ) = 0 := by
        funext j; simp [u]
      rw [t, sz]
      rcases hp with rfl | rfl <;>
        simp [u, List.range_succ] <;> constructor <;> funext k <;>
          cases k using Fin.cases <;> simp [u]
    | succ i =>
      have t : (fun j : Fin n => u i.succ p j.succ) = u i p := by
        funext j; simp [u]
      rw [t, ih i]
      simp [u, List.range_succ, Ne.symm (Fin.succ_ne_zero i)]
      constructor <;> funext k <;> cases k using Fin.cases <;> simp [u, Ne.symm (Fin.succ_ne_zero i)]

variable {K : Type} [AddCommGroup K]
lemma foldSum {ι : Type} (l : List ι) (f : ι → K) (z : K) :
    l.foldl (fun a i => a + f i) z = z + (l.map f).sum := by
  induction l generalizing z <;> simp_all [add_assoc]

lemma foldFin (f : Fin n → K) :
    (List.finRange n).foldl (fun a i => a + f i) 0 = ∑ i, f i := by
  rw [foldSum, zero_add, ← List.sum_toFinset f (List.nodup_finRange n)]
  simp

def diff (a b : E n) : E n := fun i => ((a i).1 - (b i).1, (a i).2 - (b i).2)
def prod (m : K → K → K) (g q : E n → K) (a : E n) :=
  (subs n a).foldl (fun s b => s + m (g b) (q (diff a b))) 0

lemma linear (m : K → K → K) (g q : E n → K) (i : Fin n)
    (p : ℕ × ℕ) (hp : p = (1,0) ∨ p = (0,1)) :
    prod m g q (u i p) = m (g 0) (q (u i p)) + m (g (u i p)) (q 0) := by
  have h (a : E n) : diff a 0 = a := by funext k; simp [diff]
  have t (a : E n) : diff a a = 0 := by funext k; simp [diff]
  simp [prod, su i p hp, h, t]

lemma singleFold {ι : Type} (l : List ι) (x : ι) (hx : x ∈ l) (hn : l.Nodup)
    (f : ι → K) (h : ∀ i ∈ l, i ≠ x → f i = 0) :
    l.foldl (fun s i => s + f i) 0 = f x := by
  classical
  rw [foldSum, zero_add, ← List.sum_toFinset f hn, Finset.sum_eq_single_of_mem x
    (List.mem_toFinset.mpr hx)]
  exact fun i hi => h i (List.mem_toFinset.mp hi)

def pair1 (a b : ℕ) : E 1 := Fin.cases (a,b) (fun i => Fin.elim0 i)
lemma conv1 (f : E 1 → K) (a : E 1) (h : ∀ b ∈ subs 1 a, b ≠ a → f b = 0) :
    (subs 1 a).foldl (fun s b => s + f b) 0 = f a := by
  have eq : subs 1 a = (List.range ((a 0).1 + 1)).flatMap fun i =>
      (List.range ((a 0).2 + 1)).map (pair1 i) := by
    change ((List.range ((a 0).1 + 1)).flatMap fun i =>
      (List.range ((a 0).2 + 1)).flatMap fun j => [pair1 i j]) = _
    simp only [List.map_eq_flatMap]
  apply singleFold _ a _ _ _ h
  · rw [eq]
    apply List.mem_flatMap.mpr
    refine ⟨(a 0).1, by simp, List.mem_map.mpr ⟨(a 0).2, by simp, ?_⟩⟩
    funext k
    rw [Subsingleton.elim k 0]
    simp [pair1]
  · rw [eq, List.nodup_flatMap]
    constructor
    · intro i _
      apply List.Nodup.map _ List.nodup_range
      intro j k e
      simpa [pair1] using congrArg (fun t : E 1 => t 0) e
    · apply List.nodup_range.pairwise_of_forall_ne
      intro i _ j _ hij
      simp only [List.disjoint_left, List.mem_map]
      rintro _ ⟨k, _, rfl⟩ ⟨l, _, e⟩
      exact hij (congrArg (fun t : E 1 => (t 0).1) e.symm)

lemma convDelta (m : K → K → K) 
    (hz : ∀ a, m a 0 = 0) (g q : E 1 → K) (c : K)
    (hq : ∀ a, q a = if a 0 = (0,0) then c else 0) (a : E 1) :
    prod m g q a = m (g a) c := by
  unfold prod
  rw [conv1 _ a]
  · simp [hq, diff]
  · intro b hb hne
    change b ∈ ((List.range ((a 0).1 + 1)).flatMap fun i =>
      (List.range ((a 0).2 + 1)).flatMap fun j => [pair1 i j]) at hb
    simp only [List.mem_flatMap, List.mem_range, List.mem_singleton] at hb
    obtain ⟨i, hi, j, hj, rfl⟩ := hb
    have ne : diff a (pair1 i j) 0 ≠ (0,0) := by
      intro he
      simp [diff, pair1] at he
      apply hne
      funext k
      rw [Subsingleton.elim k 0]
      simp [pair1, Prod.ext_iff]
      omega
    rw [hq, if_neg ne, hz]

abbrev P (K : Type) (n : ℕ) := E n → K
abbrev F (K : Type) (n : ℕ) := (Fin n → P K n) × (Fin n → P K n)
def dx (i : Fin n) (f : P K n) (a : E n) :=
  ((a i).1 + 1) • f (fun k => if k = i then ((a k).1 + 1, (a k).2) else a k)
def dy (i : Fin n) (f : P K n) (a : E n) :=
  ((a i).2 + 1) • f (fun k => if k = i then ((a k).1, (a k).2 + 1) else a k)
def term (m : K → K → K) (gf : P K n × P K n) : F K n :=
  (fun i => prod m gf.1 (dx i gf.2), fun i => prod m gf.1 (dy i gf.2))
def invP (g : P K n) :=
  ∀ σ τ : Fin n → Fin n, ((∀ i, τ (σ i) = i) ∧ (∀ i, σ (τ i) = i)) →
    (fun a : E n => g (fun i => a (σ i))) = g

omit [AddCommGroup K] in
lemma unitInv (g : P K n) (h : invP g) (i j : Fin n) (p : ℕ × ℕ) :
    g (u i p) = g (u j p) := by
  let s := Equiv.swap i j
  have he : (fun k => u j p (s k)) = u i p := by
    funext k
    have e : s k = j ↔ k = i := by
      conv => lhs; rhs; rw [← show s i = j from Equiv.swap_apply_left i j]
      exact s.injective.eq_iff
    simp [u, e]
  rw [← he]
  exact congrFun (h s s ⟨Equiv.swap_apply_self i j, Equiv.swap_apply_self i j⟩) (u j p)

def curl (i j : Fin n) (w : F K n) := w.1 i (u j (0,1)) - w.2 j (u i (1,0))

lemma curlTerm (m : K → K → K) (g f : P K n) (i j : Fin n) :
    curl i j (term m (g,f)) =
      m (g (u j (0,1))) (f (u i (1,0))) - m (g (u i (1,0))) (f (u j (0,1))) := by
  unfold curl term
  dsimp only
  rw [linear _ _ _ _ _ (.inr rfl), linear _ _ _ _ _ (.inl rfl)]
  have ex : dx i f (u j (0,1)) = dy j f (u i (1,0)) := by
    have hx : (u j (0,1) i).1 = 0 := by simp [u]; split <;> rfl
    have hy : (u i (1,0) j).2 = 0 := by simp [u]; split <;> rfl
    unfold dx dy
    rw [hx, hy]
    congr 2
    funext k
    by_cases h : k = i <;> by_cases t : k = j <;> simp [u, h, t] <;> split <;> rfl
  have x : dx i f 0 = f (u i (1,0)) := by simp [dx]; rfl
  have y : dy j f 0 = f (u j (0,1)) := by simp [dy]; rfl
  rw [ex, x, y, add_sub_add_left_eq_sub]

lemma balance (m : K → K → K) (i j : Fin n) (l : List (P K n × P K n))
    (hl : ∀ t ∈ l, invP t.1 ∧ invP t.2) (w : F K n) (hw : curl i j w = curl j j w) :
    let v := l.foldl (fun a t => a + term m t) w
    curl i j v = curl j j v := by
  induction l generalizing w with
  | nil => exact hw
  | cons t l ih =>
    apply ih (fun a ha => hl a (by simp [ha]))
    have ha (k : Fin n) : curl k j (w + term m t) = curl k j w + curl k j (term m t) := by
      simp [curl]; abel
    obtain ⟨hg,hf⟩ := hl t (by simp)
    rw [ha, ha, hw, curlTerm m t.1 t.2, curlTerm m t.1 t.2,
      unitInv _ hg i j, unitInv _ hf i j]

def yc (e : K) (i : Fin n) (a : E n) :=
  if (List.finRange n).all (fun k =>
    if k = i then decide ((a k).1 = 0 ∧ (a k).2 = 1) else decide ((a k).1 = 0 ∧ (a k).2 = 0))
  then e else 0

lemma ycEq (e : K) (i : Fin n) (a : E n) :
    yc e i a = if a = u i (0,1) then e else 0 := by
  unfold yc
  congr 1
  · rw [List.all_eq_true, funext_iff]
    apply propext; apply forall_congr'
    intro k
    by_cases h : k = i <;> simp [h, u, Prod.ext_iff]

def star (e : K) (i : Fin n) : P K n :=
  (List.finRange n).foldl (fun s j => s + (yc e i - yc e j)) 0

lemma starEq (e : K) (i : Fin n) (a : E n) :
    star e i a = n • yc e i a - ∑ j, yc e j a := by
  unfold star
  rw [foldFin (fun j => yc e i - yc e j), Finset.sum_sub_distrib]
  simp [Finset.sum_apply]

lemma starInv (e : K) (s : Equiv.Perm (Fin n)) (i : Fin n) (a : E n) :
    star e i (fun k => a (s k)) = star e (s i) a := by
  have h (j : Fin n) : yc e j (fun k => a (s k)) = yc e (s j) a := by
    rw [ycEq, ycEq]
    have t : (fun k => a (s k)) = u j (0,1) ↔ a = u (s j) (0,1) := by
      rw [funext_iff, funext_iff]
      conv => rhs; rw [s.surjective.forall]
      simp [u]
    simp only [t]
  rw [starEq, starEq, h]
  simp_rw [h]
  rw [Equiv.sum_comp s (fun j => yc e j a)]

lemma starBad (e : K) (hn : n • e ≠ 0) (i j : Fin n) (hij : i ≠ j) :
    curl i j (star e, 0) ≠ curl j j (star e, 0) := by
  have ne : u j (0,1) ≠ u i (0,1) := by
    intro he
    simpa [u, hij, Prod.ext_iff] using congrFun he i
  simp [curl, starEq, ycEq, ne, sub_eq_add_neg, hn]

omit [AddCommGroup K] in
lemma trivialInv (g : P K 1) : invP g := by
  intro s _ _
  funext a
  congr 1
  funext i
  rw [Subsingleton.elim (s i) i]

lemma oneCase (m : K → K → K) (e : K) (hm : ∀ a, m a e = a)
    (hz : ∀ a, m a 0 = 0) (w : F K 1) :
    ∃ l : List (P K 1 × P K 1), (∀ t ∈ l, invP t.1 ∧ invP t.2) ∧
      l.foldl (fun a t => a + term m t) 0 = w := by
  let x : P K 1 := fun a => if a 0 = (1,0) then e else 0
  let y : P K 1 := fun a => if a 0 = (0,1) then e else 0
  refine ⟨[(w.1 0,x),(w.2 0,y)], fun t _ => ⟨trivialInv _, trivialInv _⟩, ?_⟩
  have xx (a : E 1) : dx 0 x a = if a 0 = (0,0) then e else 0 := by
    simp [dx, x, Prod.ext_iff]
    split <;> simp_all
  have yy (a : E 1) : dy 0 y a = if a 0 = (0,0) then e else 0 := by
    simp [dy, y, Prod.ext_iff]
    split <;> simp_all
  have xy (a : E 1) : dx 0 y a = if a 0 = (0,0) then (0 : K) else 0 := by simp [dx,y]
  have yx (a : E 1) : dy 0 x a = if a 0 = (0,0) then (0 : K) else 0 := by simp [dy,x]
  simp only [List.foldl_cons, List.foldl_nil, zero_add]
  apply Prod.ext <;> funext i a <;> rw [Subsingleton.elim i 0]
  · change prod m _ (dx 0 x) a + prod m _ (dx 0 y) a = _
    rw [convDelta m hz _ _ e xx, convDelta m hz _ _ 0 xy, hm, hz, add_zero]
  · change prod m _ (dy 0 x) a + prod m _ (dy 0 y) a = _
    rw [convDelta m hz _ _ 0 yx, convDelta m hz _ _ e yy, hm, hz, zero_add]

end OMA.Aux_mo_420848

open OMA.Aux_mo_420848

theorem OMA.solution : type_of% @OMA.S_mo_420848.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A z e a m ac az ma mc me mz md D DD ev
    let x : D := ⟨Prod.fst, fun _ _ => rfl, fun _ _ => rfl⟩
    let y : D := ⟨Prod.snd, fun _ _ => rfl, fun _ _ => rfl⟩
    refine ⟨fun f => (f.val x, f.val y), fun _ => rfl, ?_⟩
    intro f
    apply Subtype.ext
    funext g
    let b := g.val (e,z)
    let c := g.val (z,e)
    have m1 (s : A) : m s e = s := by rw [mc, me]
    have m0 (s : A) : m s z = z := by rw [mc, mz]
    have za (s : A) : a z s = s := by rw [ac, az]
    have rep (v : A × A) : g.val v = a (m b v.1) (m c v.2) := by
      unfold b c
      rw [mc, mc (g.val (z,e)), ← g.property.2 v.1 (e,z), ← g.property.2 v.2 (z,e),
        ← g.property.1]
      simp only [m1, m0, za, az, Prod.mk.eta]
    have comm (s t r : A) : m s (m t r) = m t (m s r) := by rw [← ma, mc s t, ma]
    let bx : D := ⟨fun v => m b (x.val v), fun v w => md b v.1 w.1,
      fun t v => comm b t v.1⟩
    let cy : D := ⟨fun v => m c (y.val v), fun v w => md c v.2 w.2,
      fun t v => comm c t v.2⟩
    have eq : (fun v => a (bx.val v) (cy.val v)) = g.val := funext fun v => (rep v).symm
    have sum := f.property.1 bx cy (by rw [eq]; exact g.property)
    have ge : (⟨fun v => a (bx.val v) (cy.val v), by rw [eq]; exact g.property⟩ : D) = g := Subtype.ext eq
    rw [ge] at sum
    change g.val (f.val x, f.val y) = f.val g
    have fx : f.val bx = m b (f.val x) := f.property.2 b x bx.property
    have fy : f.val cy = m c (f.val y) := f.property.2 c y cy.property
    rw [rep, sum, fx, fy]
  · intro K z e a m neg aa ac az an me mz ns
    let inst : AddCommGroup K := {
      add := a
      zero := z
      neg := neg
      add_assoc := aa
      add_comm := ac
      add_zero := az
      zero_add := fun x => (ac z x).trans (az x)
      neg_add_cancel := fun x => (ac _ _).trans (an x)
      nsmul := ns
      zsmul := @zsmulRec K ⟨z⟩ ⟨a⟩ ⟨neg⟩ ns
    }
    intro subM poly zp ap sp mp xc yc' ix iy dx' dy' perm act ip form zf af sf inv im
    constructor
    · intro w
      refine ⟨?_, oneCase m e me mz w⟩
      intro s t h
      constructor <;> intro i <;> rw [Subsingleton.elim (t i) i] <;> exact trivialInv _ s t h
    · intro n hn he w
      constructor
      · intro s t h
        refine ⟨?_, fun _ => rfl⟩
        intro i
        funext b
        let r : Equiv.Perm (Fin n) := ⟨s,t,h.1,h.2⟩
        have q := starInv e r (t i) b
        rw [show r (t i) = i from h.2 i] at q
        exact q
      · rintro ⟨l, hl, hw⟩
        let i : Fin n := ⟨0, by omega⟩
        let j : Fin n := ⟨1, by omega⟩
        apply starBad e he i j (by simp [i,j])
        change curl i j w = curl j j w
        rw [← hw]
        exact balance m i j l hl 0 (by simp [curl])
  · rintro M DD N ev ψ φ h hs ⟨y,hy⟩ he
    obtain ⟨d,rfl⟩ := hs y
    obtain ⟨x,rfl⟩ := he d
    exact hy x (h x)
