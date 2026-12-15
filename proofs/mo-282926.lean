import OMAStatements.S_mo_282926
import Mathlib

-- Problem: mo-282926
-- Upstream: https://mathoverflow.net/questions/282926
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_282926
open S_mo_282926
variable {G : Type} {M : GroupData G} {S H : G → Prop} {x y z : G} {p : List G} {n m : ℕ}

abbrev grp (D : GroupData G) : Group G where
  one := D.one
  mul := D.mul
  inv := D.inv
  mul_assoc := D.mul_assoc
  one_mul := D.one_mul
  mul_one := D.mul_one
  inv_mul_cancel := D.inv_mul_cancel

lemma single (M : GroupData G) (S : G → Prop) (x : G) : PathBetween G M S x x [x] :=
  ⟨by simp [IsPath], rfl, rfl⟩

lemma prepend (e : S (M.mul (M.inv x) y)) (h : PathBetween G M S y z p) :
    PathBetween G M S x z (x :: p) := by
  obtain ⟨a,b,c⟩ := h
  cases p with
  | nil => simp at b
  | cons u l =>
    simp at b
    subst u
    exact ⟨by rw [IsPath]; exact ⟨e,a⟩, rfl, by simpa using c⟩

lemma walk (x y : G) (p : List G) (h : PathBetween G M S x y p) {P : ∀ a b l, PathBetween G M S a b l → Prop}
    (base : ∀ a, P a a [a] (single M S a))
    (step : ∀ a b c l (e : S (M.mul (M.inv a) b)) (t : PathBetween G M S b c l),
      P b c l t → P a c (a :: l) (prepend e t)) : P x y p h := by
  induction p generalizing x with
  | nil => simp [PathBetween] at h
  | cons u l ih =>
    obtain ⟨a,b,c⟩ := h
    simp at b
    subst u
    cases l with
    | nil =>
      simp at c
      subst y
      apply base
    | cons v l =>
      rw [IsPath] at a
      have t : PathBetween G M S v y (v :: l) := ⟨a.2,rfl,by simpa using c⟩
      exact step _ _ _ _ a.1 t (ih _ t)

lemma reflD (M : GroupData G) (S : G → Prop) (x : G) (n : ℕ) : DistLe G M S x x n :=
  ⟨_,single M S x,Nat.zero_le _⟩

lemma monoD (h : DistLe G M S x y n) (le : n ≤ m) : DistLe G M S x y m :=
  h.imp fun _ a => ⟨a.1,a.2.trans le⟩

lemma stepD (e : S (M.mul (M.inv x) y)) (h : DistLe G M S y z n) :
    DistLe G M S x z (n+1) := by
  obtain ⟨l,a,b⟩ := h
  exact ⟨_,prepend e a,by simp; omega⟩

lemma len (h : PathBetween G M S x y p) : 0 < p.length := by
  cases p with
  | nil => simp [PathBetween] at h
  | cons => simp

lemma transD (h : DistLe G M S x y n) (k : DistLe G M S y z m) :
    DistLe G M S x z (n+m) := by
  obtain ⟨l,a,b⟩ := h
  induction x,y,l,a using walk generalizing n with
  | base => exact monoD k (by omega)
  | step u v w l e t ih =>
    have := len t
    simp at b
    exact monoD (stepD e (ih k (n := l.length-1) le_rfl)) (by omega)

lemma shift (g : G) (h : PathBetween G M S x y p) :
    PathBetween G M S (M.mul g x) (M.mul g y) (p.map (M.mul g)) := by
  induction x,y,p,h using walk with
  | base => apply single
  | step a b c l e _ ih =>
    apply prepend _ ih
    let _ := grp M
    change S ((g*a)⁻¹ * (g*b))
    rw [show (g*a)⁻¹ * (g*b) = a⁻¹*b by group]
    exact e

lemma shiftD (g : G) (h : DistLe G M S x y n) :
    DistLe G M S (M.mul g x) (M.mul g y) n := by
  obtain ⟨l,a,b⟩ := h
  exact ⟨_,shift g a,by simpa using b⟩

lemma revD (sym : ∀ s, S s → S (M.inv s)) (h : DistLe G M S x y n) :
    DistLe G M S y x n := by
  obtain ⟨l,a,b⟩ := h
  induction x,y,l,a using walk generalizing n with
  | base => apply reflD
  | step u v w l e t ih =>
    let _ := grp M
    have r : S (v⁻¹*u) := by
      rw [show v⁻¹*u = (u⁻¹*v)⁻¹ by group]
      exact sym _ e
    simp at b
    have := len t
    exact monoD (transD (ih (n := l.length-1) le_rfl)
      (stepD r (reflD M S u 0))) (by omega)


lemma project (sym : ∀ s, S s → S (M.inv s)) (sub : IsSubgroup G M H)
    (k : ℕ) (h : PathBetween G M S x y p)
    (near : ∀ v ∈ p, ∃ a, H a ∧ DistLe G M S v a k)
    (endH : H y) (start : H x) :
    DistLe G M (fun a => H a ∧ DistLe G M S M.one a (2*k+1)) x y (p.length-1) := by
  classical
  have aux : ∀ v, ∃ a, (H v → a = v) ∧
      ((∃ b, H b ∧ DistLe G M S v b k) → H a ∧ DistLe G M S v a k) := by
    intro v
    by_cases hv : H v
    · exact ⟨v,fun _ => rfl,fun _ => ⟨hv,reflD ..⟩⟩
    by_cases e : ∃ b, H b ∧ DistLe G M S v b k
    · exact ⟨_,fun h' => (hv h').elim,fun _ => e.choose_spec⟩
    exact ⟨v,fun _ => rfl,fun h' => (e h').elim⟩
  choose f fix good using aux
  rw [← fix x start, ← fix y endH]
  clear start endH
  induction x,y,p,h using walk with
  | base => apply reflD
  | step a b c l e t ih =>
    have hb : b ∈ l := List.mem_of_mem_head? (by rw [t.2.1]; simp)
    obtain ⟨ha,da⟩ := good a (near a (by simp))
    obtain ⟨hb',db⟩ := good b (near b (by simp [hb]))
    have d := shiftD (M.inv (f a)) (transD (revD sym da) (stepD e db))
    rw [M.inv_mul_cancel] at d
    have := len t
    simp only [List.length_cons, Nat.add_sub_cancel]
    exact monoD (stepD ⟨sub.2.1 _ _ (sub.2.2 _ ha) hb',monoD d (by omega)⟩
      (ih fun v hv => near v (by simp [hv]))) (by omega)

lemma expandD (k : ℕ) (h : DistLe G M (fun a => H a ∧ DistLe G M S M.one a k) x y m) :
    DistLe G M S x y (k*m) := by
  obtain ⟨l,a,b⟩ := h
  induction x,y,l,a using walk generalizing m with
  | base => apply reflD
  | step u v w l e t ih =>
    have d := shiftD u e.2
    rw [M.mul_one, ← M.mul_assoc, M.mul_inv_cancel, M.one_mul] at d
    have := len t
    simp at b
    apply monoD (transD d (ih (m := l.length-1) le_rfl))
    rw [add_comm, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)

lemma coset (k : ℕ) (qc : IsQuasiconvex G M S H k) (g : G) :
    IsQuasiconvex G M S (fun a => H (M.mul (M.inv g) a)) k := by
  intro a b l ha hb h v hv
  have t := shift (M.inv g) h.1
  obtain ⟨u,hu,d⟩ := qc _ _ _ ha hb ⟨t,by
    intro q hq
    have r := shift g hq
    rw [← M.mul_assoc,M.mul_inv_cancel,M.one_mul,← M.mul_assoc,M.mul_inv_cancel,M.one_mul] at r
    simpa using h.2 _ r⟩ _ (List.mem_map_of_mem hv)
  refine ⟨M.mul g u,?_,?_⟩
  · dsimp only; rwa [← M.mul_assoc,M.inv_mul_cancel,M.one_mul]
  have r := shiftD g d
  rwa [← M.mul_assoc,M.mul_inv_cancel,M.one_mul] at r


abbrev W := List Letter
abbrev R (l : W) := isReduced l = true
variable {i j : Letter} {l u v : W}

lemma ii (c : Letter) : invLetter (invLetter c) = c := by cases c <;> rfl
lemma flipI : i = invLetter j ↔ j = invLetter i := by
  constructor <;> intro h <;> rw [h,ii]

lemma red (i j : Letter) (l : W) : R (i::j::l) ↔ i ≠ invLetter j ∧ R (j::l) := by
  simp [R,isReduced]
lemma tailR (h : R (i::l)) : R l := by
  cases l with
  | nil => rfl
  | cons => exact ((red ..).mp h).2
lemma keep (h : R (i::l)) : consRed i l = i::l := by
  cases l with
  | nil => rfl
  | cons => simp [consRed,((red ..).mp h).1]
lemma cr (i : Letter) (h : R l) : R (consRed i l) := by
  cases l with
  | nil => rfl
  | cons j l =>
    by_cases e : i = invLetter j
    · simpa [consRed,e] using tailR h
    simp [consRed,e,red]; exact h
lemma cancel (i : Letter) (h : R l) : consRed (invLetter i) (consRed i l) = l := by
  cases l with
  | nil => simp [consRed]
  | cons j l =>
    by_cases e : i = invLetter j
    · rw [e,show consRed (invLetter j) (j::l) = l by simp [consRed],ii,keep h]
    simp [consRed,e]
lemma mr (l : W) (h : R v) : R (mulWord l v) := by
  induction l with
  | nil => exact h
  | cons i _ ih => exact cr i ih
lemma unitR (h : R l) : mulWord l [] = l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [mulWord,ih (tailR h),keep h]
lemma act (i : Letter) (u : W) (h : R v) :
    mulWord (consRed i u) v = consRed i (mulWord u v) := by
  cases u with
  | nil => rfl
  | cons j l =>
    by_cases e : i = invLetter j
    · rw [e,show consRed (invLetter j) (j::l) = l by simp [consRed], mulWord]
      exact (cancel j (mr l h)).symm
    simp [consRed,e,mulWord]
lemma assocW (l u : W) (h : R v) :
    mulWord (mulWord l u) v = mulWord l (mulWord u v) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [mulWord,act _ _ h,ih,mulWord]
lemma ir (l : W) : R (invWord l) := by
  cases l with
  | nil => rfl
  | cons i l => exact mr _ (show R [invLetter i] from rfl)
lemma leftW (h : R l) : mulWord (invWord l) l = [] := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [invWord,assocW _ _ h,show mulWord [invLetter i] (i::l) = l by simp [mulWord,consRed]]
    exact ih (tailR h)
lemma rightW (l : W) : mulWord l (invWord l) = [] := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [invWord,mulWord,← assocW _ _ (show R [invLetter i] from rfl),ih]
    simp [mulWord,consRed,ii]

def D : GroupData F2 where
  one := ⟨[],rfl⟩
  mul x y := ⟨_,mr x.val y.property⟩
  inv x := ⟨_,ir x.val⟩
  mul_assoc _ _ z := Subtype.ext (assocW _ _ z.property)
  one_mul _ := rfl
  mul_one x := Subtype.ext (unitR x.property)
  inv_mul_cancel x := Subtype.ext (leftW x.property)
  mul_inv_cancel x := Subtype.ext (rightW x.val)


def d (l u : W) := (mulWord (invWord l) u).length
lemma dsame (_hl : R (i::l)) (hu : R (i::u)) : d (i::l) (i::u) = d l u := by
  unfold d
  rw [invWord,assocW _ _ hu,show mulWord [invLetter i] (i::u) = u by simp [mulWord,consRed]]
lemma diff (hl : R (i::l)) (hu : R u) (ne : u.head? ≠ some i) :
    d (i::l) u = (i::l).length + u.length := by
  induction l generalizing i u with
  | nil =>
    have e : consRed (invLetter i) u = invLetter i :: u := by
      cases u with
      | nil => rfl
      | cons j l =>
        simp at ne
        simp [consRed,show invLetter i ≠ invLetter j from fun h =>
          ne (by simpa [ii] using congrArg invLetter h.symm)]
    change (consRed (invLetter i) u).length = _
    rw [e]; simp [add_comm]
  | cons j l ih =>
    have e : R (invLetter i::u) := by
      cases u with
      | nil => rfl
      | cons k t =>
        simp at ne
        exact (red ..).mpr ⟨fun h => ne (by simpa [ii] using congrArg invLetter h.symm),hu⟩
    unfold d
    rw [invWord,assocW _ _ hu,show mulWord [invLetter i] u = invLetter i::u from keep e]
    have r := ih (tailR hl) e (by simp; exact fun h => ((red ..).mp hl).1 (by rw [← h,ii]))
    unfold d at r
    rw [r]; simp; omega

lemma bound (hl : R l) (hu : R u) : d l u ≤ l.length + u.length := by
  induction l generalizing u with
  | nil => simp [d,invWord,mulWord]
  | cons i l ih =>
    by_cases h : u.head? = some i
    · obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp h
      rw [dsame hl hu]
      have := ih (tailR hl) (tailR hu)
      simp; omega
    exact (diff hl hu h).le

lemma three (hl : R l) (hu : R u) (hv : R v) :
    d l u + v.length ≤ max (d l v + u.length) (l.length + d u v) := by
  induction v generalizing l u with
  | nil =>
    have e : d l [] = l.length := by
      cases l with
      | nil => rfl
      | cons => exact (diff hl rfl (by simp)).trans (Nat.add_zero _)
    rw [e]
    exact le_max_of_le_left (bound hl hu)
  | cons i v ih =>
    have splitH : ∀ t : W, R t → (∃ w, t = i::w) ∨ d t (i::v) = t.length + (i::v).length := by
      rintro (_|⟨j,t⟩) ht
      · right; simp [d,invWord,mulWord]
      by_cases h : i = j
      · exact .inl ⟨t,by rw [h]⟩
      exact .inr (diff ht hv (by simp [h]))
    have := bound hl hu
    rcases splitH l hl with ⟨s,rfl⟩|e
    · rcases splitH u hu with ⟨t,rfl⟩|e
      · rw [dsame hl hu,dsame hl hv,dsame hu hv]
        have := ih (tailR hl) (tailR hu) (tailR hv)
        simp only [List.length_cons]; omega
      omega
    omega

local instance : Group F2 := grp D
lemma dd (x y : F2) : f2Dist x y = (x⁻¹*y).val.length := rfl
lemma four (x y z w : F2) :
    f2Dist x y + f2Dist z w ≤ max (f2Dist x z + f2Dist y w) (f2Dist x w + f2Dist y z) := by
  have invlen (t : F2) : (t⁻¹).val.length = t.val.length := by
    obtain ⟨_|⟨i,l⟩,h⟩ := t
    · rfl
    change (invWord (i::l)).length = _
    rw [← unitR (ir _)]
    exact diff h (show R [] from rfl) (by simp)
  have e (t : F2) : (w⁻¹*t).val.length = f2Dist t w := by
    rw [← invlen, mul_inv_rev, inv_inv,dd]
  have r := three (w⁻¹*x).property (w⁻¹*y).property (w⁻¹*z).property
  change f2Dist (w⁻¹*x) (w⁻¹*y) + (w⁻¹*z).val.length ≤
    max (f2Dist (w⁻¹*x) (w⁻¹*z) + (w⁻¹*y).val.length)
      ((w⁻¹*x).val.length + f2Dist (w⁻¹*y) (w⁻¹*z)) at r
  simp only [e,dd,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at r
  exact r


lemma mwlen (l u : W) : (mulWord l u).length ≤ l.length + u.length := by
  induction l with
  | nil => simp [mulWord]
  | cons i l ih =>
    rw [mulWord,List.length_cons]
    generalize mulWord l u = w at *
    cases w with
    | nil => simp [consRed]; omega
    | cons j w =>
      simp only [consRed,List.length_cons] at *; split <;> try simp
      all_goals omega

lemma lower {p : List F2} {x y : F2} (h : PathBetween F2 D f2Gen x y p) :
    f2Dist x y ≤ p.length-1 := by
  induction x,y,p,h using walk with
  | base => rw [dd,inv_mul_cancel]; exact le_rfl
  | step s t r l e h ih =>
    have g : (s⁻¹*t).val.length = 1 := by
      change f2Gen (s⁻¹*t) at e
      rcases e with e|e|e|e <;> rw [e] <;> rfl
    have q : ((s⁻¹*t)*(t⁻¹*r)).val.length ≤ (s⁻¹*t).val.length + f2Dist t r :=
      mwlen _ _
    rw [mul_assoc,mul_inv_cancel_left,g] at q
    have := len h
    rw [dd]; simp only [List.length_cons]; omega

def letter (i : Letter) : F2 := ⟨[i],rfl⟩
lemma upper (x : F2) : DistLe F2 D f2Gen 1 x x.val.length := by
  obtain ⟨l,h⟩ := x
  induction l with
  | nil => apply reflD
  | cons i l ih =>
    let t : F2 := ⟨l,tailR h⟩
    have r : DistLe F2 D f2Gen (letter i * 1) (letter i * t) l.length :=
      shiftD (letter i) (ih (tailR h))
    rw [mul_one,show letter i * t = ⟨i::l,h⟩ from Subtype.ext (keep h)] at r
    apply stepD _ r
    change f2Gen ((1 : F2)⁻¹ * letter i)
    rw [inv_one,one_mul]
    cases i <;> simp [f2Gen,letter]

lemma metric (x y : F2) (n : ℕ) : DistLe F2 D f2Gen x y n ↔ f2Dist x y ≤ n := by
  constructor
  · rintro ⟨l,h,b⟩
    exact (lower h).trans b
  intro h
  have r : DistLe F2 D f2Gen (x*1) (x*(x⁻¹*y)) n := shiftD x (monoD (upper _) h)
  rwa [mul_one,mul_inv_cancel_left] at r

def A (l : W) := ∀ i ∈ l, i = .a ∨ i = .aInv
lemma ac (i : Letter) (l : W) : A (i::l) ↔ (i = .a ∨ i = .aInv) ∧ A l := by
  simp [A]
lemma am (hl : A l) (hu : A u) : A (mulWord l u) := by
  induction l with
  | nil => exact hu
  | cons i l ih =>
    obtain ⟨hi,t⟩ := (ac ..).mp hl
    have q := ih t
    rw [mulWord]
    generalize mulWord l u = w at *
    cases w with
    | nil => exact (ac ..).mpr ⟨hi,q⟩
    | cons j w =>
      rw [consRed]; split
      · exact ((ac ..).mp q).2
      exact (ac ..).mpr ⟨hi,q⟩
lemma ai (hl : A l) : A (invWord l) := by
  induction l with
  | nil => exact hl
  | cons i l ih =>
    rw [invWord]
    apply am (ih ((ac ..).mp hl).2)
    rcases ((ac ..).mp hl).1 with rfl|rfl <;> simp [A,invLetter]
lemma subA : IsSubgroup F2 D aSubgroup :=
  ⟨by change A []; simp [A], fun _ _ => am, fun _ => ai⟩

lemma betweenA (hl : R l) (hu : R u) (h : A u) (e : l.length + d l u ≤ u.length) : A l := by
  induction l generalizing u with
  | nil => simp [A]
  | cons i l ih =>
    by_cases q : u.head? = some i
    · obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp q
      rw [dsame hl hu] at e
      simp only [List.length_cons] at e
      obtain ⟨s,r⟩ := (ac ..).mp h
      exact (ac ..).mpr ⟨s,ih (tailR hl) (tailR hu) r (by omega)⟩
    rw [diff hl hu q,List.length_cons] at e
    omega


lemma splitD {v : G} (h : PathBetween G M S x y p) (hv : v ∈ p) :
    ∃ i j, DistLe G M S x v i ∧ DistLe G M S v y j ∧ i+j ≤ p.length-1 := by
  induction x,y,p,h using walk with
  | base =>
    simp at hv
    subst v
    exact ⟨0,0,reflD ..,reflD ..,le_rfl⟩
  | step s t r l e h ih =>
    rcases List.mem_cons.mp hv with rfl|q
    · exact ⟨0,_,reflD ..,⟨_,prepend e h,le_rfl⟩,by simp⟩
    obtain ⟨i,j,f,g,b⟩ := ih q
    have := len h
    exact ⟨_,_,stepD e f,g,by simp; omega⟩

lemma qcA : IsQuasiconvex F2 D f2Gen aSubgroup 0 := by
  intro s t l hs ht h v hv
  obtain ⟨i,j,f,g,b⟩ := splitD h.1 hv
  obtain ⟨q,hq,bq⟩ := (metric s t _).mpr le_rfl
  have minL := h.2 q hq
  have c := (metric _ _ _).mp f
  have k := (metric _ _ _).mp g
  have e : f2Dist (s⁻¹*v) (s⁻¹*t) = f2Dist v t := by
    simp only [dd,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]
  have r : aSubgroup (s⁻¹*v) := by
    apply betweenA (s⁻¹*v).property (s⁻¹*t).property (am (ai hs) ht)
    change f2Dist s v + f2Dist (s⁻¹*v) (s⁻¹*t) ≤ f2Dist s t
    omega
  have z : aSubgroup (s*(s⁻¹*v)) := am hs r
  rw [mul_inv_cancel_left] at z
  exact ⟨v,z,reflD ..⟩

lemma allA (P : F2 → Prop) (h1 : P 1) (ha : P (letter .a)) (hi : P (letter .aInv))
    (hm : ∀ s t, P s → P t → P (s*t)) (x : F2) (hx : aSubgroup x) : P x := by
  obtain ⟨l,h⟩ := x
  change A l at hx
  induction l with
  | nil => exact h1
  | cons i l ih =>
    obtain ⟨r,q⟩ := (ac ..).mp hx
    rw [← show letter i * (⟨l,tailR h⟩ : F2) = ⟨i::l,h⟩ from Subtype.ext (keep h)]
    exact hm _ _ (by rcases r with rfl|rfl <;> assumption) (ih _ q)

lemma commA (x y : F2) (hx : aSubgroup x) (hy : aSubgroup y) : x*y = y*x := by
  have c : Commute (letter .a) y := by
    apply allA (Commute (letter .a)) (Commute.one_right _) (Commute.refl _) _ _ y hy
    · rfl
    exact fun _ _ => Commute.mul_right
  have r : Commute x y := by
    apply allA (fun t => Commute t y) (Commute.one_left _) c _ _ x hx
    · exact c.inv_left
    exact fun _ _ => Commute.mul_left
  exact r


lemma prefixR (l t : W) (h : R (l ++ t)) : R l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have r := ih (tailR h)
    cases l with
    | nil => rfl
    | cons j l => exact (red ..).mpr ⟨((red ..).mp h).1,r⟩

lemma rightStep (i : Letter) (hl : R l) :
    mulWord l [i] = l ++ [i] ∨ l = mulWord l [i] ++ [invLetter i] := by
  induction l with
  | nil => exact .inl rfl
  | cons j l ih =>
    rw [mulWord]
    rcases ih (tailR hl) with e|e
    · rw [e]
      cases l with
      | nil =>
        by_cases q : j = invLetter i
        · right; simp [consRed,q]
        left; simp [consRed,q]
      | cons k l =>
        left
        simp [consRed,((red ..).mp hl).1]
    right
    have r : R (j::mulWord l [i]) := prefixR _ [invLetter i] (by
      rw [List.cons_append,← e]; exact hl)
    rw [keep r,List.cons_append,← e]

variable (B : Letter → Bool)
def mark (x : F2) := x.val.find? B
lemma appendMark (i : Letter) (h : l.find? B ≠ none) :
    (l ++ [i]).find? B = l.find? B := by
  induction l with
  | nil => exact (h rfl).elim
  | cons j l ih =>
    cases e : B j with
    | true => simp [e]
    | false => simp only [List.cons_append,List.find?_cons,e] at h ⊢; exact ih h

lemma edgeMark (x y : F2) (e : f2Gen (x⁻¹*y))
    (hx : mark B x ≠ none) (hy : mark B y ≠ none) : mark B x = mark B y := by
  obtain ⟨i,hi⟩ : ∃ i, (x⁻¹*y).val = [i] := by
    rcases e with h|h|h|h <;> exact ⟨_,h⟩
  have eq : y.val = mulWord x.val [i] := by
    rw [← hi]
    change y.val = (x*(x⁻¹*y)).val
    rw [mul_inv_cancel_left]
  rcases rightStep i x.property with q|q
  · unfold mark
    rw [eq,q,appendMark B _ hx]
  unfold mark
  rw [← eq] at q
  rw [q,appendMark B _ hy]

lemma leftMark (symB : ∀ i, B (invLetter i) = B i) (l u : W) (h : l.find? B = none) :
    (mulWord l u).find? B = u.find? B := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases e : B i with
    | true => simp [e] at h
    | false =>
      simp only [List.find?_cons,e] at h
      rw [mulWord,← ih h]
      generalize mulWord l u = w
      cases w with
      | nil => simp [consRed,e]
      | cons j w =>
        rw [consRed]
        split
        · rename_i he
          have q : B j = false := by
            rwa [beq_iff_eq.mp he,symB] at e
          simp [q]
        simp [e]


lemma neqI (i : Letter) : i ≠ invLetter i := by cases i <;> decide
def ray (i : Letter) (n : ℕ) := letter i ^ (n+1)
lemma rayval (i : Letter) (n : ℕ) : (ray i n).val = i :: (letter i ^ n).val := by
  induction n with
  | zero => rw [ray,pow_one,pow_zero]; rfl
  | succ n ih =>
    rw [ray,pow_succ']
    change consRed i (ray i n).val = i :: (ray i n).val
    rw [ih]
    simp [consRed,neqI i]
lemma raymark {i : Letter} (hi : B i = true) (n : ℕ) : mark B (ray i n) = some i := by
  simp [mark,rayval,hi]

variable {U T : F2 → Prop}
lemma distinctRay (sub : IsSubgroup F2 D U) (i : Letter) (hu : ∀ n, ¬ U (ray i n))
    (n m : ℕ) (ne : n ≠ m) : ¬ U (ray i n * (ray i m)⁻¹) := by
  have aux : ∀ s t : ℕ, t < s → ¬ U (ray i s * (ray i t)⁻¹) := by
    intro s t lt
    have e : ray i s = ray i (s-t-1) * ray i t := by
      unfold ray
      rw [← pow_add,show s-t-1+1+(t+1) = s+1 by omega]
    rw [e,mul_inv_cancel_right]
    apply hu
  rcases ne.lt_or_gt with h|h
  · intro r
    have q : U ((ray i n * (ray i m)⁻¹)⁻¹) := sub.2.2 _ r
    rw [mul_inv_rev,inv_inv] at q
    exact aux _ _ h q
  exact aux _ _ h

lemma avoidMark (inc : ∀ t, T t → f2Gen t)
    {x y : F2} {l : List F2} (h : PathBetween F2 D T x y l)
    (avoid : ∀ v ∈ l, mark B v ≠ none) : mark B x = mark B y := by
  induction x,y,l,h using walk with
  | base => rfl
  | step s t r l e h ih =>
    have ht : t ∈ l := List.mem_of_mem_head? (by rw [h.2.1]; simp)
    exact (edgeMark B s t (inc _ e) (avoid _ (by simp)) (avoid _ (by simp [ht]))).trans
      (ih fun v hv => avoid v (by simp [hv]))

lemma ends (symB : ∀ i, B (invLetter i) = B i)
    (sub : IsSubgroup F2 D U) (eq : ∀ x, U x ↔ mark B x = none)
    (inc : ∀ t, T t → f2Gen t) (i : Letter) (hi : B i = true)
    (ti : T (letter i)) (tj : T (letter (invLetter i))) : IsCodimOne F2 D T U := by
  have cut (x : F2) : InCosetSet F2 D U [1] x ↔ U x := by
    simp only [InCosetSet,List.mem_singleton,exists_eq_left]
    change U (x*1⁻¹) ↔ _
    rw [inv_one,mul_one]
  have outside (j : Letter) (hj : B j = true) (n : ℕ) : ¬ U (ray j n) := by
    rw [eq,raymark B hj]; simp
  have out (j : Letter) (hj : B j = true) (n : ℕ) : ¬ InCosetSet F2 D U [1] (ray j n) :=
    fun h => outside j hj n ((cut _).mp h)
  have link (j : Letter) (hj : B j = true) (g : T (letter j)) (n : ℕ) :
      ∃ p, PathBetween F2 D T (ray j n) (ray j (n+1)) p ∧
        ∀ v ∈ p, ¬ InCosetSet F2 D U [1] v := by
    have e : T ((ray j n)⁻¹ * ray j (n+1)) := by
      unfold ray
      rw [pow_succ (letter j) (n+1),inv_mul_cancel_left]
      exact g
    refine ⟨_,prepend e (single D T (ray j (n+1))),?_⟩
    intro v hv
    simp at hv
    rcases hv with rfl|rfl <;> apply out j hj
  have hi' := (symB i).trans hi
  refine ⟨[1],ray i,ray (invLetter i),out i hi,out _ hi',
    distinctRay sub i (outside i hi),distinctRay sub _ (outside _ hi'),
    link i hi ti,link _ hi' tj,?_⟩
  intro x y l hx hy h
  by_contra! avoid
  have r := avoidMark B inc h fun v hv e => avoid v hv ((cut v).mpr ((eq v).mpr e))
  have side (s t : F2) (e : U (s*t⁻¹)) : mark B s = mark B t := by
    have q : mark B ((s*t⁻¹)*t) = mark B t := leftMark B symB _ _ ((eq _).mp e)
    rwa [inv_mul_cancel_right] at q
  rw [side _ _ hx,side _ _ hy,raymark B hi,raymark B hi'] at r
  exact neqI i (Option.some.inj r)


def outsideA : Letter → Bool
  | .a | .aInv => false
  | _ => true

lemma endsA : IsCodimOne F2 D f2Gen aSubgroup := by
  apply ends outsideA (by intro i; cases i <;> rfl) subA _ (fun _ h => h) .b rfl
    (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
  intro x
  have e (i : Letter) : outsideA i = false ↔ i = .a ∨ i = .aInv := by
    cases i <;> decide
  simp [aSubgroup,mark,e]

lemma endsOne : IsCodimOne F2 D aGen (fun x => x = D.one) := by
  have sub : IsSubgroup F2 D (fun x => x = D.one) := by
    refine ⟨rfl,?_,?_⟩
    · rintro _ _ rfl rfl; rfl
    rintro _ rfl; rfl
  apply ends (fun _ => true) (fun _ => rfl) sub _ _ .a rfl (Or.inl rfl) (Or.inr rfl)
  · intro x
    constructor
    · rintro rfl; rfl
    intro h
    apply Subtype.ext
    change x.val = []
    unfold mark at h
    cases e : x.val with
    | nil => rfl
    | cons => simp [e] at h
  · intro t h
    exact h.elim Or.inl (fun g => Or.inr (Or.inl g))

end OMA.Aux_mo_282926

open OMA.Aux_mo_282926 in
theorem OMA.solution : type_of% @OMA.S_mo_282926.main := by
  constructor
  · intro G M S H k sym sub qc T
    refine ⟨?_,fun _ _ h => expandD _ h,coset k qc⟩
    intro x p hx hp
    exact project sym sub k hp.1 (qc _ _ _ sub.1 hx hp) hx sub.1
  exact ⟨D,rfl,fun _ _ => rfl,fun _ => rfl,metric,four,subA,qcA,endsA,commA,endsOne⟩

