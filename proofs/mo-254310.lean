import OMAStatements.S_mo_254310
import Mathlib

-- Problem: mo-254310
-- Upstream: https://mathoverflow.net/questions/254310
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_254310
open OMA.S_mo_254310

def comb (s : SimpCone4) (a b c d : ℤ) :=
  vecAdd (vecAdd (vecSmul a s.r0) (vecSmul b s.r1))
    (vecAdd (vecSmul c s.r2) (vecSmul d s.r3))

def Lin (f : Vec4 → ℤ) : Prop :=
  ∀ s a b c d, f (comb s a b c d) =
    a * f s.r0 + b * f s.r1 + c * f s.r2 + d * f s.r3

lemma scale {f} (h : Lin f) (m : ℤ) (v : Vec4) : f (vecSmul m v) = m * f v := by
  simpa [comb, vecAdd, vecSmul] using h ⟨v,v,v,v⟩ m 0 0 0

lemma lin0 (s : SimpCone4) : Lin (cramer0 s) := by
  intro t a b c d
  simp only [cramer0, comb, vecAdd, vecSmul, det4, det3, det2]
  ring

lemma coord0 (s : SimpCone4) (a b c d : ℤ) :
    cramer0 s (comb s a b c d) = a * coneDet s := by
  rw [lin0 s]

  have h1 : cramer0 s s.r1 = 0 := by
    unfold cramer0 det4 det3 det2
    ring
  have h2 : cramer0 s s.r2 = 0 := by
    unfold cramer0 det4 det3 det2
    ring
  have h3 : cramer0 s s.r3 = 0 := by
    unfold cramer0 det4 det3 det2
    ring
  rw [h1, h2, h3]
  simp [cramer0, coneDet]

lemma lin1 (s : SimpCone4) : Lin (cramer1 s) := by
  intro t a b c d
  simp only [cramer1, comb, vecAdd, vecSmul, det4, det3, det2]
  ring

lemma coord1 (s : SimpCone4) (a b c d : ℤ) :
    cramer1 s (comb s a b c d) = b * coneDet s := by
  rw [lin1 s]

  have h0 : cramer1 s s.r0 = 0 := by
    unfold cramer1 det4 det3 det2
    ring
  have h2 : cramer1 s s.r2 = 0 := by
    unfold cramer1 det4 det3 det2
    ring
  have h3 : cramer1 s s.r3 = 0 := by
    unfold cramer1 det4 det3 det2
    ring
  rw [h0, h2, h3]
  simp [cramer1, coneDet]

lemma lin2 (s : SimpCone4) : Lin (cramer2 s) := by
  intro t a b c d
  simp only [cramer2, comb, vecAdd, vecSmul, det4, det3, det2]
  ring

lemma coord2 (s : SimpCone4) (a b c d : ℤ) :
    cramer2 s (comb s a b c d) = c * coneDet s := by
  rw [lin2 s]

  have h0 : cramer2 s s.r0 = 0 := by
    unfold cramer2 det4 det3 det2
    ring
  have h1 : cramer2 s s.r1 = 0 := by
    unfold cramer2 det4 det3 det2
    ring
  have h3 : cramer2 s s.r3 = 0 := by
    unfold cramer2 det4 det3 det2
    ring
  rw [h0, h1, h3]
  simp [cramer2, coneDet]

lemma lin3 (s : SimpCone4) : Lin (cramer3 s) := by
  intro t a b c d
  simp only [cramer3, comb, vecAdd, vecSmul, det4, det3, det2]
  ring

lemma coord3 (s : SimpCone4) (a b c d : ℤ) :
    cramer3 s (comb s a b c d) = d * coneDet s := by
  rw [lin3 s]

  have h0 : cramer3 s s.r0 = 0 := by
    unfold cramer3 det4 det3 det2
    ring
  have h1 : cramer3 s s.r1 = 0 := by
    unfold cramer3 det4 det3 det2
    ring
  have h2 : cramer3 s s.r2 = 0 := by
    unfold cramer3 det4 det3 det2
    ring
  rw [h0, h1, h2]
  simp [cramer3, coneDet]

lemma integral {m a x D : ℤ} (hd : D = 1 ∨ D = -1)
    (h : m*x = a*D) : ∃ k, a = m*k := by
  rcases hd with rfl | rfl
  · exact ⟨x, by simpa using h.symm⟩
  · exact ⟨-x, by rw [mul_neg, h]; ring⟩

lemma decomp {s : SimpCone4} {v} (hs : IsSmooth s) (h : InCone s v) :
    ∃ a b c d : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ v = comb s a b c d := by
  obtain ⟨m,a,b,c,d,hm,ha,hb,hc,hd,e⟩ := h
  change vecSmul m v = comb s a b c d at e
  have p0 := congrArg (cramer0 s) e
  rw [scale (lin0 s), coord0] at p0
  obtain ⟨a', rfl⟩ := integral hs p0
  have p1 := congrArg (cramer1 s) e
  rw [scale (lin1 s), coord1] at p1
  obtain ⟨b', rfl⟩ := integral hs p1
  have p2 := congrArg (cramer2 s) e
  rw [scale (lin2 s), coord2] at p2
  obtain ⟨c', rfl⟩ := integral hs p2
  have p3 := congrArg (cramer3 s) e
  rw [scale (lin3 s), coord3] at p3
  obtain ⟨d', rfl⟩ := integral hs p3
  refine ⟨a',b',c',d', (nonneg_of_mul_nonneg_right ha hm),
    nonneg_of_mul_nonneg_right hb hm, nonneg_of_mul_nonneg_right hc hm,
    nonneg_of_mul_nonneg_right hd hm, ?_⟩
  obtain ⟨x,y,z,w⟩ := v
  simp only [comb, vecSmul, vecAdd, Vec4.mk.injEq] at e ⊢
  obtain ⟨e0,e1,e2,e3⟩ := e
  refine ⟨?_,?_,?_,?_⟩ <;> apply mul_left_cancel₀ hm.ne' <;>
    simp only [mul_add, ← mul_assoc] <;> assumption

lemma reidLin (s : SimpCone4) : Lin (reidSum s) := by
  intro t a b c d
  unfold reidSum
  rw [lin0 s, lin1 s, lin2 s, lin3 s]
  ring

lemma covered {s fan} (h : IsToricCrepantResolution s fan) {v} (hv : InCone s v) :
    ∃ t : SimpCone4, IsCrepantPoint s t.r0 ∧ IsCrepantPoint s t.r1 ∧
      IsCrepantPoint s t.r2 ∧ IsCrepantPoint s t.r3 ∧
      ∃ a b c d : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ v = comb t a b c d := by
  obtain ⟨t,ht,htv⟩ := h.2 v hv
  obtain ⟨sm,p,q,r,l⟩ := h.1 t ht
  exact ⟨t,p,q,r,l,decomp sm htv⟩

lemma canonical {s fan} (hs : IsQFactorial s) (h : IsToricCrepantResolution s fan) :
    IsCanonical s := by
  refine ⟨hs.1, ?_⟩
  intro v hv hn
  obtain ⟨t,p,q,r,l,a,b,c,d,ha,hb,hc,hd,rfl⟩ := covered h hv
  have pos : 1 ≤ a+b+c+d := by
    by_contra! hlt
    obtain ⟨rfl,rfl,rfl,rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by omega
    exact hn (by simp [comb, vecAdd, vecSmul, vecZero])
  rw [reidLin s, p.2, q.2, r.2, l.2]
  linarith only [mul_le_mul_of_nonneg_right pos (sq_nonneg (coneDet s))]

lemma ray {s : SimpCone4} (ht : IsTerminal s) {v} (h : IsCrepantPoint s v) :
    IsRayGenerator s v := by
  have hn : v ≠ vecZero := by
    rintro rfl
    exact ht.1 (by simpa [reidSum, cramer0, cramer1, cramer2, cramer3, det4,
      det3, det2, vecZero] using h.2.symm)
  by_contra hnr
  have e := ht.2 v h.1 hn hnr
  rw [h.2] at e
  exact lt_irrefl _ e

lemma swap0 (a b c d : Vec4) (h : IsSmooth ⟨b,a,c,d⟩) : IsSmooth ⟨a,b,c,d⟩ := by
  have e : det4 a b c d = -det4 b a c d := by
    unfold det4 det3 det2
    ring
  simp only [IsSmooth, coneDet] at *
  omega
lemma dup0 (a c d : Vec4) : ¬ IsSmooth ⟨a,a,c,d⟩ := by
  have e : det4 a a c d = 0 := by
    unfold det4 det3 det2
    ring
  simp [IsSmooth, coneDet, e]

lemma swap1 (a b c d : Vec4) (h : IsSmooth ⟨a,c,b,d⟩) : IsSmooth ⟨a,b,c,d⟩ := by
  have e : det4 a b c d = -det4 a c b d := by
    unfold det4 det3 det2
    ring
  simp only [IsSmooth, coneDet] at *
  omega
lemma dup1 (a b d : Vec4) : ¬ IsSmooth ⟨a,b,b,d⟩ := by
  have e : det4 a b b d = 0 := by
    unfold det4 det3 det2
    ring
  simp [IsSmooth, coneDet, e]

lemma swap2 (a b c d : Vec4) (h : IsSmooth ⟨a,b,d,c⟩) : IsSmooth ⟨a,b,c,d⟩ := by
  have e : det4 a b c d = -det4 a b d c := by
    unfold det4 det3 det2
    ring
  simp only [IsSmooth, coneDet] at *
  omega
lemma dup2 (a b c : Vec4) : ¬ IsSmooth ⟨a,b,c,c⟩ := by
  have e : det4 a b c c = 0 := by
    unfold det4 det3 det2
    ring
  simp [IsSmooth, coneDet, e]

lemma bad012 {s : SimpCone4} (hs : ¬ IsSmooth s) {d : Vec4}
    (hd : IsRayGenerator s d) :
    ¬ IsSmooth ⟨s.r0,s.r1,s.r2,d⟩ := by
  intro h
  rcases hd with rfl | rfl | rfl | rfl
  · exact dup0 _ _ _ (swap1 _ _ _ _ (swap2 _ _ _ _ h))
  · exact dup1 _ _ _ (swap2 _ _ _ _ h)
  · exact dup2 _ _ _ h
  · exact hs h
lemma bad013 {s : SimpCone4} (hs : ¬ IsSmooth s) {d : Vec4}
    (hd : IsRayGenerator s d) :
    ¬ IsSmooth ⟨s.r0,s.r1,s.r3,d⟩ := by
  intro h
  rcases hd with rfl | rfl | rfl | rfl
  · exact dup0 _ _ _ (swap1 _ _ _ _ (swap2 _ _ _ _ h))
  · exact dup1 _ _ _ (swap2 _ _ _ _ h)
  · exact hs (swap2 _ _ _ _ h)
  · exact dup2 _ _ _ h
lemma bad023 {s : SimpCone4} (hs : ¬ IsSmooth s) {d : Vec4}
    (hd : IsRayGenerator s d) :
    ¬ IsSmooth ⟨s.r0,s.r2,s.r3,d⟩ := by
  intro h
  rcases hd with rfl | rfl | rfl | rfl
  · exact dup0 _ _ _ (swap1 _ _ _ _ (swap2 _ _ _ _ h))
  · exact hs (swap1 _ _ _ _ (swap2 _ _ _ _ h))
  · exact dup1 _ _ _ (swap2 _ _ _ _ h)
  · exact dup2 _ _ _ h
lemma bad123 {s : SimpCone4} (hs : ¬ IsSmooth s) {d : Vec4}
    (hd : IsRayGenerator s d) :
    ¬ IsSmooth ⟨s.r1,s.r2,s.r3,d⟩ := by
  intro h
  rcases hd with rfl | rfl | rfl | rfl
  · exact hs (swap0 _ _ _ _ (swap1 _ _ _ _ (swap2 _ _ _ _ h)))
  · exact dup0 _ _ _ (swap1 _ _ _ _ (swap2 _ _ _ _ h))
  · exact dup1 _ _ _ (swap2 _ _ _ _ h)
  · exact dup2 _ _ _ h
lemma bad01 {s : SimpCone4} (hs : ¬ IsSmooth s) {c d : Vec4}
    (hc : IsRayGenerator s c) (hd : IsRayGenerator s d) :
    ¬ IsSmooth ⟨s.r0,s.r1,c,d⟩ := by
  intro h
  rcases hc with rfl | rfl | rfl | rfl
  · exact dup0 _ _ _ (swap1 _ _ _ _ h)
  · exact dup1 _ _ _ h
  · exact bad012 hs hd h
  · exact bad013 hs hd h
lemma bad02 {s : SimpCone4} (hs : ¬ IsSmooth s) {c d : Vec4}
    (hc : IsRayGenerator s c) (hd : IsRayGenerator s d) :
    ¬ IsSmooth ⟨s.r0,s.r2,c,d⟩ := by
  intro h
  rcases hc with rfl | rfl | rfl | rfl
  · exact dup0 _ _ _ (swap1 _ _ _ _ h)
  · exact bad012 hs hd (swap1 _ _ _ _ h)
  · exact dup1 _ _ _ h
  · exact bad023 hs hd h
lemma bad03 {s : SimpCone4} (hs : ¬ IsSmooth s) {c d : Vec4}
    (hc : IsRayGenerator s c) (hd : IsRayGenerator s d) :
    ¬ IsSmooth ⟨s.r0,s.r3,c,d⟩ := by
  intro h
  rcases hc with rfl | rfl | rfl | rfl
  · exact dup0 _ _ _ (swap1 _ _ _ _ h)
  · exact bad013 hs hd (swap1 _ _ _ _ h)
  · exact bad023 hs hd (swap1 _ _ _ _ h)
  · exact dup1 _ _ _ h
lemma bad12 {s : SimpCone4} (hs : ¬ IsSmooth s) {c d : Vec4}
    (hc : IsRayGenerator s c) (hd : IsRayGenerator s d) :
    ¬ IsSmooth ⟨s.r1,s.r2,c,d⟩ := by
  intro h
  rcases hc with rfl | rfl | rfl | rfl
  · exact bad012 hs hd (swap0 _ _ _ _ (swap1 _ _ _ _ h))
  · exact dup0 _ _ _ (swap1 _ _ _ _ h)
  · exact dup1 _ _ _ h
  · exact bad123 hs hd h
lemma bad13 {s : SimpCone4} (hs : ¬ IsSmooth s) {c d : Vec4}
    (hc : IsRayGenerator s c) (hd : IsRayGenerator s d) :
    ¬ IsSmooth ⟨s.r1,s.r3,c,d⟩ := by
  intro h
  rcases hc with rfl | rfl | rfl | rfl
  · exact bad013 hs hd (swap0 _ _ _ _ (swap1 _ _ _ _ h))
  · exact dup0 _ _ _ (swap1 _ _ _ _ h)
  · exact bad123 hs hd (swap1 _ _ _ _ h)
  · exact dup1 _ _ _ h
lemma bad23 {s : SimpCone4} (hs : ¬ IsSmooth s) {c d : Vec4}
    (hc : IsRayGenerator s c) (hd : IsRayGenerator s d) :
    ¬ IsSmooth ⟨s.r2,s.r3,c,d⟩ := by
  intro h
  rcases hc with rfl | rfl | rfl | rfl
  · exact bad023 hs hd (swap0 _ _ _ _ (swap1 _ _ _ _ h))
  · exact bad123 hs hd (swap0 _ _ _ _ (swap1 _ _ _ _ h))
  · exact dup0 _ _ _ (swap1 _ _ _ _ h)
  · exact dup1 _ _ _ h
lemma bad0 {s : SimpCone4} (hs : ¬ IsSmooth s) {b c d : Vec4}
    (hb : IsRayGenerator s b) (hc : IsRayGenerator s c) (hd : IsRayGenerator s d) :
    ¬ IsSmooth ⟨s.r0,b,c,d⟩ := by
  intro h
  rcases hb with rfl | rfl | rfl | rfl
  · exact dup0 _ _ _ h
  · exact bad01 hs hc hd h
  · exact bad02 hs hc hd h
  · exact bad03 hs hc hd h
lemma bad1 {s : SimpCone4} (hs : ¬ IsSmooth s) {b c d : Vec4}
    (hb : IsRayGenerator s b) (hc : IsRayGenerator s c) (hd : IsRayGenerator s d) :
    ¬ IsSmooth ⟨s.r1,b,c,d⟩ := by
  intro h
  rcases hb with rfl | rfl | rfl | rfl
  · exact bad01 hs hc hd (swap0 _ _ _ _ h)
  · exact dup0 _ _ _ h
  · exact bad12 hs hc hd h
  · exact bad13 hs hc hd h
lemma bad2 {s : SimpCone4} (hs : ¬ IsSmooth s) {b c d : Vec4}
    (hb : IsRayGenerator s b) (hc : IsRayGenerator s c) (hd : IsRayGenerator s d) :
    ¬ IsSmooth ⟨s.r2,b,c,d⟩ := by
  intro h
  rcases hb with rfl | rfl | rfl | rfl
  · exact bad02 hs hc hd (swap0 _ _ _ _ h)
  · exact bad12 hs hc hd (swap0 _ _ _ _ h)
  · exact dup0 _ _ _ h
  · exact bad23 hs hc hd h
lemma bad3 {s : SimpCone4} (hs : ¬ IsSmooth s) {b c d : Vec4}
    (hb : IsRayGenerator s b) (hc : IsRayGenerator s c) (hd : IsRayGenerator s d) :
    ¬ IsSmooth ⟨s.r3,b,c,d⟩ := by
  intro h
  rcases hb with rfl | rfl | rfl | rfl
  · exact bad03 hs hc hd (swap0 _ _ _ _ h)
  · exact bad13 hs hc hd (swap0 _ _ _ _ h)
  · exact bad23 hs hc hd (swap0 _ _ _ _ h)
  · exact dup0 _ _ _ h
lemma bad {s : SimpCone4} (hs : ¬ IsSmooth s) {a b c d : Vec4}
    (ha : IsRayGenerator s a) (hb : IsRayGenerator s b) (hc : IsRayGenerator s c) (hd : IsRayGenerator s d) :
    ¬ IsSmooth ⟨a,b,c,d⟩ := by
  intro h
  rcases ha with rfl | rfl | rfl | rfl
  · exact bad0 hs hb hc hd h
  · exact bad1 hs hb hc hd h
  · exact bad2 hs hb hc hd h
  · exact bad3 hs hb hc hd h

lemma nonterminal {s fan} (hs : ¬ IsSmooth s) (h : IsToricCrepantResolution s fan) :
    ¬ IsTerminal s := by
  intro ht
  obtain ⟨t,hm,_⟩ := h.2 vecZero ⟨1,0,0,0,0,by decide,by decide,by decide,
    by decide,by decide,by simp [vecZero,vecAdd,vecSmul]⟩
  obtain ⟨sm,p,q,r,l⟩ := h.1 t hm
  exact bad hs (ray ht p) (ray ht q) (ray ht r) (ray ht l) sm

def A : Vec4 := ⟨1,0,0,0⟩
def B : Vec4 := ⟨0,1,0,0⟩
def C : Vec4 := ⟨0,0,1,0⟩
def U : Vec4 := ⟨0,0,0,1⟩
def R : Vec4 := ⟨-1,-1,-2,5⟩
def S : SimpCone4 := ⟨A,B,C,R⟩
def T : SimpCone4 := ⟨A,B,U,R⟩

lemma bounds {s v} (h : InCone s v) (hp : 0 ≤ coneDet s) :
    0 ≤ cramer0 s v ∧ 0 ≤ cramer1 s v ∧ 0 ≤ cramer2 s v ∧ 0 ≤ cramer3 s v := by
  obtain ⟨m,a,b,c,d,hm,ha,hb,hc,hd,e⟩ := h
  change vecSmul m v = comb s a b c d at e
  refine ⟨?_,?_,?_,?_⟩ <;> apply nonneg_of_mul_nonneg_right _ hm
  · rw [← scale (lin0 s), e, coord0]; exact mul_nonneg (by assumption) hp
  · rw [← scale (lin1 s), e, coord1]; exact mul_nonneg (by assumption) hp
  · rw [← scale (lin2 s), e, coord2]; exact mul_nonneg (by assumption) hp
  · rw [← scale (lin3 s), e, coord3]; exact mul_nonneg (by assumption) hp

lemma low {v} (h : InCone S v) (hl : reidSum S v ≤ 5) :
    v = vecZero ∨ IsRayGenerator S v ∨ v = U := by
  have b := bounds h (by norm_num [S,A,B,C,R,coneDet,det4,det3,det2])
  obtain ⟨x,y,z,w⟩ := v
  simp [IsRayGenerator, S,A,B,C,U,R,vecZero,reidSum,cramer0,cramer1,cramer2,cramer3,
    det4,det3,det2] at b hl ⊢
  have hw : 0 ≤ w := by omega
  have hw' : w ≤ 5 := by omega
  interval_cases w <;> omega

lemma terminal : IsTerminal T := by
  refine ⟨by norm_num [T,A,B,U,R,coneDet,det4,det3,det2], ?_⟩
  intro v h hn hr
  have b := bounds h (by norm_num [T,A,B,U,R,coneDet,det4,det3,det2])
  obtain ⟨x,y,z,w⟩ := v
  simp [IsRayGenerator, T,A,B,U,R,vecZero,reidSum,coneDet,cramer0,cramer1,cramer2,cramer3,
    det4,det3,det2] at b hn hr ⊢
  by_contra! hle
  have hz : -2 ≤ z := by omega
  have hz' : z ≤ 0 := by omega
  interval_cases z <;> omega

lemma cp : IsCrepantPoint S U := by
  exact ⟨⟨5,1,1,2,1,by decide,by decide,by decide,by decide,by decide,rfl⟩,rfl⟩

lemma uniq {v} (h : IsCrepantPoint S v) (hr : ¬ IsRayGenerator S v) : v = U := by
  have he : reidSum S v = 5 := h.2
  rcases low h.1 he.le with rfl | r | e
  · contradiction
  · exact (hr r).elim
  · exact e

lemma gap {v} (h : IsCrepantPoint S v) (a : ℤ) (ha : 0 ≤ a) :
    0 ≤ a*v.x3 ∧ (0 ≤ a*v.x2 ∨ 5 ≤ a*v.x3) := by
  by_cases hr : IsRayGenerator S v
  · rcases hr with rfl | rfl | rfl | rfl <;> simp [S,A,B,C,R] <;> omega
  · rw [uniq h hr]
    simp [U,ha]

lemma impossible (fan) : ¬ IsToricCrepantResolution S fan := by
  intro h
  have hw : InCone S ⟨0,0,-1,3⟩ :=
    ⟨5,3,3,1,3,by decide,by decide,by decide,by decide,by decide,rfl⟩
  obtain ⟨t,p,q,r,l,a,b,c,d,ha,hb,hc,hd,e⟩ := covered h hw
  have i := gap p a ha
  have j := gap q b hb
  have k := gap r c hc
  have m := gap l d hd
  simp only [comb,vecAdd,vecSmul,Vec4.mk.injEq] at e
  omega

lemma subdiv (w) (h : InCone S w) :
    InCone ⟨U,B,C,R⟩ w ∨ InCone ⟨A,U,C,R⟩ w ∨ InCone ⟨A,B,C,U⟩ w ∨ InCone T w := by
  obtain ⟨m,a,b,c,d,hm,ha,hb,hc,hd,e⟩ := h
  let k := min (min (2*a) (2*b)) (min (2*d) c)
  have hk : 0 ≤ k := by unfold k; omega
  have ea : 0 ≤ 2*a-k := by unfold k; omega
  have eb : 0 ≤ 2*b-k := by unfold k; omega
  have ec : 0 ≤ 2*c-2*k := by unfold k; omega
  have ed : 0 ≤ 2*d-k := by unfold k; omega
  have he : k = 2*a ∨ k = 2*b ∨ k = 2*d ∨ k = c := by unfold k; omega
  simp [S,A,B,C,R,vecAdd,vecSmul] at e
  rcases he with h1 | h2 | h3 | h4
  · refine Or.inl ⟨2*m,5*k,2*b-k,2*c-2*k,2*d-k,by omega,by omega,eb,ec,ed,?_⟩
    simp [U,B,C,R,vecAdd,vecSmul,mul_assoc]
    omega
  · refine Or.inr (Or.inl ⟨2*m,2*a-k,5*k,2*c-2*k,2*d-k,by omega,ea,by omega,ec,ed,?_⟩)
    simp [A,U,C,R,vecAdd,vecSmul,mul_assoc]
    omega
  · refine Or.inr (Or.inr (Or.inl ⟨2*m,2*a-k,2*b-k,2*c-2*k,5*k,by omega,ea,eb,ec,by omega,?_⟩))
    simp [A,B,C,U,vecAdd,vecSmul,mul_assoc]
    omega
  · refine Or.inr (Or.inr (Or.inr ⟨2*m,2*a-k,2*b-k,5*k,2*d-k,by omega,ea,eb,by omega,ed,?_⟩))
    simp [T,A,B,U,R,vecAdd,vecSmul,mul_assoc]
    omega

lemma prim {v : Vec4} (hn : v ≠ vecZero)
    (h : ∀ d : ℤ, d ∣ v.x0 → d ∣ v.x1 → d ∣ v.x2 → d ∣ v.x3 → d ∣ 1) :
    IsPrimitive v := by
  refine ⟨hn, ?_⟩
  rintro d hd ⟨a,b,c,e⟩
  exact (not_le.mpr hd) (Int.le_of_dvd (by decide) (h d a b c e))

lemma qs : IsQFactorial S := by
  refine ⟨by norm_num [S,coneDet,A,B,C,R,det4,det3,det2],
    prim (by decide) ?_,prim (by decide) ?_,prim (by decide) ?_,prim (by decide) ?_⟩
  all_goals simp [S,A,B,C,R]
  exact fun _ h _ _ => h

lemma qt : IsQFactorial T := by
  exact ⟨terminal.1, qs.2.1, qs.2.2.1, prim (by decide) (by simp [T,U]), qs.2.2.2.2⟩

lemma isoS : IsIsolatedSingularity S := by
  refine ⟨by norm_num [IsSmooth,S,coneDet,A,B,C,R,det4,det3,det2],
    ⟨U,?_⟩,⟨U,?_⟩,⟨⟨0,0,1,-3⟩,?_⟩,⟨U,?_⟩⟩ <;> decide

lemma isoT : IsIsolatedSingularity T := by
  refine ⟨by norm_num [IsSmooth,T,coneDet,A,B,U,R,det4,det3,det2],
    ⟨C,?_⟩,⟨C,?_⟩,⟨⟨0,0,1,-3⟩,?_⟩,⟨C,?_⟩⟩ <;> decide

lemma canS : IsCanonical S := by
  refine ⟨qs.1, ?_⟩
  intro v hv hn
  change reidSum S v * 5 ≥ 5 * 5
  by_contra! h
  rcases low hv (by omega) with rfl | hr | rfl
  · exact hn rfl
  · rcases hr with rfl | rfl | rfl | rfl <;> exact (lt_irrefl (5*5 : ℤ)) h
  · exact (lt_irrefl (5*5 : ℤ)) h

lemma nr : ¬ IsRayGenerator S U := by
  simp [IsRayGenerator,S,A,B,C,U,R]

end OMA.Aux_mo_254310

open OMA.Aux_mo_254310

theorem OMA.solution : type_of% @OMA.S_mo_254310.main := by
  constructor
  · intro s fan hs hn h
    exact ⟨canonical hs h, nonterminal hn h⟩
  · exact ⟨S,U,⟨U,B,C,R⟩,⟨A,U,C,R⟩,⟨A,B,C,U⟩,T,
      qs,isoS,canS,fun ht => nr (ray ht cp),cp,nr,fun _ => uniq,impossible,
      Or.inl rfl,Or.inl rfl,Or.inl rfl,qt,isoT,terminal,subdiv⟩
