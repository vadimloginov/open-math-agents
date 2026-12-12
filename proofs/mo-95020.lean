import OMAStatements.S_mo_95020
import Mathlib

-- Problem: mo-95020
-- Upstream: https://mathoverflow.net/questions/95020
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_95020.main := by
  intro K _ two V addV smulV IsLin IsLinMap IsQuadMap C A B G D H E ADE
  have rank (c : K) (l f g h : V → K) (hc : c ≠ 0) (hl : IsLin l)
      (hg : ∀ x y, g (x,y,0) = x*x+y*y) :
      ¬ C (fun v => c * (l v * l v)) f g h := by
    rintro ⟨L, _, _, u, _, hL, _, _, _, _, hu, _, q, _⟩
    have e := q (1,0,0)
    have d := q (0,1,0)
    have s := q (addV (1,0,0) (0,1,0))
    simp only [hL.1, hl.1] at s
    simp [addV, hg] at e d s
    have p : 2*c*l (L (1,0,0))*l (L (0,1,0)) = 0 := by
      linear_combination s - e - d
    rcases mul_eq_zero.mp (mul_eq_zero_iff_left (mul_ne_zero two hc) |>.mp
      (show 2*c*(l (L (1,0,0))*l (L (0,1,0))) = 0 by rw [← mul_assoc]; exact p)) with z|z
    · simp [z, hu.symm] at e
    · simp [z, hu.symm] at d
  have ranks (c : K) (l f : V → K) (hc : c ≠ 0) (hl : IsLin l) :
      let q := fun v => c * (l v * l v)
      ¬ C q f A.1 A.2 ∧ ¬ C q f B.1 B.2 ∧ ¬ C q f G.1 G.2 :=
    ⟨rank c l f _ _ hc hl (by simp [A]), rank c l f _ _ hc hl (by intros; rfl),
      rank c l f _ _ hc hl (by intros; rfl)⟩
  let X : V → K := fun v => v.1 * v.1
  have residual (c : K) (l f g : V → K) (hc : c ≠ 0) (hl : IsLin l)
      (w : V) (hw : w.1 = 0) (ng : g w ≠ 0)
      (eq : C (fun v => c * (l v * l v)) f X g) :
      ¬ ∃ h : V → K, ∀ v, f v = l v * h v := by
    obtain ⟨L, _, Q, u, _, _, _, _, _, _, hu, _, q, r⟩ := eq
    rintro ⟨h,hh⟩
    have a := q w
    simp [X, hw, hc] at a
    have b := r w
    simp [hl.1, hh, a, X, hw, hu, ng] at b
  have nz (f g p r : V → K) (hp : p (1,0,0) = 1) (eq : C f g p r) :
      ¬ ∀ v, f v = 0 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hu, _, q, _⟩ := eq
    intro z
    have a := q (1,0,0)
    simp [hp, z, hu.symm] at a
  have test (f g : V → K) (ade : ADE f g) :
      (¬ ∀ v, f v = 0) ∧
      (∀ (c : K) (l : V → K), c ≠ 0 → IsLin l →
        (∀ v, f v = c * (l v * l v)) →
        ¬ ∃ h : V → K, ∀ v, g v = l v * h v) := by
    constructor
    · rcases ade with e|e|e|e|e|e <;> exact nz _ _ _ _ (by simp [A,B,G,D,H,E]) e
    intro c l hc hl he
    rw [funext he] at ade
    obtain ⟨a,b,d⟩ := ranks c l g hc hl
    rcases ade with e|e|e|e|e|e
    · exact (a e).elim
    · exact (b e).elim
    · exact (d e).elim
    · exact residual c l g D.2 hc hl (0,0,1) rfl (by simp [D]) e
    · exact residual c l g H.2 hc hl (0,1,1) rfl (by simp [H]) e
    · exact residual c l g E.2 hc hl (0,1,0) rfl (by simp [E]) e
  let T (f g : V → K) := ∃ (L : V → V) (u : K), IsLinMap L ∧ u ≠ 0 ∧
    (∀ v, (L v).1 = 0 ↔ v.1 = 0) ∧ Function.Injective L ∧ Function.Surjective L ∧
    ∀ v, v.1 = 0 → f (L v) = u * g v
  have transfer (f g : V → K) (e : C X f X g) : T f g ∧ T g f := by
    obtain ⟨L,M,Q,u,r,l,m,a,b,_,hu,_,q,h⟩ := e
    have z (v : V) : (L v).1 = 0 ↔ v.1 = 0 := by
      have t := q v
      simpa [X, hu] using (congrArg (fun x : K => x = 0) t).to_iff
    have w (v : V) : (M v).1 = 0 ↔ v.1 = 0 := by
      rw [← z (M v), a]
    have p (v : V) (hv : v.1 = 0) : f (L v) = u * g v := by
      simpa [X, addV, hv, (z v).mpr hv] using h v
    refine ⟨⟨L,u,l,hu,z,Function.LeftInverse.injective b,
      Function.RightInverse.surjective a,p⟩,
      M,u⁻¹,m,inv_ne_zero hu,w,Function.LeftInverse.injective a,
      Function.RightInverse.surjective b,?_⟩
    intro v hv
    have t := p (M v) ((w v).mpr hv)
    rw [a] at t
    rw [t, inv_mul_cancel_left₀ hu]
  let S (f : V → K) := ∃ a : V, a.1 = 0 ∧ a ≠ (0,0,0) ∧ f a = 0 ∧
    ∀ b : V, b.1 = 0 →
      f (addV b a) + f (addV b (smulV (-1) a)) = 2 * f b
  have transport (f g : V → K) (t : T f g) (s : S g) : S f := by
    obtain ⟨L,u,l,_,z,i,j,p⟩ := t
    obtain ⟨a,ha,na,ga,d⟩ := s
    have zero : L (0,0,0) = (0,0,0) := by
      simpa [smulV] using l.2 0 a
    refine ⟨L a,(z a).mpr ha,fun e => na (i (e.trans zero.symm)),by rw [p a ha, ga, mul_zero],?_⟩
    intro v hv
    obtain ⟨b,rfl⟩ := j v
    have hb := (z b).mp hv
    rw [← l.2, ← l.1, ← l.1, p _ (by simp [addV,hb,ha]),
      p _ (by simp [addV,smulV,hb,ha]), p b hb, ← mul_add, d b hb]
    ring
  have sh : S H.2 := by
    refine ⟨(0,0,1),rfl,by simp [V],by simp [H],?_⟩
    intro b _
    dsimp [H,addV,smulV]
    ring
  have se : S E.2 := by
    refine ⟨(0,0,1),rfl,by simp [V],by simp [E],?_⟩
    intro b _
    dsimp [E,addV,smulV]
    ring
  have sd : ¬ S D.2 := by
    rintro ⟨⟨x,y,z⟩,hx,n,h,d⟩
    have a := d (0,1,0) rfl
    have b := d (0,0,1) rfl
    dsimp [D,addV,smulV] at a b h
    have yz : y*z = 0 := by
      apply mul_left_cancel₀ (mul_ne_zero two two)
      linear_combination a
    have eq : y*y + 3*z*z = 0 := by
      apply mul_left_cancel₀ two
      linear_combination b
    have zz : z = 0 := by
      rcases mul_eq_zero.mp yz with rfl|e
      · simpa using h
      · exact e
    have yy : y = 0 := by simpa [zz] using eq
    exact n (Prod.ext hx (Prod.ext yy zz))
  have eh : ¬ T E.2 H.2 := by
    rintro ⟨L,u,l,hu,_,_,_,p⟩
    have a := p (0,1,0) rfl
    have b := p (0,0,1) rfl
    have d := p (addV (0,1,0) (0,0,1)) (by simp [addV])
    simp [E,H] at a b
    rw [l.1] at d
    simp [addV,E,H,a,b,hu.symm] at d
  refine ⟨test, ⟨ranks, fun e => sd (transport _ _ (transfer _ _ e).1 sh),
    fun e => sd (transport _ _ (transfer _ _ e).2 sh),
    fun e => sd (transport _ _ (transfer _ _ e).1 se),
    fun e => sd (transport _ _ (transfer _ _ e).2 se),
    fun e => eh (transfer _ _ e).2, fun e => eh (transfer _ _ e).1⟩, ?_, ?_⟩
  · refine ⟨by simp, ?_, ?_⟩
    · intro t v
      dsimp [smulV]
      ring
    · intro e
      exact (test X (fun _ => 0) e).2 1 (fun v => v.1) one_ne_zero
        ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (by simp [X]) ⟨fun _ => 0, by simp⟩
  · constructor <;>
      refine ⟨id,id,(fun v => (-(v.2.1*v.2.1),0,0)),1,(fun _ => 0),
        ⟨fun _ _ => rfl,fun _ _ => rfl⟩,⟨fun _ _ => rfl,fun _ _ => rfl⟩,
        fun _ => rfl,fun _ => rfl,?_,one_ne_zero,⟨by simp,by simp⟩,?_,?_⟩
    all_goals simp [IsQuadMap,smulV,addV,D,E,V] <;> intros <;> ring
