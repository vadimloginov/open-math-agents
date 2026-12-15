import OMAStatements.S_mo_208976
import Mathlib

-- Problem: mo-208976
-- Upstream: https://mathoverflow.net/questions/208976
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_208976
open OMA.S_mo_208976
open scoped Matrix.Norms.L2Operator

def z (c : Cpx) : ℂ := ⟨c.re,c.im⟩
def w (c : ℂ) : Cpx := ⟨c.re,c.im⟩
lemma inj : Function.Injective z := fun _ _ h => congrArg w h
lemma za (a b : Cpx) : z (a.add b) = z a + z b := rfl
lemma zn (a : Cpx) : z a.neg = -z a := rfl
lemma zm (a b : Cpx) : z (a.mul b) = z a * z b := rfl
lemma sq (a : Cpx) : a.absSq = ‖z a‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; rfl
lemma bd {a : Cpx} {r : ℝ} (hr : 0 ≤ r) : a.absSq ≤ r*r ↔ ‖z a‖ ≤ r := by
  rw [sq, ← pow_two, sq_le_sq₀ (norm_nonneg _) hr]

variable {A : CStarAlgebra} {B D : A.Carrier → Prop} {f p m : A.Carrier → Cpx} {n a b : ℝ}

lemma exactNorm (hn : HasSubNorm A B f n)
    (eq : ∀ x, B x → f x = (p x).add (m x).neg)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : n = a+b)
    (hp : ∀ x, B x → A.norm x ≤ 1 → (p x).absSq ≤ a*a)
    (hm : ∀ x, B x → A.norm x ≤ 1 → (m x).absSq ≤ b*b) :
    HasSubNorm A B p a ∧ HasSubNorm A B m b := by
  have lower : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      (∀ x, B x → A.norm x ≤ 1 → (p x).absSq ≤ u*u) →
      (∀ x, B x → A.norm x ≤ 1 → (m x).absSq ≤ v*v) → n ≤ u+v := by
    intro u v hu hv h k
    apply hn.2.2 _ (add_nonneg hu hv)
    intro x hx h1
    rw [bd (add_nonneg hu hv), eq x hx, za, zn, ← sub_eq_add_neg]
    exact (norm_sub_le _ _).trans (add_le_add ((bd hu).mp (h x hx h1)) ((bd hv).mp (k x hx h1)))
  exact ⟨⟨ha,hp,fun u hu h => by linarith [lower u b hu hb h hm]⟩,
    ⟨hb,hm,fun v hv h => by linarith [lower a v ha hv hp h]⟩⟩

lemma restrictJ {t : ℝ} (j : IsJordanDecompOn A D f p m t a b)
    (i : ∀ x, B x → D x) (hn : HasSubNorm A B f n) (ht : t ≤ n) :
    IsJordanDecompOn A B f p m n a b := by
  obtain ⟨l,r,u,v,e,g,h,k,s⟩ := j
  have E := le_antisymm (hn.2.2 _ g.1 fun x hx => g.2.1 x (i x hx)) ht
  have eq := fun x hx => e x (i x hx)
  obtain ⟨hp,hm⟩ := exactNorm hn eq h.1 k.1 (E.trans s)
    (fun x hx => h.2.1 x (i x hx)) (fun x hx => k.2.1 x (i x hx))
  exact ⟨⟨fun x y hx hy => l.1 x y (i x hx) (i y hy), fun c x hx => l.2 c x (i x hx)⟩,
    ⟨fun x y hx hy => r.1 x y (i x hx) (i y hy), fun c x hx => r.2 c x (i x hx)⟩,
    fun x hx => u x (i x hx), fun x hx => v x (i x hx), eq, hn,hp,hm,E.trans s⟩

lemma sameNorm {q : A.Carrier → Cpx} (h : HasSubNorm A B p a)
    (k : HasSubNorm A B q b) (e : ∀ x, B x → p x = q x) : a = b := by
  exact le_antisymm (h.2.2 _ k.1 fun x hx h1 => by rw [e x hx]; exact k.2.1 x hx h1)
    (k.2.2 _ h.1 fun x hx h1 => by rw [← e x hx]; exact h.2.1 x hx h1)

variable (S : SeparableJordanSystem)
structure Piece where
  dom : S.A.Carrier → Prop
  mem : S.InFamily dom
  pos : S.A.Carrier → Cpx
  neg : S.A.Carrier → Cpx
  plus : ℝ
  minus : ℝ
  j : IsJordanDecompOn S.A dom S.φ pos neg S.N plus minus

lemma piece (B) (h : S.InFamily B) (k : HasSubNorm S.A B S.φ S.N) :
    ∃ P : Piece S, P.dom = B := by
  obtain ⟨p,m,t,a,b,j⟩ := S.sep_exists B h
  exact ⟨⟨B,h,p,m,a,b,restrictJ j (fun _ hx => hx) k
    (j.2.2.2.2.2.1.2.2 _ k.1 k.2.1)⟩,rfl⟩

lemma joinP (P Q : Piece S) :
    ∃ R : Piece S, (∀ x, P.dom x → R.dom x) ∧ (∀ x, Q.dom x → R.dom x) := by
  obtain ⟨D,h,i,k⟩ := S.family_directed _ _ P.mem Q.mem
  obtain ⟨R,e⟩ := piece S D h ⟨S.φ_norm.1,fun x _ => S.φ_norm.2.1 x,
    fun u hu g => P.j.2.2.2.2.2.1.2.2 u hu fun x hx => g x (i x hx)⟩
  exact ⟨R,by rw [e]; exact i,by rw [e]; exact k⟩

lemma nested (P R : Piece S) (i : ∀ x, P.dom x → R.dom x) :
    (∀ x, P.dom x → P.pos x = R.pos x ∧ P.neg x = R.neg x) ∧
    P.plus = R.plus ∧ P.minus = R.minus := by
  have j := restrictJ R.j i P.j.2.2.2.2.2.1 le_rfl
  have e := S.sep_unique _ P.mem _ _ _ _ _ _ _ _ _ P.j j
  exact ⟨e,sameNorm P.j.2.2.2.2.2.2.1 j.2.2.2.2.2.2.1 (fun x hx => (e x hx).1),
    sameNorm P.j.2.2.2.2.2.2.2.1 j.2.2.2.2.2.2.2.1 (fun x hx => (e x hx).2)⟩

lemma glue :
    (∀ S : SeparableJordanSystem,
      ∃ (φp φm : S.A.Carrier → Cpx) (Np Nm : ℝ),
        IsJordanDecomp S.A S.φ φp φm S.N Np Nm ∧
        (∀ (ψp ψm : S.A.Carrier → Cpx) (Mp Mm : ℝ),
          IsJordanDecomp S.A S.φ ψp ψm S.N Mp Mm →
          (∀ x, ψp x = φp x ∧ ψm x = φm x) ∧ Mp = Np ∧ Mm = Nm) ∧
        (∀ B, S.InFamily B → HasSubNorm S.A B S.φ S.N →
          ∀ (ψp ψm : S.A.Carrier → Cpx) (NB NpB NmB : ℝ),
            IsJordanDecompOn S.A B S.φ ψp ψm NB NpB NmB →
            ∀ x, B x → ψp x = φp x ∧ ψm x = φm x)) := by
  intro T
  have cover : ∀ x, ∃ P : Piece T, P.dom x := by
    intro x
    obtain ⟨B,h,hx,k⟩ := T.family_cover_norm x
    obtain ⟨P,e⟩ := piece T B h k
    exact ⟨P,by rw [e]; exact hx⟩
  choose L hL using cover
  let p := fun x => (L x).pos x
  let m := fun x => (L x).neg x
  let O := L T.A.zero
  have agree (P : Piece T) (x) (hx : P.dom x) : p x = P.pos x ∧ m x = P.neg x := by
    obtain ⟨R,i,k⟩ := joinP T (L x) P
    obtain ⟨a,b⟩ := (nested T _ _ i).1 x (hL x)
    obtain ⟨c,d⟩ := (nested T _ _ k).1 x hx
    exact ⟨a.trans c.symm,b.trans d.symm⟩
  have norms (P : Piece T) : P.plus = O.plus ∧ P.minus = O.minus := by
    obtain ⟨R,i,k⟩ := joinP T P O
    obtain ⟨a,b⟩ := (nested T _ _ i).2
    obtain ⟨c,d⟩ := (nested T _ _ k).2
    exact ⟨a.trans c.symm,b.trans d.symm⟩
  have add (x y) : p (T.A.add x y) = (p x).add (p y) ∧ m (T.A.add x y) = (m x).add (m y) := by
    obtain ⟨R,i,k⟩ := joinP T (L x) (L y)
    have a := i x (hL x)
    have b := k y (hL y)
    obtain ⟨c,d⟩ := agree R _ ((T.family_subalg _ R.mem).2.1 x y a b)
    rw [c,d,(agree R x a).1,(agree R x a).2,(agree R y b).1,(agree R y b).2]
    exact ⟨R.j.1.1 x y a b,R.j.2.1.1 x y a b⟩
  have sm (c : Cpx) (x) : p (T.A.smul c x) = c.mul (p x) ∧ m (T.A.smul c x) = c.mul (m x) := by
    obtain ⟨a,b⟩ := agree (L x) _ ((T.family_subalg _ (L x).mem).2.2.1 c x (hL x))
    rw [a,b]
    exact ⟨(L x).j.1.2 c x (hL x),(L x).j.2.1.2 c x (hL x)⟩
  have starEq (x) := agree (L x) (T.A.mul (T.A.star x) x) (by
    have H := T.family_subalg _ (L x).mem
    exact H.2.2.2.1 _ x (H.2.2.2.2 x (hL x)) (hL x))
  have eq (x) : T.φ x = (p x).add (m x).neg := (L x).j.2.2.2.2.1 x (hL x)
  obtain ⟨hp,hm⟩ := exactNorm (B := fun _ => True) (f := T.φ) (p := p) (m := m)
    ⟨T.φ_norm.1,fun x _ => T.φ_norm.2.1 x,fun u hu g => T.φ_norm.2.2 u hu fun x => g x trivial⟩
    (fun x _ => eq x) O.j.2.2.2.2.2.2.1.1 O.j.2.2.2.2.2.2.2.1.1 O.j.2.2.2.2.2.2.2.2
    (fun x _ h => by rw [← (norms (L x)).1]; exact (L x).j.2.2.2.2.2.2.1.2.1 x (hL x) h)
    (fun x _ h => by rw [← (norms (L x)).2]; exact (L x).j.2.2.2.2.2.2.2.1.2.1 x (hL x) h)
  refine ⟨p,m,O.plus,O.minus,⟨⟨fun x y => (add x y).1,fun c x => (sm c x).1⟩,
    ⟨fun x y => (add x y).2,fun c x => (sm c x).2⟩,
    fun x => by rw [(starEq x).1]; exact (L x).j.2.2.1 x (hL x),
    fun x => by rw [(starEq x).2]; exact (L x).j.2.2.2.1 x (hL x),eq,T.φ_norm,
    ⟨hp.1,fun x => hp.2.1 x trivial,fun u hu g => hp.2.2 u hu fun x _ => g x⟩,
    ⟨hm.1,fun x => hm.2.1 x trivial,fun u hu g => hm.2.2 u hu fun x _ => g x⟩,
    O.j.2.2.2.2.2.2.2.2⟩,?_,?_⟩
  · intro q r a b j
    obtain ⟨l,k,u,v,e,g,h,t,s⟩ := j
    have H (P : Piece T) : IsJordanDecompOn T.A P.dom T.φ q r T.N a b := by
      have hn := P.j.2.2.2.2.2.1
      obtain ⟨i,d⟩ := exactNorm hn (fun x _ => e x) h.1 t.1 s
        (fun x _ => h.2.1 x) (fun x _ => t.2.1 x)
      exact ⟨⟨fun x y _ _ => l.1 x y,fun c x _ => l.2 c x⟩,
        ⟨fun x y _ _ => k.1 x y,fun c x _ => k.2 c x⟩,fun x _ => u x,fun x _ => v x,
        fun x _ => e x,hn,i,d,s⟩
    have E (P : Piece T) := T.sep_unique _ P.mem _ _ _ _ _ _ _ _ _ (H P) P.j
    exact ⟨fun x => E (L x) x (hL x),
      sameNorm (H O).2.2.2.2.2.2.1 O.j.2.2.2.2.2.2.1 (fun x hx => (E O x hx).1),
      sameNorm (H O).2.2.2.2.2.2.2.1 O.j.2.2.2.2.2.2.2.1 (fun x hx => (E O x hx).2)⟩
  · intro B h hn q r t a b j x hx
    have J := restrictJ j (fun _ hy => hy) hn (j.2.2.2.2.2.1.2.2 _ hn.1 hn.2.1)
    obtain ⟨u,v⟩ := agree ⟨B,h,q,r,a,b,J⟩ x hx
    exact ⟨u.symm,v.symm⟩

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev X := ℂ × ℂ × Mat
noncomputable def alg : CStarAlgebra where
  Carrier := X
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul c x := z c • x
  mul := (· * ·)
  star := star
  norm := norm
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  neg_add_cancel := neg_add_cancel
  one_smul := one_smul ℂ
  mul_smul a b x := mul_smul (z a) (z b) x
  smul_add a := smul_add (z a)
  add_smul a b := add_smul (z a) (z b)
  mul_assoc := mul_assoc
  left_distrib := mul_add
  right_distrib := add_mul
  smul_mul c := smul_mul_assoc (z c)
  mul_smul_right c := mul_smul_comm (z c)
  star_invol := star_star
  star_add := star_add
  star_smul c := star_smul (z c)
  star_mul := star_mul
  norm_nonneg := norm_nonneg
  norm_zero := norm_zero
  norm_eq_zero_iff _ := norm_eq_zero
  norm_add_le := norm_add_le
  norm_smul c x := by rw [norm_smul,sq]; ring
  norm_submult := norm_mul_le
  norm_star := norm_star
  norm_cstar _ := CStarRing.norm_star_mul_self

noncomputable def F (x : X) := w (x.1 - x.2.1)
noncomputable def P (x : X) := w x.1
noncomputable def M (x : X) := w x.2.1
noncomputable def e : X := (1,0,0)
noncomputable def d : X := (0,1,0)
noncomputable def u : X := (1,-1,0)
def dom (t : Prop) (x : X) := t ∨ x.2.2 = 0

lemma subalg (t) : IsCStarSubalgebra alg (dom t) := by
  change dom t (0 : X) ∧ (∀ x y : X, dom t x → dom t y → dom t (x+y)) ∧
    (∀ c x, dom t x → dom t (z c • x)) ∧ (∀ x y, dom t x → dom t y → dom t (x*y)) ∧
    (∀ x, dom t x → dom t (star x))
  by_cases h : t
  · simp [dom,h]
  simp [dom,h]

lemma unitU : alg.norm u ≤ 1 := by
  change ‖u‖ ≤ 1
  simp [u,Prod.norm_def]
lemma normF (t) : HasSubNorm alg (dom t) F 2 := by
  refine ⟨by norm_num,?_,?_⟩
  · intro x _ h
    change X at x
    change ‖x‖ ≤ 1 at h
    simp only [Prod.norm_def,max_le_iff] at h
    rw [bd (by norm_num : (0:ℝ) ≤ 2)]
    exact (norm_sub_le x.1 x.2.1).trans (by linarith [h.1,h.2.1])
  · intro r hr g
    have H := (bd hr).mp (g u (.inr rfl) unitU)
    change ‖(1:ℂ) - -1‖ ≤ r at H
    norm_num at H
    exact H

lemma exampleJ (t) : IsJordanDecompOn alg (dom t) F P M 2 1 1 := by
  have E : ∀ x, dom t x → F x = (P x).add (M x).neg := fun _ _ => rfl
  have H (x : X) (h : alg.norm x ≤ 1) : ‖x.1‖ ≤ 1 ∧ ‖x.2.1‖ ≤ 1 := by
    change ‖x‖ ≤ 1 at h
    simp only [Prod.norm_def,max_le_iff] at h
    exact ⟨h.1,h.2.1⟩
  obtain ⟨a,b⟩ := exactNorm (normF t) E (le_of_lt zero_lt_one) (le_of_lt zero_lt_one)
    (by norm_num) (fun x _ h => (bd zero_le_one).mpr (H x h).1)
    (fun x _ h => (bd zero_le_one).mpr (H x h).2)
  have pos (c : ℂ) : 0 ≤ (star c * c).re ∧ (star c * c).im = 0 := by
    simp [Complex.mul_re,Complex.mul_im,mul_comm]
    nlinarith [sq_nonneg c.re,sq_nonneg c.im]
  exact ⟨⟨fun _ _ _ _ => rfl,fun _ _ _ => rfl⟩,⟨fun _ _ _ _ => rfl,fun _ _ _ => rfl⟩,
    fun x _ => pos x.1,fun x _ => pos x.2.1,E,normF t,a,b,by norm_num⟩

lemma uniqueJ {t : Prop} {q r : X → Cpx} {l i j : ℝ}
    (J : IsJordanDecompOn alg (dom t) F q r l i j) :
    ∀ x : X, dom t x → q x = P x ∧ r x = M x := by
  obtain ⟨L,_,Q,R,E,G,H,K,S⟩ := J
  have two := sameNorm G (normF t) (fun _ _ => rfl)
  have he : dom t e := .inr rfl
  have hd : dom t d := .inr rfl
  have re : 0 ≤ (r e).re := by
    have h := (R e he).1
    change 0 ≤ (r (star e * e)).re at h
    have ee : star e * e = e := by ext <;> simp [e]
    rwa [ee] at h
  have qd : 0 ≤ (q d).re := by
    have h := (Q d hd).1
    change 0 ≤ (q (star d * d)).re at h
    have dd : star d * d = d := by ext <;> simp [d]
    rwa [dd] at h
  have qe := congrArg Cpx.re (E e he)
  change 1 - 0 = (q e).re + -(r e).re at qe
  have rd := congrArg Cpx.re (E d hd)
  change 0 - 1 = (q d).re + -(r d).re at rd
  have A := H.2.1 e he (by change ‖e‖ ≤ 1; simp [e,Prod.norm_def])
  have B := K.2.1 d hd (by change ‖d‖ ≤ 1; simp [d,Prod.norm_def])
  unfold Cpx.absSq at A B
  have hi : 1 ≤ i := by nlinarith [H.1,sq_nonneg (q e).im]
  have hj : 1 ≤ j := by nlinarith [K.1,sq_nonneg (r d).im]
  have I : i = 1 := by linarith
  subst i
  have eq : q e = Cpx.one := by
    apply inj
    apply Complex.ext
    · change (q e).re = 1
      nlinarith [sq_nonneg (q e).im]
    · change (q e).im = 0
      nlinarith
  have small (y : X) (hy : dom t y) (hy0 : y.1 = 0) (hy1 : ‖y‖ ≤ 1) : z (q y) = 0 := by
    have aux (v : X) (hv : dom t v) (hv0 : v.1 = 0) (hv1 : ‖v‖ ≤ 1) :
        (1 + (q v).re)^2 + (q v).im^2 ≤ 1 := by
      have h := H.2.1 _ ((subalg t).2.1 e v he hv) (by
        change ‖e + v‖ ≤ 1
        simp only [Prod.norm_def,max_le_iff] at hv1
        simp [e,Prod.norm_def,hv0,hv1.2.1,hv1.2.2])
      rw [L.1 e v he hv,eq] at h
      simpa [Cpx.absSq,Cpx.add,Cpx.one,pow_two] using h
    have h := aux y hy hy0 hy1
    have k := aux (-y) (by simpa [dom] using hy) (by simp [hy0]) (by simpa using hy1)
    have neg : q (-y) = (q y).neg := by
      have g := L.2 (w (-1)) y hy
      change q ((-1 : ℂ) • y) = _ at g
      rw [neg_one_smul] at g
      rw [g]
      apply inj
      rw [zm,zn]
      exact neg_one_mul (z (q y))
    rw [neg] at k
    simp only [Cpx.neg] at k
    apply Complex.ext
    · change (q y).re = 0
      nlinarith [sq_nonneg (q y).im]
    · change (q y).im = 0
      nlinarith [sq_nonneg (q y).re]
  intro x hx
  let y : X := (0,x.2)
  have hy : dom t y := hx
  have zero : z (q y) = 0 := by
    by_cases h : y = 0
    · exact small y hy rfl (by simp [h])
    let c : ℂ := (‖y‖ : ℂ)⁻¹
    have hc : c ≠ 0 := by simp [c,h]
    have g := small (c • y) ((subalg t).2.2.1 (w c) y hy) (by simp [y])
      (by rw [norm_smul]; simp [c,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)])
    have s : q (c • y) = (w c).mul (q y) := L.2 (w c) y hy
    rw [s,zm] at g
    exact (mul_eq_zero.mp g).resolve_left hc
  have hq : q x = P x := by
    have g := L.1 _ y ((subalg t).2.2.1 (w x.1) e he) hy
    rw [L.2 _ e he,eq] at g
    change q (x.1 • e + y) = _ at g
    have split : x.1 • e + y = x := by ext <;> simp [e,y]
    rw [split] at g
    apply inj
    rw [g,za,zm,zero,add_zero]
    exact mul_one x.1
  refine ⟨hq,inj ?_⟩
  have g := congrArg z (E x hx)
  rw [hq,za,zn] at g
  change x.1 - x.2.1 = x.1 + -z (r x) at g
  change z (r x) = x.2.1
  exact neg_injective (add_left_cancel g.symm)

lemma globalN {q : X → Cpx} {l : ℝ} (h : HasSubNorm alg (dom True) q l) :
    HasNorm alg q l :=
  ⟨h.1,fun x => h.2.1 x (.inl trivial),fun r hr g => h.2.2 r hr fun x _ => g x⟩

noncomputable def systemEx : SeparableJordanSystem where
  A := alg
  φ := F
  N := 2
  φ_linear := by
    constructor
    · intro x y
      apply inj
      rw [za]
      change (x.1 + y.1) - (x.2.1 + y.2.1) = (x.1 - x.2.1) + (y.1 - y.2.1)
      ring
    · intro c x
      apply inj
      rw [zm]
      exact (mul_sub (z c) x.1 x.2.1).symm
  φ_selfAdj := by
    intro x
    apply inj
    exact (star_sub x.1 x.2.1).symm
  φ_norm := globalN (normF True)
  InFamily B := ∃ t, B = dom t
  family_subalg := by rintro _ ⟨t,rfl⟩; exact subalg t
  family_directed := fun _ _ _ _ =>
    ⟨dom True,⟨True,rfl⟩,fun _ _ => .inl trivial,fun _ _ => .inl trivial⟩
  family_cover_norm := fun _ => ⟨dom True,⟨True,rfl⟩,.inl trivial,normF True⟩
  sep_exists := by rintro _ ⟨t,rfl⟩; exact ⟨P,M,2,1,1,exampleJ t⟩
  sep_unique := by
    rintro _ ⟨t,rfl⟩ _ _ _ _ _ _ _ _ _ h k x hx
    obtain ⟨a,b⟩ := uniqueJ h x hx
    obtain ⟨c,d⟩ := uniqueJ k x hx
    exact ⟨a.trans c.symm,b.trans d.symm⟩

lemma seqEx (h : HasNorm A f n) : ∃ a, IsNormAttainingSeq A f n a := by
  by_cases hn : n ≤ 0
  · exact ⟨fun _ => A.zero,fun _ => by rw [A.norm_zero]; norm_num,
      fun _ hu hu' => False.elim (by linarith)⟩
  let r (k : ℕ) := max 0 (n - 1 / ((k : ℝ)+1))
  have hr (k) : 0 ≤ r k := le_max_left _ _
  have g (k) : ∃ x, A.norm x ≤ 1 ∧ r k * r k < (f x).absSq := by
    by_contra! H
    have low := h.2.2 _ (hr k) H
    exact (not_lt.mpr low) (max_lt (by linarith) (sub_lt_self _ (by positivity)))
  choose a ha ga using g
  refine ⟨a,ha,?_⟩
  intro u hu lt
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr lt)
  have uk : u ≤ r k := le_trans (by linarith : u ≤ n - 1 / ((k : ℝ)+1)) (le_max_right _ _)
  exact ⟨k,lt_of_le_of_lt (mul_self_le_mul_self hu uk) (ga k)⟩

end OMA.Aux_mo_208976

open OMA.Aux_mo_208976 OMA.S_mo_208976
open scoped Matrix.Norms.L2Operator

theorem OMA.solution : type_of% @OMA.S_mo_208976.main := by
  refine ⟨glue,fun A f n h => ⟨seqEx h,?_⟩,systemEx,?_,?_,?_,?_⟩
  · intro a B ha hB
    refine ⟨h.1,fun x _ => h.2.1 x,?_⟩
    intro u hu g
    by_contra! lt
    obtain ⟨k,hk⟩ := ha.2 u hu lt
    exact (not_lt.mpr (g _ (hB k) (ha.1 k))) hk
  · let x : Mat := !![1,0;0,0]
    let y : Mat := !![0,1;0,0]
    refine ⟨(0,0,x),(0,0,y),?_⟩
    intro h
    have g : (x*y) 0 1 = (y*x) 0 1 := congrArg (fun v : X => v.2.2 0 1) h
    simp [x,y,Matrix.mul_apply,Fin.sum_univ_two] at g
  · change (0 : ℝ) < 2
    norm_num
  · obtain ⟨l,r,a,b,c,g,h,k,s⟩ := exampleJ True
    have H (x : X) : dom True x := .inl trivial
    refine ⟨P,M,1,1,⟨⟨fun x y => l.1 x y (H x) (H y),fun t x => l.2 t x (H x)⟩,
      ⟨fun x y => r.1 x y (H x) (H y),fun t x => r.2 t x (H x)⟩,fun x => a x (H x),
      fun x => b x (H x),fun x => c x (H x),globalN g,globalN h,globalN k,s⟩,
      ⟨e,fun he => one_ne_zero (α := ℝ) (congrArg Cpx.re he)⟩,
      ⟨d,fun hd => one_ne_zero (α := ℝ) (congrArg Cpx.re hd)⟩⟩
  · refine ⟨dom False,⟨False,rfl⟩,normF False,(0,0,(1 : Mat)),?_⟩
    simp [dom]
