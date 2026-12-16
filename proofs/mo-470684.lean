import OMAStatements.S_mo_470684
import Mathlib

-- Problem: mo-470684
-- Upstream: https://mathoverflow.net/questions/470684
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_470684
open OMA.S_mo_470684

section
variable (G : AbGroup) (a b c d : G.Carrier)

def dif (x y : G.Carrier) := G.add x (G.neg y)

theorem az : G.add a G.zero = a := (G.add_comm _ _).trans (G.zero_add _)

theorem undo : G.add (dif G a b) b = a := by
  unfold dif
  rw [G.add_assoc, G.add_comm (G.neg b), G.add_neg, az]

theorem solve : dif G a b = c ↔ a = G.add c b := by
  constructor
  · intro h
    rw [← h, undo]
  · intro h
    rw [h]
    unfold dif
    rw [G.add_assoc, G.add_neg, az]

theorem cancel : dif G a b = G.zero ↔ a = b := by
  rw [solve, G.zero_add]

theorem chain : G.add (dif G a b) (dif G b c) = dif G a c := by
  change G.add (dif G a b) (G.add b (G.neg c)) = _
  rw [← G.add_assoc, undo]
  rfl

theorem rev : G.neg (dif G a b) = dif G b a := by
  symm
  apply (solve _ _ _ _).2
  have aux (x y : G.Carrier) : G.add (G.neg x) (G.add x y) = y := by
    rw [← G.add_assoc, G.add_comm (G.neg x), G.add_neg, G.zero_add]
  have h := aux (dif G a b) b
  rw [undo] at h
  exact h.symm

theorem swap : G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [G.add_assoc, ← G.add_assoc b, G.add_comm b c, G.add_assoc c, G.add_assoc]

theorem rect : dif G (dif G a b) (dif G c d) = dif G (dif G a c) (dif G b d) := by
  change G.add _ (G.neg (dif G c d)) = G.add _ (G.neg (dif G b d))
  rw [rev, rev]
  unfold dif
  rw [swap, swap G a (G.neg c), G.add_comm (G.neg b) (G.neg c)]

end

variable {D : Type} {S : UltraScale D} {M : CompleteUltraGroup S} {R : D}

theorem minus {r : D} {a b : M.grp.Carrier} (ha : M.inBall r a) (hb : M.inBall r b) :
    M.inBall r (dif M.grp a b) :=
  M.inBall_add _ _ _ ha (M.inBall_neg _ _ hb)

theorem flipB {r : D} {a b : M.grp.Carrier} (h : M.inBall r (dif M.grp a b)) :
    M.inBall r (dif M.grp b a) := by
  rw [← rev]
  exact M.inBall_neg _ _ h

theorem reach {r : D} {a b : M.grp.Carrier} (h : M.inBall r (dif M.grp a b))
    (hb : M.inBall r b) : M.inBall r a := by
  have t := M.inBall_add _ _ _ h hb
  rwa [undo] at t

theorem iso :
    (∀ (Rad : Type) (S : UltraScale Rad) (M : CompleteUltraGroup S) (R : Rad)
      (f : Ball M R → Ball M R),
      IsPerturbationOfId M R f →
      (∀ (r : Rad) (x y : Ball M R),
        M.inBall r (M.grp.add (f x).1 (M.grp.neg (f y).1)) ↔
        M.inBall r (M.grp.add x.1 (M.grp.neg y.1))) ∧
      (∀ x y : Ball M R, f x = f y → x = y) ∧
      (∀ y : Ball M R, ∃ x : Ball M R, f x = y) ∧
      (∀ W : Ball M R → Prop, BallOpen M R W ↔ BallOpen M R (fun x => W (f x)))) := by
  intro D S M R f hf
  let e (x : Ball M R) := dif M.grp (f x).1 x.1
  have he (r) (x y : Ball M R) (h : M.inBall r (dif M.grp x.1 y.1)) :
      M.inBall (S.step r) (dif M.grp (e x) (e y)) := hf.2 r x y h
  have hi (r) (x y : Ball M R) :
      M.inBall r (dif M.grp (f x).1 (f y).1) ↔ M.inBall r (dif M.grp x.1 y.1) := by
    have err (s) (h : M.inBall s (dif M.grp x.1 y.1)) :
        M.inBall (S.step s) (dif M.grp (dif M.grp (f x).1 (f y).1) (dif M.grp x.1 y.1)) := by
      rw [rect]
      exact he s x y h
    constructor
    · intro h
      have aux (n) : M.inBall (S.join r (iterStep S n R)) (dif M.grp x.1 y.1) := by
        induction n with
        | zero => exact M.inBall_mono _ (S.le_join_right r R) (minus x.2 y.2)
        | succ n ih =>
          exact reach (M.inBall_mono _ (S.step_join_le r (iterStep S n R)) (flipB (err _ ih)))
            (M.inBall_mono _ (S.le_join_left _ _) h)
      obtain ⟨k,hk⟩ := S.shrinking R r
      exact M.inBall_mono _ (S.join_le (S.le_refl r) hk) (aux k)
    · intro h
      exact reach (M.inBall_mono _ (S.step_le r) (err r h)) h
  have inj (x y) (h : f x = f y) : x = y := by
    apply Subtype.ext
    apply (cancel M.grp _ _).mp
    apply M.separated
    intro r
    apply (hi r x y).mp
    rw [h, (cancel _ _ _).mpr rfl]
    exact M.inBall_zero _
  have sur (y : Ball M R) : ∃ x, f x = y := by
    let T (x : Ball M R) : Ball M R := ⟨dif M.grp y.1 (e x), minus y.2 (minus (f x).2 x.2)⟩
    have ht (r) (x z : Ball M R) (h : M.inBall r (dif M.grp x.1 z.1)) :
        M.inBall (S.step r) (dif M.grp (T x).1 (T z).1) := by
      change M.inBall _ (dif _ (dif _ y.1 (e x)) (dif _ y.1 (e z)))
      rw [rect, (cancel _ y.1 y.1).mpr rfl]
      change M.inBall _ (M.grp.add M.grp.zero _)
      rw [M.grp.zero_add]
      exact M.inBall_neg _ _ (he _ _ _ h)
    let u : Nat → Ball M R := Nat.rec y (fun _ x => T x)
    have hu (n : Nat) : M.inBall (iterStep S n R) (dif M.grp (u (n+1)).1 (u n).1) := by
      induction n with
      | zero => exact minus (u 1).2 (u 0).2
      | succ n ih => exact ht _ (u (n+1)) (u n) ih
    obtain ⟨l,hl⟩ := M.complete R (fun n => (u n).1) hu
    let x : Ball M R := ⟨l, reach (b := (u 0).1) (hl 0) (u 0).2⟩
    have fix : (T x).1 = x.1 := by
      apply (cancel _ _ _).mp
      apply M.separated
      intro r
      obtain ⟨k,hk⟩ := S.shrinking R r
      apply M.inBall_mono _ (S.le_trans (S.step_le (iterStep S k R)) hk)
      rw [← chain M.grp _ (u (k+1)).1]
      exact M.inBall_add _ _ _ (ht _ x (u k) (hl k))
        (flipB (a := l) (b := (u (k+1)).1) (hl (k+1)))
    refine ⟨x, Subtype.ext ?_⟩
    have eq := (solve M.grp y.1 (e x) x.1).mp fix
    rw [M.grp.add_comm] at eq
    exact (undo M.grp (f x).1 x.1).symm.trans eq.symm
  refine ⟨hi, inj, sur, ?_⟩
  intro W
  constructor
  · intro h x hx
    obtain ⟨r,hr⟩ := h (f x) hx
    exact ⟨r,fun y hy => hr (f y) ((hi r y x).mpr hy)⟩
  · intro h x hx
    obtain ⟨a,rfl⟩ := sur x
    obtain ⟨r,hr⟩ := h a hx
    refine ⟨r, ?_⟩
    intro y
    obtain ⟨b,rfl⟩ := sur y
    exact fun hy => hr b ((hi r b a).mp hy)

theorem localOpen (G : TopAbGroup) (P V : G.grp.Carrier → Prop)
    (hv : G.IsOpen V) (hz : V G.grp.zero)
    (hs : ∀ x y, P x → V (dif G.grp y x) → P y) : G.IsOpen P := by
  let F (U : G.grp.Carrier → Prop) := G.IsOpen U ∧ ∀ x, U x → P x
  have eq : P = fun x => ∃ U, F U ∧ U x := by
    funext x
    apply propext
    constructor
    · intro hx
      refine ⟨fun y => V (G.grp.add (G.grp.neg x) y),
        ⟨G.isOpen_translate _ _ hv, ?_⟩, ?_⟩
      · intro y hy
        rw [G.grp.add_comm] at hy
        exact hs x y hx hy
      · change V (G.grp.add (G.grp.neg x) x)
        rw [G.grp.add_comm, G.grp.add_neg]
        exact hz
    · rintro ⟨U,hU,hx⟩
      exact hU.2 x hx
  rw [eq]
  exact G.isOpen_sUnion F (fun _ h => h.1)

theorem closedH (G : TopAbGroup) (H : G.grp.Carrier → Prop)
    (h : IsSubgroup G.grp H) (ho : G.IsOpen H) : IsClosed G H := by
  apply localOpen G _ H ho h.1
  intro x y hx hd hy
  apply hx
  have t := h.2.1 _ _ (h.2.2 _ hd) hy
  rwa [rev, undo] at t

theorem topo :
    ((∀ (G : TopAbGroup) (H : G.grp.Carrier → Prop),
        IsSubgroup G.grp H →
        (G.IsOpen H ↔ ∃ V, G.IsOpen V ∧ V G.grp.zero ∧ ∀ x, V x → H x)) ∧
     (∀ (G : TopAbGroup) (H : G.grp.Carrier → Prop),
        IsSubgroup G.grp H → G.IsOpen H → IsClosed G H) ∧
     (∀ (A J : TopAbGroup) (ι : A.grp.Carrier → J.grp.Carrier)
        (J0 : J.grp.Carrier → Prop),
        IsContinuousHom A J ι → IsSubgroup J.grp J0 → J.IsOpen J0 →
        IsSubgroup A.grp (fun a => J0 (ι a)) ∧
        A.IsOpen (fun a => J0 (ι a)) ∧
        IsClosed A (fun a => J0 (ι a)))) := by
  refine ⟨?_,closedH,?_⟩
  · intro G H h
    constructor
    · exact fun ho => ⟨H,ho,h.1,fun _ hx => hx⟩
    · rintro ⟨V,hv,hz,hs⟩
      apply localOpen G H V hv hz
      intro x y hx hd
      have t := h.2.1 _ _ (hs _ hd) hx
      rwa [undo] at t
  · intro A J i H hi h ho
    have iz : i A.grp.zero = J.grp.zero := by
      have t := hi.1 A.grp.zero A.grp.zero
      rw [A.grp.zero_add] at t
      exact ((solve J.grp _ _ _).mpr t).symm.trans (J.grp.add_neg _)
    have sub : IsSubgroup A.grp (fun x => H (i x)) := by
      refine ⟨(congrArg H iz).mpr h.1, ?_, ?_⟩
      · intro x y hx hy
        rw [hi.1]
        exact h.2.1 _ _ hx hy
      · intro x hx
        have t := hi.1 (A.grp.neg x) x
        rw [A.grp.add_comm, A.grp.add_neg, iz] at t
        rw [← (solve J.grp _ _ _).mpr t]
        unfold dif
        rw [J.grp.zero_add]
        exact h.2.2 _ hx
    exact ⟨sub,hi.2 H ho,closedH A _ sub (hi.2 H ho)⟩

theorem chartPart :
    (∀ (G : TopAbGroup) (Rad : Type) (S : UltraScale Rad) (M : CompleteUltraGroup S)
      (R r : Rad) (_hrR : S.le r R) (chart : LocalUltraChart G S M R),
      let A0 : G.grp.Carrier → Prop := fun g => ∃ hg : chart.U g, M.inBall r (chart.toBall g hg).1
      IsSubgroup G.grp A0 →
      (G.IsOpen A0 ∧ IsClosed G A0) ∧
      (∀ (ψ : Ball M r → G.grp.Carrier)
        (hψ_mem : ∀ x, A0 (ψ x))
        (_hψ_hom : ∀ x y : Ball M r,
          ψ ⟨M.grp.add x.1 y.1, M.inBall_add r x.1 y.1 x.2 y.2⟩ =
          G.grp.add (ψ x) (ψ y)),
        IsPerturbationOfId M r
          (fun x => ⟨(chart.toBall (ψ x) (hψ_mem x).1).1, (hψ_mem x).2⟩) →
        (∀ x y : Ball M r, ψ x = ψ y → x = y) ∧
        (∀ g : G.grp.Carrier, A0 g → ∃ x : Ball M r, ψ x = g) ∧
        (∀ V : G.grp.Carrier → Prop, G.IsOpen V → BallOpen M r (fun x => V (ψ x))) ∧
        (∀ W : Ball M r → Prop, BallOpen M r W →
          G.IsOpen (fun g => ∃ x : Ball M r, ψ x = g ∧ W x)))) := by
  intro G D S M R r hr c A hA
  have ho : G.IsOpen A := by
    apply c.cont_toBall (fun x => M.inBall r x.1)
    exact fun _ hx => ⟨r,fun _ hy => reach hy hx⟩
  refine ⟨⟨ho,closedH G A hA ho⟩,?_⟩
  intro p hp _ hf
  let f (x : Ball M r) : Ball M r := ⟨(c.toBall (p x) (hp x).1).1,(hp x).2⟩
  obtain ⟨_,inj,sur,op⟩ := iso D S M r f hf
  let up (x : Ball M r) : Ball M R := ⟨x.1,M.inBall_mono _ hr x.2⟩
  have pe (x) : c.ofBall (up (f x)) = p x := c.left_inv _ _
  have fe (x g) (hg : c.U g) (e : p x = g) : up (f x) = c.toBall g hg := by
    subst g
    rfl
  refine ⟨?_,?_,?_,?_⟩
  · intro x y h
    exact inj x y (Subtype.ext (congrArg (fun z : Ball M R => z.1) (fe x _ (hp y).1 h)))
  · rintro g ⟨hg,hm⟩
    obtain ⟨x,hx⟩ := sur ⟨(c.toBall g hg).1,hm⟩
    refine ⟨x,?_⟩
    rw [← pe x,hx]
    exact c.left_inv _ _
  · intro V hv
    have t : BallOpen M r (fun x => V (c.ofBall (up x))) := by
      intro x hx
      obtain ⟨s,hs⟩ := c.cont_ofBall V hv (up x) hx
      exact ⟨s,fun y hy => hs (up y) hy⟩
    have q := (op _).mp t
    simp only [pe] at q
    exact q
  · intro W hw
    let B (y : Ball M r) := ∃ x, f x = y ∧ W x
    have hb : BallOpen M r B := by
      apply (op B).mpr
      have eq : (fun x => B (f x)) = W := by
        funext x
        apply propext
        constructor
        · rintro ⟨y,hy,hw'⟩
          exact (congrArg W (inj y x hy)).mp hw'
        · exact fun h => ⟨x,rfl,h⟩
      rw [eq]
      exact hw
    let C (z : Ball M R) := ∃ h : M.inBall r z.1, B ⟨z.1,h⟩
    have hc : BallOpen M R C := by
      rintro z ⟨hz,hb'⟩
      obtain ⟨s,hs⟩ := hb ⟨z.1,hz⟩ hb'
      obtain ⟨k,hk⟩ := S.shrinking r s
      have low (n) : S.le (iterStep S n r) r := by
        induction n with
        | zero => exact S.le_refl _
        | succ n ih => exact S.le_trans (S.step_le _) ih
      refine ⟨iterStep S k r,?_⟩
      intro y hy
      have hm := reach (a := y.1) (M.inBall_mono _ (low k) hy) hz
      exact ⟨hm,hs ⟨y.1,hm⟩ (M.inBall_mono _ hk hy)⟩
    have eq : (fun g => ∃ x, p x = g ∧ W x) =
        fun g => ∃ hg : c.U g, C (c.toBall g hg) := by
      funext g
      apply propext
      constructor
      · rintro ⟨x,rfl,hx⟩
        exact ⟨(hp x).1,(hp x).2,x,rfl,hx⟩
      · rintro ⟨hg,hm,x,hx,hw'⟩
        refine ⟨x,?_,hw'⟩
        rw [← pe x,hx]
        exact c.left_inv _ _
    rw [eq]
    exact c.cont_toBall C hc

theorem sums (a b : Nat → Int) (n : Nat) (h : ∀ i, i ≤ n → a i = b i) :
    intSum a n = intSum b n := by
  induction n with
  | zero => exact h 0 (Nat.le_refl _)
  | succ n ih =>
    rw [intSum, intSum, ih (fun i hi => h i (by omega)), h _ (Nat.le_refl _)]

theorem coord {r : Nat} {x y : Ball psUltraGroup r} {s : Nat}
    (h : psUltraGroup.inBall s (psAbGroup.add x.1 (psAbGroup.neg y.1)))
    (i : Nat) (hi : i < s) : x.1 i = y.1 i := by
  have t : x.1 i + - y.1 i = 0 := h i hi
  omega

theorem concrete :
    ((∀ (r : Nat),
        (∀ k : Int, BallOpen psUltraGroup r (fun x => x.1 r = k)) ∧
        (∀ k : Int, ∃ x : Ball psUltraGroup r, x.1 r = k) ∧
        (∀ k1 k2 : Int, k1 ≠ k2 → ∀ x : Ball psUltraGroup r, ¬ (x.1 r = k1 ∧ x.1 r = k2)) ∧
        (¬ ∃ L : List Int, ∀ x : Ball psUltraGroup r, ∃ k, k ∈ L ∧ x.1 r = k)) ∧
     IsPerturbationOfId psUltraGroup 1 psQuadPerturb ∧
     (∃ x y : Ball psUltraGroup 1,
       (psQuadPerturb ⟨psAbGroup.add x.1 y.1, psUltraGroup.inBall_add 1 x.1 y.1 x.2 y.2⟩).1 ≠
       psAbGroup.add (psQuadPerturb x).1 (psQuadPerturb y).1)) := by
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro r
    have all (k : Int) : ∃ x : Ball psUltraGroup r, x.1 r = k := by
      refine ⟨⟨fun i => if i = r then k else 0,?_⟩,if_pos rfl⟩
      intro i hi
      exact if_neg (Nat.ne_of_lt hi)
    refine ⟨?_,all,?_,?_⟩
    · intro k x hx
      exact ⟨r+1,fun y hy => (coord (x := y) (y := x) hy r (Nat.lt_succ_self _)).trans hx⟩
    · intro a b hab x h
      exact hab (h.1.symm.trans h.2)
    · rintro ⟨L,hL⟩
      have bound (l : List Int) : ∃ b : Int, ∀ k, k ∈ l → k < b := by
        induction l with
        | nil => exact ⟨0,fun _ h => by cases h⟩
        | cons a l ih =>
          obtain ⟨b,hb⟩ := ih
          refine ⟨max (a+1) b,?_⟩
          intro k hk
          rcases List.mem_cons.mp hk with h | h
          · omega
          · have := hb k h
            omega
      obtain ⟨b,hb⟩ := bound L
      obtain ⟨x,hx⟩ := all b
      obtain ⟨k,hk,he⟩ := hL x
      exact (Int.lt_irrefl b) (by rw [← he,hx] at hk; exact hb b hk)
  · funext n
    change (0 : Int) + intSum (fun _ => (0 : Int) * 0) n = 0
    rw [Int.zero_add]
    induction n with
    | zero => rfl
    | succ n ih => rw [intSum,ih]; rfl
  · intro r x y h n hn
    change n < r + 1 at hn
    have hx : x.1 0 = 0 := x.2 0 (by omega)
    have hy : y.1 0 = 0 := y.2 0 (by omega)
    have eq : psMul x.1 x.1 n = psMul y.1 y.1 n := by
      apply sums
      intro i hi
      by_cases h0 : i = 0
      · subst i
        simp only [hx,hy,Int.zero_mul]
      by_cases he : i = n
      · subst i
        simp only [Nat.sub_self,hx,hy,Int.mul_zero]
      have t := coord (x := x) (y := y) h
      rw [t i (by omega), t (n-i) (by omega)]
    change (x.1 n + psMul x.1 x.1 n + -x.1 n) +
      -(y.1 n + psMul y.1 y.1 n + -y.1 n) = 0
    omega
  · let x : Ball psUltraGroup 1 := ⟨fun n => (n : Int),by
      intro i hi
      have : i = 0 := by omega
      subst i
      rfl⟩
    refine ⟨x,x,?_⟩
    intro h
    have t : (8 : Int) = 6 := congrArg (fun f : Nat → Int => f 2) h
    omega

end OMA.Aux_mo_470684

open OMA.Aux_mo_470684

theorem OMA.solution : type_of% @OMA.S_mo_470684.main := by
  exact ⟨iso,topo,chartPart,concrete⟩
