import OMAStatements.S_mo_235186
import Mathlib

-- Problem: mo-235186
-- Upstream: https://mathoverflow.net/questions/235186
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_235186

namespace P235186

instance iz (A : AbGrp) : Zero A.Carrier := ⟨A.zero⟩
instance ia (A : AbGrp) : Add A.Carrier := ⟨A.add⟩
instance ig (A : AbGrp) : Neg A.Carrier := ⟨A.neg⟩

instance acg (A : AbGrp) : AddCommGroup A.Carrier where
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero a := (A.add_comm _ _).trans (A.zero_add _)
  neg_add_cancel := A.add_left_neg
  add_comm := A.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem nsmul_eq (A : AbGrp) (n : ℕ) (x : A.Carrier) : A.nsmul n x = n • x := by
  induction n with
  | zero => exact (zero_nsmul x).symm
  | succ n ih =>
    show x + A.nsmul n x = _
    rw [ih, succ_nsmul']

def hm {A B : AbGrp} (f : AbHom A B) : A.Carrier →+ B.Carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

variable {G M : AbGrp}

theorem cext {c d : SymCocycle2 G M} (h : ∀ x y, c.f x y = d.f x y) : c = d := by
  cases c; cases d
  simp only [SymCocycle2.mk.injEq]
  funext x y; exact h x y

theorem coc (c : SymCocycle2 G M) (x y z : G.Carrier) :
    c.f y z + c.f x (y + z) = c.f (x + y) z + c.f x y := c.cocycle x y z
theorem c0 (c : SymCocycle2 G M) (x : G.Carrier) : c.f 0 x = 0 := c.norm_zero x
theorem c0' (c : SymCocycle2 G M) (x : G.Carrier) : c.f x 0 = 0 :=
  (c.sym _ _).trans (c.norm_zero x)

theorem rel_iff (c d : SymCocycle2 G M) : CohomExt1Rel G M c d ↔
    ∃ h : G.Carrier → M.Carrier, h 0 = 0 ∧ ∀ x y, c.f x y = d.f x y + (h x + h y - h (x + y)) := by
  constructor
  · rintro ⟨h, h0, hh⟩
    refine ⟨h, h0, fun x y => ?_⟩
    have e : c.f x y + -(d.f x y) = h x + h y + -(h (x + y)) := hh x y
    linear_combination (norm := abel) e
  · rintro ⟨h, h0, hh⟩
    refine ⟨h, h0, fun x y => ?_⟩
    show c.f x y + -(d.f x y) = h x + h y + -(h (x + y))
    linear_combination (norm := abel) hh x y

theorem mk_eq (c d : SymCocycle2 G M) : cohomExt1Mk c = cohomExt1Mk d ↔
    ∃ h : G.Carrier → M.Carrier, h 0 = 0 ∧ ∀ x y, c.f x y = d.f x y + (h x + h y - h (x + y)) := by
  rw [← rel_iff]
  constructor
  · intro e
    have e1 := Quot.eqvGen_exact e
    have eq : Equivalence (CohomExt1Rel G M) := by
      constructor
      · intro c; rw [rel_iff]; exact ⟨fun _ => 0, rfl, fun x y => by abel⟩
      · intro c d h
        rw [rel_iff] at h ⊢
        obtain ⟨h, h0, hh⟩ := h
        refine ⟨fun x => -h x, by simp [h0], fun x y => ?_⟩
        rw [hh]; dsimp only; abel
      · intro c d e h h'
        rw [rel_iff] at h h' ⊢
        obtain ⟨h, h0, hh⟩ := h
        obtain ⟨k, k0, kk⟩ := h'
        refine ⟨fun x => h x + k x, by simp [h0, k0], fun x y => ?_⟩
        rw [hh, kk]; dsimp only; abel
    exact (eq.eqvGen_iff).1 e1
  · exact fun h => Quot.sound h

theorem mk_eq' (c d : SymCocycle2 G M) (h : G.Carrier → M.Carrier)
    (hh : ∀ x y, c.f x y = d.f x y + (h x + h y - h (x + y))) : cohomExt1Mk c = cohomExt1Mk d := by
  rw [mk_eq]
  refine ⟨h, ?_, hh⟩
  have := hh 0 0
  rw [c0, c0, add_zero] at this
  linear_combination (norm := abel) -this

theorem four (c : SymCocycle2 G M) (a b u v : G.Carrier) :
    c.f (a + b) (u + v) + c.f a b + c.f u v = c.f a u + c.f b v + c.f (a + u) (b + v) := by
  have h1 := coc c a b (u + v)
  have h2 := coc c u b v
  have h3 := coc c b u v
  have h4 := coc c a u (b + v)
  rw [add_left_comm u b v] at h4
  rw [add_comm u b, c.sym u b] at h2
  linear_combination (norm := abel) -h1 - h2 + h3 + h4

def NN (c : SymCocycle2 G M) : ℕ → G.Carrier → M.Carrier
  | 0, _ => 0
  | k + 1, y => NN c k y + c.f y (k • y)

theorem NN_add (c : SymCocycle2 G M) (k : ℕ) (y z : G.Carrier) :
    NN c k (y + z) + k • c.f y z = NN c k y + NN c k z + c.f (k • y) (k • z) := by
  induction k with
  | zero => simp [NN, c0]
  | succ k ih =>
    have h := four c y z (k • y) (k • z)
    simp only [NN, succ_nsmul', nsmul_add] at *
    linear_combination (norm := abel) ih + h

theorem NN_rel (c d : SymCocycle2 G M) (h : G.Carrier → M.Carrier) (h0 : h 0 = 0)
    (hh : ∀ x y, c.f x y = d.f x y + (h x + h y - h (x + y))) (k : ℕ) (y : G.Carrier) :
    NN c k y = NN d k y + (k • h y - h (k • y)) := by
  induction k with
  | zero => simp [NN, h0]
  | succ k ih =>
    simp only [NN, succ_nsmul', ih, hh]
    abel

theorem NN_sum (c d : SymCocycle2 G M) (k : ℕ) (y : G.Carrier) :
    NN (symCocycle2Add G M c d) k y = NN c k y + NN d k y := by
  induction k with
  | zero => simp [NN]
  | succ k ih =>
    simp only [NN, ih]
    show _ + (c.f _ _ + d.f _ _) = _
    abel

theorem nsmul_mk (c : SymCocycle2 G M) (k : ℕ) : ∃ d : SymCocycle2 G M,
    (cohomExt1AbGrp G M).nsmul k (cohomExt1Mk c) = cohomExt1Mk d ∧ ∀ x y, d.f x y = k • c.f x y := by
  induction k with
  | zero => exact ⟨symCocycle2Zero G M, rfl, fun x y => (zero_nsmul _).symm⟩
  | succ k ih =>
    obtain ⟨d, h1, h2⟩ := ih
    refine ⟨symCocycle2Add G M c d, ?_, fun x y => ?_⟩
    · exact congrArg (cohomExt1Add G M (cohomExt1Mk c)) h1
    · show c.f x y + d.f x y = _
      rw [h2, succ_nsmul']

theorem pull_pull (φ χ : AbHom G G) (p : ℕ) (h : ∀ x, χ.toFun (φ.toFun x) = G.nsmul p x)
    (q : CohomExt1 G M) : (cohomExt1Pullback φ M).toFun ((cohomExt1Pullback χ M).toFun q) =
      (cohomExt1AbGrp G M).nsmul p q := by
  induction q using Quot.inductionOn with
  | _ c =>
  obtain ⟨d, h1, h2⟩ := nsmul_mk c p
  refine Eq.trans ?_ h1.symm
  refine mk_eq' _ _ (fun x => -NN c p x) fun x y => ?_
  show c.f (χ.toFun (φ.toFun x)) (χ.toFun (φ.toFun y)) = _
  rw [h, h, h2, nsmul_eq, nsmul_eq]
  linear_combination (norm := abel) -(NN_add c p x y)

theorem dext {p : ℕ} {G : PDivisibleGroup p} {u v : DieudonneMod p G}
    (h : ∀ n, u.level n = v.level n) : u = v := by
  cases u; cases v; congr; funext n; exact h n

theorem dns {p : ℕ} {G : PDivisibleGroup p} (k : ℕ) (u : DieudonneMod p G) (n : ℕ) :
    DieudonneMod.level ((dieudonneAbGrp p G).nsmul k u) n =
      (cohomExt1AbGrp G.G (zmodAbGrp (p ^ n) (Nat.pow_pos G.p_pos))).nsmul k (u.level n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (cohomExt1AbGrp G.G _).add (u.level n)
      (DieudonneMod.level ((dieudonneAbGrp p G).nsmul k u) n) = _
    rw [ih]; rfl

theorem part1 (p : Nat) (G : PDivisibleGroup p) (M : AbGrp) (n : Nat)
    (hM : ∀ m : M.Carrier, M.nsmul (p ^ n) m = M.zero)
    (f : AbHom G.G M) (x : G.G.Carrier) : f.toFun x = M.zero := by
  have hd : ∀ n : ℕ, ∀ x : G.G.Carrier, ∃ y : G.G.Carrier, (p ^ n) • y = x := by
    intro n
    induction n with
    | zero => exact fun x => ⟨x, by simp⟩
    | succ n ih =>
      intro x
      obtain ⟨y, hy⟩ := ih x
      obtain ⟨z, hz⟩ := G.divisible y
      rw [nsmul_eq] at hz
      exact ⟨z, by rw [pow_succ, mul_smul, hz, hy]⟩
  obtain ⟨y, rfl⟩ := hd n x
  have := hM (f.toFun y)
  rw [nsmul_eq] at this
  exact ((hm f).map_nsmul (p ^ n) y).trans this

theorem part2 (p : Nat) (G : PDivisibleGroup p) (ξ : DieudonneMod p G) :
      (dieudonneFrob p G).toFun ((dieudonneVersch p G).toFun ξ) =
        (dieudonneAbGrp p G).nsmul p ξ ∧
      (dieudonneVersch p G).toFun ((dieudonneFrob p G).toFun ξ) =
        (dieudonneAbGrp p G).nsmul p ξ := by
  constructor
  · apply dext; intro n
    rw [dns]
    exact pull_pull G.Frob G.Versch p G.versch_frob _
  · apply dext; intro n
    rw [dns]
    exact pull_pull G.Versch G.Frob p G.frob_versch _

theorem part3 (p : Nat) (A B C : PDivisibleGroup p)
      (f : AbHom A.G B.G) (g : AbHom B.G C.G) (hfg : IsShortExact f g)
      (hs : ∃ s : C.G.Carrier → B.G.Carrier, ∀ c, g.toFun (s c) = c)
      (M : AbGrp) (n : Nat) (hM : ∀ m : M.Carrier, M.nsmul (p ^ n) m = M.zero) :
      (∀ x y : CohomExt1 C.G M,
        (cohomExt1Pullback g M).toFun x = (cohomExt1Pullback g M).toFun y → x = y) ∧
      (∀ y : CohomExt1 B.G M,
        (cohomExt1Pullback f M).toFun y = cohomExt1Zero A.G M ↔
        ∃ x : CohomExt1 C.G M, (cohomExt1Pullback g M).toFun x = y) := by
  obtain ⟨fi, -, fe⟩ := hfg
  obtain ⟨s, hs0, hs⟩ : ∃ s : C.G.Carrier → B.G.Carrier, s 0 = 0 ∧ ∀ c, g.toFun (s c) = c := by
    obtain ⟨s, hs⟩ := hs
    refine ⟨fun x => s x - s 0, sub_self _, fun c => ?_⟩
    refine ((hm g).map_sub (s c) (s 0)).trans ?_
    show g.toFun (s c) - g.toFun (s 0) = c
    rw [hs, hs, sub_zero]
  have ga : ∀ x y, g.toFun (x + y) = g.toFun x + g.toFun y := g.map_add
  have fa : ∀ x y, f.toFun (x + y) = f.toFun x + f.toFun y := f.map_add
  have f0 : f.toFun 0 = 0 := (hm f).map_zero
  have g0 : g.toFun 0 = 0 := (hm g).map_zero
  have gf : ∀ a, g.toFun (f.toFun a) = 0 := fun a => (fe _).2 ⟨a, rfl⟩
  have key : ∀ b b', g.toFun b = g.toFun b' → ∃ a, b = b' + f.toFun a := by
    intro b b' h
    have : g.toFun (b - b') = 0 := by
      refine ((hm g).map_sub b b').trans ?_
      show g.toFun b - g.toFun b' = 0
      rw [h, sub_self]
    obtain ⟨a, ha⟩ := (fe _).1 this
    exact ⟨a, by rw [ha]; abel⟩
  constructor
  · intro x y
    induction x using Quot.inductionOn with
    | _ c1 =>
    induction y using Quot.inductionOn with
    | _ c2 =>
    intro h
    obtain ⟨h, h0, hh⟩ := (mk_eq _ _).1 h
    replace hh : ∀ x y, c1.f (g.toFun x) (g.toFun y) =
      c2.f (g.toFun x) (g.toFun y) + (h x + h y - h (x + y)) := hh
    have hA : ∀ a, h (f.toFun a) = 0 := by
      refine part1 p A M n hM ⟨fun a => h (f.toFun a), fun x y => ?_⟩
      show h (f.toFun (x + y)) = h (f.toFun x) + h (f.toFun y)
      have := hh (f.toFun x) (f.toFun y)
      rw [gf, gf, c0, c0, ← fa] at this
      linear_combination (norm := abel) this
    have hI : ∀ b b', g.toFun b = g.toFun b' → h b = h b' := by
      intro b b' e
      obtain ⟨a, rfl⟩ := key b b' e
      have := hh b' (f.toFun a)
      rw [gf, c0', c0', hA] at this
      linear_combination (norm := abel) this
    refine mk_eq' c1 c2 (fun x => h (s x)) fun x y => ?_
    have := hh (s x) (s y)
    rw [hs, hs] at this
    rw [this, hI (s (x + y)) (s x + s y) (by rw [ga, hs, hs, hs])]
  · intro y
    induction y using Quot.inductionOn with
    | _ c =>
    constructor
    · intro h
      obtain ⟨h, h0, hh⟩ := (mk_eq _ _).1 h
      replace hh : ∀ x y, c.f (f.toFun x) (f.toFun y) = 0 + (h x + h y - h (x + y)) := hh
      choose α hα using fun b => key b (s (g.toFun b)) (hs _).symm
      let K : B.G.Carrier → M.Carrier := fun b => c.f (s (g.toFun b)) (f.toFun (α b)) - h (α b)
      have hK : ∀ b, K b = c.f (s (g.toFun b)) (f.toFun (α b)) - h (α b) := fun _ => rfl
      have α0 : α 0 = 0 := by
        apply fi
        have := hα 0
        rw [g0, hs0, zero_add] at this
        exact this.symm.trans f0.symm
      have K0 : K 0 = 0 := by
        rw [hK, α0, f0, c0', h0, sub_zero]
      have αa : ∀ b a, α (b + f.toFun a) = α b + a := by
        intro b a
        apply fi
        show _ = f.toFun (α b + a)
        have h1 := hα (b + f.toFun a)
        have h2 := hα b
        rw [ga, gf, add_zero] at h1
        rw [fa]
        linear_combination (norm := abel) h2 - h1
      have Ka : ∀ b a, K (b + f.toFun a) = K b + c.f b (f.toFun a) - h a := by
        intro b a
        rw [hK, hK, αa, ga, gf, add_zero, fa]
        have h1 := coc c (s (g.toFun b)) (f.toFun (α b)) (f.toFun a)
        have h2 := hh (α b) a
        rw [← hα b] at h1
        linear_combination (norm := abel) h1 - h2
      let D : B.G.Carrier → B.G.Carrier → M.Carrier := fun x y => c.f x y + K x + K y - K (x + y)
      have hD : ∀ x y, D x y = c.f x y + K x + K y - K (x + y) := fun _ _ => rfl
      have Ds : ∀ x y, D x y = D y x := by
        intro x y
        rw [hD, hD, c.sym x y, add_comm x y]; abel
      have Da : ∀ b a b', D (b + f.toFun a) b' = D b b' := by
        intro b a b'
        rw [hD, hD, add_right_comm b, Ka, Ka]
        have h1 := coc c b (f.toFun a) b'
        have h2 := coc c b b' (f.toFun a)
        rw [add_comm b' (f.toFun a), c.sym b' (f.toFun a)] at h2
        linear_combination (norm := abel) h2 - h1
      have DI : ∀ b b' d d', g.toFun b = g.toFun b' → g.toFun d = g.toFun d' → D b d = D b' d' := by
        intro b b' d d' e e'
        obtain ⟨a, rfl⟩ := key _ _ e
        obtain ⟨a', rfl⟩ := key _ _ e'
        rw [Da, Ds, Da, Ds]
      refine ⟨cohomExt1Mk ⟨fun x y => D (s x) (s y), fun x y => Ds _ _, fun x => ?_,
        fun x y z => ?_⟩, ?_⟩
      · show D (s 0) (s x) = 0
        rw [hs0, hD, c0, K0, zero_add]; abel
      · show D (s y) (s z) + D (s x) (s (y + z)) = D (s (x + y)) (s z) + D (s x) (s y)
        rw [DI (s x) (s x) (s (y + z)) (s y + s z) rfl (by rw [ga, hs, hs, hs]),
          DI (s (x + y)) (s x + s y) (s z) (s z) (by rw [ga, hs, hs, hs]) rfl]
        simp only [hD]
        rw [add_assoc (s x)]
        linear_combination (norm := abel) coc c (s x) (s y) (s z)
      · refine mk_eq' _ c K fun x y => ?_
        show D (s (g.toFun x)) (s (g.toFun y)) = _
        rw [DI _ x _ y (hs _) (hs _), hD]; abel
    · rintro ⟨x, hx⟩
      rw [← hx]
      induction x using Quot.inductionOn with
      | _ d =>
      refine mk_eq' _ _ (fun _ => 0) fun x y => ?_
      show d.f (g.toFun (f.toFun x)) (g.toFun (f.toFun y)) = 0 + (0 + 0 - 0)
      rw [gf, c0]; abel

section Q
variable {p : ℕ} (hp : 0 < p)

theorem qrel (hp : 0 < p) (x y : ℕ × ℕ) : qpRel p x y ↔
    Int.fract ((x.1 : ℚ) / p ^ x.2) = Int.fract ((y.1 : ℚ) / p ^ y.2) := by
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have e : qpRel p x y ↔ Nat.ModEq (p ^ (x.2 + y.2)) (y.1 * p ^ x.2) (x.1 * p ^ y.2) :=
    ⟨fun h => Eq.symm h, fun h => Eq.symm h⟩
  rw [e, Nat.modEq_iff_dvd, Int.fract_eq_fract]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have hz' : (x.1 : ℚ) * p ^ y.2 - y.1 * p ^ x.2 = p ^ (x.2 + y.2) * z := by exact_mod_cast hz
    rw [pow_add] at hz'
    field_simp
    linear_combination hz'
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have : (x.1 : ℚ) * p ^ y.2 - y.1 * p ^ x.2 = p ^ (x.2 + y.2) * z := by
      rw [← hz, pow_add]; field_simp
    exact_mod_cast this

def fr (hp : 0 < p) : (qpModZpAbGrp p hp).Carrier → ℚ :=
  Quot.lift (fun x : ℕ × ℕ => Int.fract ((x.1 : ℚ) / p ^ x.2)) fun x y h => (qrel hp x y).1 h

theorem fr_inj {x y : (qpModZpAbGrp p hp).Carrier} (h : fr hp x = fr hp y) : x = y := by
  induction x using Quot.inductionOn with
  | _ x =>
  induction y using Quot.inductionOn with
  | _ y => exact Quot.sound ((qrel hp x y).2 h)

theorem fr_fr (x : (qpModZpAbGrp p hp).Carrier) : Int.fract (fr hp x) = fr hp x := by
  induction x using Quot.inductionOn with
  | _ x => exact Int.fract_fract _

theorem fr_add (x y : (qpModZpAbGrp p hp).Carrier) :
    fr hp (x + y) = Int.fract (fr hp x + fr hp y) := by
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  induction x using Quot.inductionOn with
  | _ x =>
  induction y using Quot.inductionOn with
  | _ y =>
  show Int.fract (((x.1 * p ^ y.2 + y.1 * p ^ x.2 : ℕ) : ℚ) / p ^ (x.2 + y.2)) =
    Int.fract (Int.fract ((x.1 : ℚ) / p ^ x.2) + Int.fract ((y.1 : ℚ) / p ^ y.2))
  have e : ((x.1 * p ^ y.2 + y.1 * p ^ x.2 : ℕ) : ℚ) / p ^ (x.2 + y.2) =
      (x.1 : ℚ) / p ^ x.2 + (y.1 : ℚ) / p ^ y.2 := by
    push_cast; rw [pow_add]; field_simp
  rw [e, Int.fract_eq_fract]
  refine ⟨⌊(x.1 : ℚ) / p ^ x.2⌋ + ⌊(y.1 : ℚ) / p ^ y.2⌋, ?_⟩
  simp only [Int.fract]; push_cast; ring

theorem fr_zero : fr hp 0 = 0 := by
  show Int.fract (((0 : ℕ) : ℚ) / p ^ 0) = 0
  simp

theorem fr_nsmul (k : ℕ) (x : (qpModZpAbGrp p hp).Carrier) :
    fr hp (k • x) = Int.fract (k * fr hp x) := by
  induction k with
  | zero => rw [zero_nsmul, fr_zero]; simp
  | succ k ih =>
    rw [succ_nsmul, fr_add, ih, Int.fract_eq_fract]
    refine ⟨-⌊k * fr hp x⌋, ?_⟩
    simp only [Int.fract]; push_cast; ring

def gg (hp : 0 < p) (n : ℕ) : (qpModZpAbGrp p hp).Carrier := Quot.mk (qpRel p) (1, n)

theorem fr_gg (n : ℕ) : fr hp (gg hp n) = Int.fract (1 / (p : ℚ) ^ n) := by
  show Int.fract (((1 : ℕ) : ℚ) / p ^ n) = _
  simp

theorem fr_jg (n j : ℕ) : fr hp (j • gg hp n) = Int.fract ((j : ℚ) / p ^ n) := by
  rw [fr_nsmul, fr_gg, Int.fract_eq_fract]
  refine ⟨-(j * ⌊1 / (p : ℚ) ^ n⌋), ?_⟩
  simp only [Int.fract]; push_cast; ring

theorem gg_tors (n : ℕ) : (p ^ n) • gg hp n = 0 := by
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  apply fr_inj hp
  rw [fr_jg, fr_zero]
  push_cast
  rw [div_self (pow_ne_zero _ hpq)]; simp

theorem tors (n : ℕ) (t : (qpModZpAbGrp p hp).Carrier) (h : (p ^ n) • t = 0) :
    ∃ j : ℕ, t = j • gg hp n := by
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have h1 := fr_nsmul hp (p ^ n) t
  rw [h, fr_zero] at h1
  have h2 := Int.floor_add_fract (((p ^ n : ℕ) : ℚ) * fr hp t)
  rw [← h1, add_zero] at h2
  have hn : 0 ≤ ((p ^ n : ℕ) : ℚ) * fr hp t := by
    rw [← fr_fr]; exact mul_nonneg (by positivity) (Int.fract_nonneg _)
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.2 hn)
  rw [hj] at h2
  refine ⟨j, fr_inj hp ?_⟩
  rw [fr_jg, ← fr_fr]
  congr 1
  push_cast at h2
  rw [h2]; field_simp

def car (hp : 0 < p) (x y : (qpModZpAbGrp p hp).Carrier) : ℤ := ⌊fr hp x + fr hp y⌋

theorem car_eq (x y : (qpModZpAbGrp p hp).Carrier) :
    (car hp x y : ℚ) = fr hp x + fr hp y - fr hp (x + y) := by
  rw [fr_add, car, Int.fract]; ring

def carC (M : AbGrp) (m : M.Carrier) : SymCocycle2 (qpModZpAbGrp p hp) M where
  f x y := car hp x y • m
  sym x y := by rw [car, car, add_comm]
  norm_zero x := by
    have : car hp 0 x = 0 := by
      have := car_eq hp 0 x
      rw [fr_zero, zero_add, zero_add, sub_self] at this
      exact_mod_cast this
    show car hp 0 x • m = 0
    rw [this, zero_smul]
  cocycle x y z := by
    show car hp y z • m + car hp x (y + z) • m = car hp (x + y) z • m + car hp x y • m
    rw [← add_smul, ← add_smul]
    congr 1
    have : (car hp y z : ℚ) + car hp x (y + z) = car hp (x + y) z + car hp x y := by
      simp only [car_eq, add_assoc]; ring
    exact_mod_cast this

theorem NN_car (M : AbGrp) (m : M.Carrier) (k : ℕ) (y : (qpModZpAbGrp p hp).Carrier) :
    ∃ z : ℤ, NN (carC hp M m) k y = z • m ∧ (z : ℚ) = k * fr hp y - fr hp (k • y) := by
  induction k with
  | zero => exact ⟨0, by simp [NN], by rw [zero_nsmul, fr_zero]; simp⟩
  | succ k ih =>
    obtain ⟨z, h1, h2⟩ := ih
    refine ⟨z + car hp y (k • y), ?_, ?_⟩
    · rw [add_smul, ← h1]; rfl
    · push_cast
      rw [h2, car_eq, succ_nsmul']; ring

theorem NN_one (hp2 : 2 ≤ p) (M : AbGrp) (n : ℕ) (hM : ∀ m : M.Carrier, (p ^ n) • m = 0)
    (m : M.Carrier) : NN (carC hp M m) (p ^ n) (gg hp n) = m := by
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  obtain ⟨z, h1, h2⟩ := NN_car hp M m (p ^ n) (gg hp n)
  rw [h1]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := hM m
    rw [pow_zero, one_nsmul] at this
    rw [this, smul_zero]
  · rw [gg_tors, fr_zero, fr_gg, Int.fract_eq_self.2] at h2
    · push_cast at h2
      rw [mul_one_div, div_self (pow_ne_zero _ hpq), sub_zero] at h2
      have : z = 1 := by exact_mod_cast h2
      rw [this, one_smul]
    · refine ⟨by positivity, ?_⟩
      have : (1 : ℚ) < p ^ n := one_lt_pow₀ (by exact_mod_cast hp2) (by omega)
      rw [div_lt_one (by positivity)]; exact this

def phi (M : AbGrp) (n : ℕ) (hM : ∀ m : M.Carrier, (p ^ n) • m = 0) :
    AbHom (cohomExt1AbGrp (qpModZpAbGrp p hp) M) M where
  toFun := Quot.lift (fun c => NN c (p ^ n) (gg hp n)) (by
    intro c d h
    obtain ⟨h, h0, hh⟩ := (rel_iff c d).1 h
    show NN c (p ^ n) (gg hp n) = NN d (p ^ n) (gg hp n)
    rw [NN_rel c d h h0 hh, gg_tors, h0, hM]; abel)
  map_add a b := by
    induction a using Quot.inductionOn with
    | _ a =>
    induction b using Quot.inductionOn with
    | _ b => exact NN_sum a b _ _

def psi (M : AbGrp) : AbHom M (cohomExt1AbGrp (qpModZpAbGrp p hp) M) where
  toFun m := cohomExt1Mk (carC hp M m)
  map_add x y := congrArg cohomExt1Mk (cext fun a b => zsmul_add x y (car hp a b))

theorem divp (n : ℕ) (x : (qpModZpAbGrp p hp).Carrier) : ∃ y, (p ^ n) • y = x := by
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  induction x using Quot.inductionOn with
  | _ x =>
  refine ⟨Quot.mk _ (x.1, x.2 + n), fr_inj hp ?_⟩
  refine (fr_nsmul hp (p ^ n) (Quot.mk _ (x.1, x.2 + n))).trans ?_
  show Int.fract (((p ^ n : ℕ) : ℚ) * Int.fract ((x.1 : ℚ) / p ^ (x.2 + n))) =
    Int.fract ((x.1 : ℚ) / p ^ x.2)
  rw [Int.fract_eq_fract]
  refine ⟨-(p ^ n * ⌊(x.1 : ℚ) / p ^ (x.2 + n)⌋), ?_⟩
  have e : (x.1 : ℚ) / p ^ x.2 = p ^ n * ((x.1 : ℚ) / p ^ (x.2 + n)) := by
    rw [pow_add]; field_simp
  rw [e]
  simp only [Int.fract]; push_cast; ring

theorem phi_inj (M : AbGrp) (n : ℕ) (hM : ∀ m : M.Carrier, (p ^ n) • m = 0)
    (c : SymCocycle2 (qpModZpAbGrp p hp) M) (h : NN c (p ^ n) (gg hp n) = 0) :
    cohomExt1Mk c = cohomExt1Zero _ M := by
  have ad : ∀ y z, NN c (p ^ n) (y + z) =
      NN c (p ^ n) y + NN c (p ^ n) z + c.f ((p ^ n) • y) ((p ^ n) • z) := by
    intro y z
    have := NN_add c (p ^ n) y z
    rwa [hM, add_zero] at this
  have N0 : NN c (p ^ n) 0 = 0 := by
    have := ad 0 0
    rw [smul_zero, c0, add_zero, add_zero] at this
    linear_combination (norm := abel) -this
  have hj : ∀ j : ℕ, NN c (p ^ n) (j • gg hp n) = 0 := by
    intro j
    induction j with
    | zero => rw [zero_nsmul, N0]
    | succ j ih => rw [succ_nsmul, ad, ih, h, gg_tors, c0']; abel
  have hI : ∀ y z, (p ^ n) • y = (p ^ n) • z → NN c (p ^ n) y = NN c (p ^ n) z := by
    intro y z e
    obtain ⟨j, hj'⟩ := tors hp n (y - z) (by rw [smul_sub, e, sub_self])
    have : y = z + j • gg hp n := by rw [← hj']; abel
    rw [this, ad, hj, smul_comm, gg_tors, smul_zero, c0']; abel
  choose r hr using divp hp n
  refine mk_eq' _ _ (fun x => -NN c (p ^ n) (r x)) fun x y => ?_
  show c.f x y = 0 + _
  have h1 := ad (r x) (r y)
  rw [hI (r x + r y) (r (x + y)) (by rw [smul_add, hr, hr, hr]), hr, hr] at h1
  linear_combination (norm := abel) -h1

theorem phipsi (hp2 : 2 ≤ p) (M : AbGrp) (n : ℕ) (hM : ∀ m : M.Carrier, (p ^ n) • m = 0)
    (m : M.Carrier) : (phi hp M n hM).toFun ((psi hp M).toFun m) = m := NN_one hp hp2 M n hM m

theorem psiphi (hp2 : 2 ≤ p) (M : AbGrp) (n : ℕ) (hM : ∀ m : M.Carrier, (p ^ n) • m = 0)
    (x : (cohomExt1AbGrp (qpModZpAbGrp p hp) M).Carrier) :
    (psi hp M).toFun ((phi hp M n hM).toFun x) = x := by
  have inj : ∀ x, hm (phi hp M n hM) x = 0 → x = 0 := by
    intro x
    induction x using Quot.inductionOn with
    | _ c => exact fun h => phi_inj hp M n hM c h
  exact (injective_iff_map_eq_zero (hm (phi hp M n hM))).2 inj (phipsi hp hp2 M n hM _)

end Q

theorem zval (m : ℕ) (h : 0 < m) (k : ℕ) (x : (zmodAbGrp m h).Carrier) :
    Fin.val (n := m) (k • x) = (k * Fin.val (n := m) x) % m := by
  induction k with
  | zero => rw [zero_nsmul, zero_mul, Nat.zero_mod]; rfl
  | succ k ih =>
    rw [succ_nsmul]
    show (Fin.val (n := m) (k • x) + Fin.val (n := m) x) % m = _
    rw [ih, Nat.mod_add_mod, Nat.succ_mul]

theorem zkill (m : ℕ) (h : 0 < m) (x : (zmodAbGrp m h).Carrier) : m • x = 0 := by
  apply Fin.ext (n := m)
  rw [zval, Nat.mul_mod_right]; rfl

theorem pext {p : ℕ} {hp : 0 < p} {u v : PadicInt p hp} (h : ∀ n, u.seq n = v.seq n) : u = v := by
  cases u; cases v; congr; funext n; exact h n

theorem lim (p : ℕ) (hp : 0 < p) (G : PDivisibleGroup p)
    (φ : ∀ n, AbHom (cohomExt1AbGrp G.G (zmodAbGrp (p ^ n) (Nat.pow_pos hp)))
      (zmodAbGrp (p ^ n) (Nat.pow_pos hp)))
    (ψ : ∀ n, AbHom (zmodAbGrp (p ^ n) (Nat.pow_pos hp))
      (cohomExt1AbGrp G.G (zmodAbGrp (p ^ n) (Nat.pow_pos hp))))
    (l : ∀ n x, (ψ n).toFun ((φ n).toFun x) = x) (r : ∀ n x, (φ n).toFun ((ψ n).toFun x) = x)
    (hc : ∀ n x, (cohomExt1Pushforward G.G (zmodStepProj p hp n)).toFun ((ψ (n + 1)).toFun x) =
      (ψ n).toFun ((zmodStepProj p hp n).toFun x)) :
    ∃ (Φ : AbHom (dieudonneAbGrp p G) (padicIntAbGrp p hp))
      (Ψ : AbHom (padicIntAbGrp p hp) (dieudonneAbGrp p G)),
        (∀ x, Ψ.toFun (Φ.toFun x) = x) ∧ (∀ y, Φ.toFun (Ψ.toFun y) = y) := by
  refine ⟨⟨fun x => ⟨fun n => (φ n).toFun (x.level n), fun n => ?_⟩, fun x y => ?_⟩,
    ⟨fun y => ⟨fun n => (ψ n).toFun (y.seq n), fun n => ?_⟩, fun x y => ?_⟩, fun x => ?_, fun y => ?_⟩
  · have h1 := hc n ((φ (n + 1)).toFun (x.level (n + 1)))
    have h2 := ((congrArg (cohomExt1Pushforward G.G (zmodStepProj p hp n)).toFun
      (l (n + 1) (x.level (n + 1)))).trans (x.compat n)).symm.trans h1
    exact (r n _).symm.trans (congrArg (φ n).toFun h2).symm
  · exact pext fun n => (φ n).map_add _ _
  · exact (hc n _).trans (congrArg _ (y.compat n))
  · exact dext fun n => (ψ n).map_add _ _
  · exact dext fun n => l n _
  · exact pext fun n => r n _

theorem pull_id (φ : AbHom G G) (h : ∀ x, φ.toFun x = x) (q : CohomExt1 G M) :
    (cohomExt1Pullback φ M).toFun q = q := by
  induction q using Quot.inductionOn with
  | _ c =>
  refine congrArg cohomExt1Mk (cext fun x y => ?_)
  show c.f (φ.toFun x) (φ.toFun y) = _
  rw [h, h]

theorem part4 (p : ℕ) (hp : 2 ≤ p) (hp0 : 0 < p) :
      (∀ n : Nat,
        ∃ (φ : AbHom (cohomExt1AbGrp (qpModZpAbGrp p hp0) (zmodAbGrp (p ^ n) (Nat.pow_pos hp0)))
                     (zmodAbGrp (p ^ n) (Nat.pow_pos hp0)))
          (ψ : AbHom (zmodAbGrp (p ^ n) (Nat.pow_pos hp0))
                     (cohomExt1AbGrp (qpModZpAbGrp p hp0) (zmodAbGrp (p ^ n) (Nat.pow_pos hp0)))),
          (∀ x, ψ.toFun (φ.toFun x) = x) ∧ (∀ y, φ.toFun (ψ.toFun y) = y)) ∧
      (∃ (Φ : AbHom (dieudonneAbGrp p (qpModZpPDiv p hp0)) (padicIntAbGrp p hp0))
         (Ψ : AbHom (padicIntAbGrp p hp0) (dieudonneAbGrp p (qpModZpPDiv p hp0))),
        (∀ x, Ψ.toFun (Φ.toFun x) = x) ∧ (∀ y, Φ.toFun (Ψ.toFun y) = y) ∧
        (∀ x, (dieudonneFrob p (qpModZpPDiv p hp0)).toFun x = x) ∧
        (∀ x, (dieudonneVersch p (qpModZpPDiv p hp0)).toFun x =
              (dieudonneAbGrp p (qpModZpPDiv p hp0)).nsmul p x)) ∧
      (∃ (Φ : AbHom (dieudonneAbGrp p (muPInftyPDiv p hp0)) (padicIntAbGrp p hp0))
         (Ψ : AbHom (padicIntAbGrp p hp0) (dieudonneAbGrp p (muPInftyPDiv p hp0))),
        (∀ x, Ψ.toFun (Φ.toFun x) = x) ∧ (∀ y, Φ.toFun (Ψ.toFun y) = y) ∧
        (∀ x, (dieudonneFrob p (muPInftyPDiv p hp0)).toFun x =
              (dieudonneAbGrp p (muPInftyPDiv p hp0)).nsmul p x) ∧
        (∀ x, (dieudonneVersch p (muPInftyPDiv p hp0)).toFun x = x)) ∧
      (∃ z : PadicInt p hp0, z ≠ (padicIntAbGrp p hp0).zero) := by
  have hc : ∀ n x, (cohomExt1Pushforward (qpModZpAbGrp p hp0) (zmodStepProj p hp0 n)).toFun
      ((psi hp0 (zmodAbGrp (p ^ (n + 1)) (Nat.pow_pos hp0))).toFun x) =
      (psi hp0 (zmodAbGrp (p ^ n) (Nat.pow_pos hp0))).toFun ((zmodStepProj p hp0 n).toFun x) :=
    fun n x => congrArg cohomExt1Mk (cext fun a b =>
      (hm (zmodStepProj p hp0 n)).map_zsmul (car hp0 a b) x)
  have l := fun n => psiphi hp0 hp (zmodAbGrp (p ^ n) (Nat.pow_pos hp0)) n (zkill _ _)
  have r := fun n => phipsi hp0 hp (zmodAbGrp (p ^ n) (Nat.pow_pos hp0)) n (zkill _ _)
  refine ⟨fun n => ⟨_, _, l n, r n⟩, ?_, ?_, ?_⟩
  · obtain ⟨Φ, Ψ, h1, h2⟩ := lim p hp0 (qpModZpPDiv p hp0) _ _ l r hc
    have hF : ∀ x, (dieudonneFrob p (qpModZpPDiv p hp0)).toFun x = x :=
      fun x => dext fun n => pull_id _ (fun _ => rfl) _
    exact ⟨Φ, Ψ, h1, h2, hF, fun x => (hF _).symm.trans (part2 p _ x).1⟩
  · obtain ⟨Φ, Ψ, h1, h2⟩ := lim p hp0 (muPInftyPDiv p hp0) _ _ l r hc
    have hV : ∀ x, (dieudonneVersch p (muPInftyPDiv p hp0)).toFun x = x :=
      fun x => dext fun n => pull_id _ (fun _ => rfl) _
    exact ⟨Φ, Ψ, h1, h2, fun x => (hV _).symm.trans (part2 p _ x).2, hV⟩
  · refine ⟨⟨fun n => ⟨1 % p ^ n, Nat.mod_lt _ (Nat.pow_pos hp0)⟩, fun n => ?_⟩, fun h => ?_⟩
    · exact Fin.ext (Nat.mod_mod_of_dvd _ ⟨p, pow_succ p n⟩)
    · have h1 := congrArg (fun z : PadicInt p hp0 => Fin.val (n := p ^ 1) (z.seq 1)) h
      have h2 : 1 % p ^ 1 = 0 := h1
      rw [pow_one, Nat.mod_eq_of_lt (by omega)] at h2
      exact one_ne_zero h2

end P235186

theorem OMA.solution : type_of% @OMA.S_mo_235186.main :=
  ⟨P235186.part1, P235186.part2, P235186.part3, fun p hp => P235186.part4 p hp (by omega)⟩
