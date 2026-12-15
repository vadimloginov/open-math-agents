import OMAStatements.S_mo_275514
import Mathlib

-- Problem: mo-275514
-- Upstream: https://mathoverflow.net/questions/275514
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_275514
open OMA.S_mo_275514
variable {G H E : Grp}

lemma left (G : Grp) (a b : G.Carrier) : G.mul (G.inv a) (G.mul a b) = b := by
  rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul]

lemma lc (G : Grp) (a : G.Carrier) {b c} (h : G.mul a b = G.mul a c) : b = c := by
  simpa only [left] using congrArg (G.mul (G.inv a)) h

lemma unitR (G : Grp) (a : G.Carrier) : G.mul a G.one = a := by
  apply lc G (G.inv a)
  rw [left, G.inv_mul_cancel]

lemma rightInv (G : Grp) (a : G.Carrier) : G.mul a (G.inv a) = G.one := by
  apply lc G (G.inv a)
  rw [left, unitR]

lemma rc (G : Grp) (a : G.Carrier) {b c} (h : G.mul b a = G.mul c a) : b = c := by
  simpa only [G.mul_assoc, rightInv, unitR] using congrArg (fun x => G.mul x (G.inv a)) h

lemma mo (f : GrpHom G H) : f.toFun G.one = H.one := by
  apply rc H (f.toFun G.one)
  rw [← f.map_mul, G.one_mul, H.one_mul]

lemma mi (f : GrpHom G H) (a) : f.toFun (G.inv a) = H.inv (f.toFun a) := by
  apply rc H (f.toFun a)
  rw [← f.map_mul, G.inv_mul_cancel, mo, H.inv_mul_cancel]

def act (G : Grp) (a x b : G.Carrier) := G.mul a (G.mul x (G.inv b))

lemma compose (G : Grp) (a b d x y : G.Carrier) :
    G.mul (act G a x b) (act G b y d) = act G a (G.mul x y) d := by
  simp only [act, G.mul_assoc, left]

variable (p : CentralExt H E)

lemma proj (z : Bool) : p.pi.toFun (p.iota.toFun z) = H.one :=
  (p.exact _).2 ⟨z,rfl⟩

lemma diff {x y : E.Carrier} (h : p.pi.toFun y = p.pi.toFun x) :
    ∃ b : Bool, y = E.mul (p.iota.toFun b) x := by
  obtain ⟨b,hb⟩ := (p.exact (E.mul y (E.inv x))).1 (by
    rw [p.pi.map_mul, mi, h, rightInv])
  exact ⟨b, by rw [hb, E.mul_assoc, E.inv_mul_cancel, unitR]⟩

lemma combine (a b : Bool) (x : E.Carrier) :
    E.mul (p.iota.toFun a) (E.mul (p.iota.toFun b) x) =
    E.mul (p.iota.toFun (xor a b)) x := by
  erw [← E.mul_assoc, ← p.iota.map_mul]; rfl

lemma swap (a : Bool) (x y : E.Carrier) :
    E.mul x (E.mul (p.iota.toFun a) y) = E.mul (p.iota.toFun a) (E.mul x y) := by
  erw [← E.mul_assoc, ← p.central, E.mul_assoc]

lemma four {x y z u v w : E.Carrier} {a b c d : Bool}
    (hy : E.mul y z = E.mul (p.iota.toFun a) v)
    (hu : E.mul u z = E.mul (p.iota.toFun b) w)
    (hv : E.mul x v = E.mul (p.iota.toFun c) w)
    (hx : E.mul x y = E.mul (p.iota.toFun d) u) :
    xor (xor a b) (xor c d) = false := by
  have h := E.mul_assoc x y z
  rw [hx, E.mul_assoc, hu, combine, hy, swap, hv, combine] at h
  exact (show ∀ i j k l : Bool, xor l j = xor i k →
    xor (xor i j) (xor k l) = false by decide) a b c d (p.iota_inj _ _ (rc E w h))

lemma adjust {x y z : E.Carrier} {a : Bool}
    (h : E.mul x y = E.mul (p.iota.toFun a) z) (i j : Bool) :
    E.mul (E.mul (p.iota.toFun i) x) (E.mul (p.iota.toFun j) y) =
    E.mul (p.iota.toFun (xor i (xor j a))) z := by
  rw [E.mul_assoc, swap, h, combine p j a, combine]

lemma compareLift {x y z X Y Z : E.Carrier} {a b i j k : Bool}
    (h : E.mul x y = E.mul (p.iota.toFun a) z)
    (h' : E.mul X Y = E.mul (p.iota.toFun b) Z)
    (hi : X = E.mul (p.iota.toFun i) x) (hj : Y = E.mul (p.iota.toFun j) y)
    (hk : Z = E.mul (p.iota.toFun k) z) :
    xor a b = xor (xor j k) i := by
  rw [hi, hj, hk, adjust p h, combine] at h'
  exact (show ∀ a b i j k : Bool, xor i (xor j a) = xor b k →
    xor a b = xor (xor j k) i by decide) a b i j k (p.iota_inj _ _ (rc E z h'))

lemma fixLift {x y z : E.Carrier} {a i j k : Bool}
    (h : E.mul x y = E.mul (p.iota.toFun a) z) (e : a = xor (xor j k) i) :
    E.mul (E.mul (p.iota.toFun i) x) (E.mul (p.iota.toFun j) y) =
    E.mul (p.iota.toFun k) z := by
  rw [adjust p h, e, (show ∀ i j k : Bool, xor i (xor j (xor (xor j k) i)) = k by decide)]

lemma zeroLift (x y z : E.Carrier) (h : E.mul x y = z) :
    E.mul x y = E.mul (p.iota.toFun false) z := by
  change _ = E.mul (p.iota.toFun Z2Grp.one) z
  rw [mo, E.one_mul, h]

lemma same {U : Cover} {g : CechCocycle U H} {t t' c c'}
    (h : IsLiftObstruction p U g t c) (h' : IsLiftObstruction p U g t' c') :
    Cech2Cohomologous U c c' := by
  choose b hb using fun i j (e : U.ov2 i j) =>
    diff p ((h'.1 i j e).trans (h.1 i j e).symm)
  exact ⟨b, fun i j k e => compareLift p (h.2 i j k e) (h'.2 i j k e)
    (hb i j _) (hb j k _) (hb i k _)⟩

lemma sections {s s' w w'} (h : IsSchreierCocycle p s w)
    (h' : IsSchreierCocycle p s' w') : Grp2Cohomologous H w w' := by
  choose b hb using fun i => diff p ((h'.1 i).trans (h.1 i).symm)
  exact ⟨b, fun i j => compareLift p (h.2 i j) (h'.2 i j)
    (hb i) (hb j) (hb _)⟩

def signQ : Bool → Q8
  | false => .p1
  | true => .m1

def quotientQ : Q8 → Bool × Bool
  | .p1 | .m1 => (false,false)
  | .pi | .mi => (true,false)
  | .pj | .mj => (false,true)
  | .pk | .mk => (true,true)

def secQ : Bool × Bool → Q8
  | (false,false) => .p1
  | (true,false) => .pi
  | (false,true) => .pj
  | (true,true) => .pk

def quaternionExt : CentralExt V4Grp Q8Grp where
  iota := ⟨signQ, by rintro (_|_) (_|_) <;> rfl⟩
  pi := ⟨quotientQ, by intro x y; cases x <;> cases y <;> rfl⟩
  iota_inj := by rintro (_|_) (_|_) h <;> first | rfl | contradiction
  pi_surj := by
    intro x
    exact ⟨secQ x, by rcases x with ⟨_|_,_|_⟩ <;> rfl⟩
  exact := by
    intro x
    change quotientQ x = (false,false) ↔ ∃ z : Bool, signQ z = x
    cases x <;> decide
  central := by rintro (_|_) x <;> cases x <;> rfl

lemma secGood : IsSchreierCocycle quaternionExt secQ w2Gamma3 := by
  constructor
  · rintro ⟨_|_,_|_⟩ <;> rfl
  · rintro ⟨_|_,_|_⟩ ⟨_|_,_|_⟩ <;> rfl

lemma detAct (f : GrpHom G Z2Grp) (a x b : G.Carrier) :
    f.toFun (act G a x b) = false ↔ f.toFun x = xor (f.toFun a) (f.toFun b) := by
  unfold act
  rw [f.map_mul, f.map_mul, mi]
  exact (show ∀ i j k : Bool, xor i (xor j k) = false ↔ j = xor i k by decide)
    (f.toFun a) (f.toFun x) (f.toFun b)

end OMA.Aux_mo_275514

open OMA.S_mo_275514 OMA.Aux_mo_275514

theorem OMA.solution : type_of% @OMA.S_mo_275514.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro G f ⟨r, hr⟩ U g
    constructor
    · intro i j k e
      exact (f.map_mul _ _).symm.trans (congrArg f.toFun (g.cocycle i j k e))
    constructor
    · rintro ⟨g', ⟨a, ha⟩, h⟩
      refine ⟨fun i => f.toFun (a i), fun i j e => (detAct f _ _ _).mp ?_⟩
      unfold act
      rw [← ha, h]
    · rintro ⟨b,hb⟩
      have sur : ∀ t : Bool, ∃ x, f.toFun x = t := by
        rintro (_|_)
        · exact ⟨G.one, mo f⟩
        · exact ⟨r,hr⟩
      choose a ha using fun i => sur (b i)
      refine ⟨⟨fun i j e => act G (a i) (g.val i j e) (a j), ?_⟩,
        ⟨a, fun _ _ _ => rfl⟩, ?_⟩
      · intro i j k e
        rw [compose, g.cocycle i j k e]
      · intro i j e
        apply (detAct f _ _ _).mpr
        rw [ha, ha]
        exact hb i j e
  · rintro ⟨b,h⟩
    exact (show ∀ a b c : Bool, false = xor a b → false = xor b c →
      true = xor a c → False by decide) (b (0 : Fin 3)) (b (1 : Fin 3)) (b (2 : Fin 3))
      (h (0 : Fin 3) (1 : Fin 3) trivial) (h (1 : Fin 3) (2 : Fin 3) trivial) (h (0 : Fin 3) (2 : Fin 3) trivial)
  · intro H E p U g t c h
    refine ⟨?_, fun _ _ h' => same p h h', ?_, ⟨?_,?_⟩, ?_⟩
    · intro i j k l e
      obtain ⟨a,b,d,f⟩ := U.ov4_sub i j k l e
      exact four p (h.2 _ _ _ a) (h.2 _ _ _ b) (h.2 _ _ _ d) (h.2 _ _ _ f)
    · rintro g' t' c' ⟨a,ha⟩ h'
      choose b hb using fun i => p.pi_surj (a i)
      refine same p (t := fun i j e => act E (b i) (t i j e) (b j)) ⟨?_,?_⟩ h'
      · intro i j e
        unfold act
        rw [p.pi.map_mul, p.pi.map_mul, mi, hb, hb, h.1, ha]
      · intro i j k e
        rw [compose, h.2 i j k e]
        unfold act
        erw [E.mul_assoc (p.iota.toFun (c i j k e)), swap p (c i j k e)]
    · rintro ⟨s,hs⟩
      obtain ⟨b,hb⟩ := same p h (t' := s.val) (c' := fun _ _ _ _ => false)
        ⟨hs, fun i j k e => zeroLift p _ _ _ (s.cocycle i j k e)⟩
      exact ⟨b, fun i j k e => by simpa only [Bool.xor_false] using hb i j k e⟩
    · rintro ⟨b,hb⟩
      refine ⟨⟨fun i j e => E.mul (p.iota.toFun (b i j e)) (t i j e),
        fun i j k e => fixLift p (h.2 i j k e) (hb i j k e)⟩, ?_⟩
      intro i j e
      change p.pi.toFun (E.mul _ _) = _
      rw [p.pi.map_mul, proj, H.one_mul, h.1]
    · intro V φ
      exact ⟨fun i j e => h.1 _ _ (φ.map_ov2 i j e),
        fun i j k e => h.2 _ _ _ (φ.map_ov3 i j k e)⟩
  · intro H E p s w h
    refine ⟨?_, fun _ _ h' => sections p h h', ⟨?_,?_⟩, ?_⟩
    · intro x y z
      have m := h.2 (H.mul x y) z
      rw [H.mul_assoc] at m
      exact four p (h.2 y z) m (h.2 x (H.mul y z)) (h.2 x y)
    · rintro ⟨f,hf⟩
      obtain ⟨b,hb⟩ := sections p h (s' := f.toFun) (w' := fun _ _ => false)
        ⟨hf, fun i j => zeroLift p _ _ _ (f.map_mul i j).symm⟩
      exact ⟨b, fun i j => by simpa only [Bool.xor_false] using hb i j⟩
    · rintro ⟨b,hb⟩
      refine ⟨⟨fun i => E.mul (p.iota.toFun (b i)) (s i),
        fun i j => (fixLift p (h.2 i j) (hb i j)).symm⟩, ?_⟩
      intro i
      change p.pi.toFun (E.mul _ _) = _
      rw [p.pi.map_mul, proj, H.one_mul, h.1]
    · intro U g
      refine ⟨fun _ _ _ => h.1 _, ?_⟩
      intro i j k e
      rw [h.2, g.cocycle i j k e]
  · refine ⟨quaternionExt, ?_, ?_, ?_, fun _ _ h => sections _ h secGood, ?_, ?_⟩
    · intro q a
      cases q <;> fin_cases a <;> decide
    · rintro ⟨_|_,_|_⟩ <;> decide
    · rintro ⟨_|_,_|_⟩ <;> rfl
    · rintro ⟨b,hb⟩
      exact (show ∀ a b : Bool, false = xor (xor a a) a →
        true = xor (xor b a) b → False by decide)
        (b (false,false)) (b (true,false))
        (hb (false,false) (false,false)) (hb (true,false) (true,false))
    · unfold IsS3InvQuad
      decide
