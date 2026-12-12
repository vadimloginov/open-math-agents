import OMAStatements.S_mo_296479
import Mathlib

-- Problem: mo-296479
-- Upstream: https://mathoverflow.net/questions/296479
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_296479
open OMA.S_mo_296479

abbrev asGroup {A : Type} (P : Grp A) : Group A where
  mul := P.mul
  one := P.one
  inv := P.inv
  mul_assoc := P.mul_assoc
  one_mul := P.one_mul
  mul_one := P.mul_one
  inv_mul_cancel := P.inv_mul

variable (G : SimplicialGroup) {n : ℕ}

lemma reflH (x : G.obj n) : Homotopic G n x x := by
  unfold Homotopic
  rw [Grp.mul_inv]
  exact ⟨_, fun i _ hi => G.d_one n i hi, G.d_one n 0 (by omega)⟩

lemma symH {x y : G.obj n} (h : Homotopic G n x y) : Homotopic G n y x := by
  obtain ⟨u, hu, he⟩ := h
  refine ⟨(G.grp _).inv u, fun i h hi => ?_, ?_⟩
  · rw [G.d_inv _ _ _ hi, hu i h hi]
    let inst := asGroup (G.grp n)
    exact inv_one
  rw [G.d_inv _ _ _ (by omega), he]
  let inst := asGroup (G.grp n)
  change (x * y⁻¹)⁻¹ = y * x⁻¹
  group

lemma transH {x y z : G.obj n} (h : Homotopic G n x y) (k : Homotopic G n y z) :
    Homotopic G n x z := by
  obtain ⟨u, hu, he⟩ := h
  obtain ⟨v, hv, hf⟩ := k
  refine ⟨(G.grp _).mul u v, fun i l hi => ?_, ?_⟩
  · rw [G.d_mul _ _ _ _ hi, hu i l hi, hv i l hi, Grp.one_mul]
  rw [G.d_mul _ _ _ _ (by omega), he, hf]
  let inst := asGroup (G.grp n)
  change x * y⁻¹ * (y * z⁻¹) = x * z⁻¹
  group

lemma mulH {x y z w : G.obj n} (h : Homotopic G n x y) (k : Homotopic G n z w) :
    Homotopic G n ((G.grp n).mul x z) ((G.grp n).mul y w) := by
  obtain ⟨u, hu, he⟩ := h
  obtain ⟨v, hv, hf⟩ := k
  refine ⟨(G.grp _).mul (conj (G.grp _) (G.s n 0 x) v) u, fun i l hi => ?_, ?_⟩
  · simp only [conj, G.d_mul n i _ _ hi, G.d_inv n i _ hi, hu i l hi, hv i l hi,
      Grp.mul_one, Grp.mul_inv]
  simp only [conj, G.d_mul n 0 _ _ (by omega), G.d_inv n 0 _ (by omega),
    G.ds_eq n 0 _ (by omega), he, hf]
  let inst := asGroup (G.grp n)
  change x * (z * w⁻¹) * x⁻¹ * (x * y⁻¹) = x * z * (y * w)⁻¹
  group

lemma cL {A : Type} (P : Grp A) (a : A) : comm P P.one a = P.one := by
  simp only [OMA.S_mo_296479.comm, Grp.one_mul, show P.inv P.one = P.one from
    (P.mul_one _).symm.trans (P.inv_mul _), Grp.mul_one, Grp.mul_inv]

lemma cR {A : Type} (P : Grp A) (a : A) : comm P a P.one = P.one := by
  rw [OMA.S_mo_296479.comm, Grp.mul_one, Grp.mul_inv, Grp.mul_inv]

lemma dc (i : ℕ) (a b : G.obj (n+1)) (h : i ≤ n+1) :
    G.d n i (comm (G.grp _) a b) = comm (G.grp _) (G.d n i a) (G.d n i b) := by
  simp only [OMA.S_mo_296479.comm, G.d_mul n i _ _ h, G.d_inv n i _ h]

lemma central (a b : G.obj (n+1)) (ha : G.d n 0 a = (G.grp n).one)
    (hb : G.d n 1 b = (G.grp n).one)
    (ht : ∀ i, 2 ≤ i → i ≤ n+1 → G.d n i a = (G.grp n).one ∨ G.d n i b = (G.grp n).one) :
    IsMooreBoundary G (n+1) (comm (G.grp _) a b) := by
  let c := comm (G.grp _) a b
  let q := comm (G.grp _) (G.s _ 1 a) (G.s _ 0 b)
  have hc (i : ℕ) (l : 1 ≤ i) (h : i ≤ n+1) : G.d n i c = (G.grp n).one := by
    unfold c
    rw [dc G i _ _ h]
    by_cases e : i = 1
    · rw [e, hb, cR]
    rcases ht i (by omega) h with f | f
    · rw [f, cL]
    · rw [f, cR]
  refine ⟨(G.grp _).mul (G.s _ 0 c) ((G.grp _).inv q), fun i l h => ?_, ?_⟩
  · rw [G.d_mul _ _ _ _ h, G.d_inv _ _ _ h]
    unfold q
    rw [dc G i _ _ h]
    by_cases e : i = 1
    · subst i
      rw [G.ds_succ _ 0 _ (by omega), G.ds_eq _ 1 _ (by omega),
        G.ds_succ _ 0 _ (by omega), Grp.mul_inv]
    rw [G.ds_gt n i 0 _ (by omega) h, hc _ (by omega) (by omega),
      G.s_one _ _ (by omega), G.ds_gt n i 0 _ (by omega) h]
    suffices comm (G.grp _) (G.d _ i (G.s _ 1 a)) (G.s _ 0 (G.d n (i-1) b)) =
        (G.grp _).one by rw [this, Grp.mul_inv]
    by_cases f : i = 2
    · subst i
      rw [show 2 - 1 = (1 : ℕ) by decide, hb, G.s_one _ _ (by omega), cR]
    rw [G.ds_gt n i 1 _ (by omega) h]
    rcases ht (i-1) (by omega) (by omega) with j | j
    · rw [j, G.s_one _ _ (by omega), cL]
    · rw [j, G.s_one _ _ (by omega), cR]
  unfold q
  rw [G.d_mul _ _ _ _ (by omega), G.d_inv _ _ _ (by omega), G.ds_eq _ 0 _ (by omega),
    dc G 0 _ _ (by omega), G.ds_lt n 0 1 _ (by omega) (by omega), ha,
    G.s_one _ _ (by omega), cL]
  rw [show (G.grp (n+1)).inv (G.grp (n+1)).one = (G.grp (n+1)).one from
    ((G.grp _).mul_one _).symm.trans ((G.grp _).inv_mul _), Grp.mul_one]

lemma swap {a b : G.obj (n+1)} (h : IsMooreBoundary G (n+1) (comm (G.grp _) a b)) :
    Homotopic G (n+1) ((G.grp _).mul a b) ((G.grp _).mul b a) := by
  let inst := asGroup (G.grp (n+1))
  change IsMooreBoundary G _ (a * b * (b * a)⁻¹)
  rw [mul_inv_rev, ← mul_assoc]
  exact h

lemma act {a b : G.obj (n+1)} (ha : G.d n 0 a = (G.grp n).one)
    (hb : IsMooreCycle G (n+1) b) : IsMooreBoundary G (n+1) (comm (G.grp _) a b) :=
  central G a b ha (hb 1 (by omega)) fun i _ hi => Or.inr (hb i hi)

lemma cycMul {a b : G.obj (n+1)} (ha : IsMooreCycle G (n+1) a)
    (hb : IsMooreCycle G (n+1) b) : IsMooreCycle G (n+1) ((G.grp _).mul a b) := by
  intro i hi
  rw [G.d_mul _ _ _ _ hi, ha i hi, hb i hi, Grp.one_mul]

lemma cycleS {x y : G.obj 1} (hx : IsMooreCycle G 1 x) (hy : IsMooreCycle G 1 y) :
    IsMooreCycle G 2 (samelson11 G x y) := by
  intro i hi
  unfold samelson11
  rw [G.d_mul _ _ _ _ hi, G.d_inv _ _ _ hi, dc G i _ _ hi, dc G i _ _ hi]
  interval_cases i
  · rw [G.ds_lt 0 0 1 _ (by decide) (by decide), G.ds_lt 0 0 1 _ (by decide) (by decide),
      hx 0 (by decide), hy 0 (by decide), G.s_one _ _ (by decide), cL, cR, Grp.mul_inv]
  · rw [G.ds_eq 1 1 _ (by decide), G.ds_eq 1 1 _ (by decide),
      G.ds_succ 1 0 _ (by decide), G.ds_succ 1 0 _ (by decide), Grp.mul_inv]
  · rw [G.ds_gt 0 2 0 _ (by decide) (by decide), G.ds_gt 0 2 0 _ (by decide) (by decide),
      hx 1 (by decide), hy 1 (by decide), G.s_one _ _ (by decide), cR, cL, Grp.mul_inv]

lemma zeroD (x y : G.obj 1) (hy : IsMooreCycle G 1 y) :
    G.d 1 0 (comm (G.grp _) (G.s 1 0 x) (G.s 1 1 y)) = (G.grp 1).one := by
  rw [dc G 0 _ _ (by decide), G.ds_lt 0 0 1 _ (by decide) (by decide),
    hy 0 (by decide), G.s_one _ _ (by decide), cR]

lemma symmetryS {x y : G.obj 1} (hx : IsMooreCycle G 1 x) (hy : IsMooreCycle G 1 y) :
    Homotopic G 2 (samelson11 G y x) (samelson11 G x y) := by
  let inst := asGroup (G.grp 2)
  let b := comm (G.grp 2) (G.s 1 0 x) (G.s 1 1 y)
  have h : G.d 1 0 ((G.grp 2).inv b) = (G.grp 1).one := by
    rw [G.d_inv _ _ _ (by decide), zeroD G x y hy]
    exact ((G.grp _).mul_one _).symm.trans ((G.grp _).inv_mul _)
  have e : samelson11 G y x = b⁻¹ * samelson11 G x y * (b⁻¹)⁻¹ := by
    let a := G.s 1 1 x
    let c := G.s 1 0 y
    let d := G.s 1 0 x
    let f := G.s 1 1 y
    change f*d*f⁻¹*d⁻¹ * (c*a*c⁻¹*a⁻¹)⁻¹ =
      (d*f*d⁻¹*f⁻¹)⁻¹ * (a*c*a⁻¹*c⁻¹ * (d*f*d⁻¹*f⁻¹)⁻¹) * ((d*f*d⁻¹*f⁻¹)⁻¹)⁻¹
    group
  rw [e]
  exact act G h (cycleS G hx hy)

lemma linearS {x z y : G.obj 1} (hx : IsMooreCycle G 1 x)
    (hz : IsMooreCycle G 1 z) (hy : IsMooreCycle G 1 y) :
    Homotopic G 2 (samelson11 G ((G.grp 1).mul x z) y)
      ((G.grp 2).mul (samelson11 G x y) (samelson11 G z y)) := by
  let inst := asGroup (G.grp 2)
  let a := G.s 1 1 x
  let b := G.s 1 0 x
  let D := comm (G.grp 2) (G.s 1 0 z) (G.s 1 1 y)
  let S := samelson11 G x y
  let T := samelson11 G z y
  have ha : G.d 1 0 a = (G.grp 1).one := by
    unfold a
    rw [G.ds_lt 0 0 1 _ (by decide) (by decide), hx 0 (by decide), G.s_one _ _ (by decide)]
  have he : G.d 1 1 ((G.grp 2).mul ((G.grp 2).inv a) b) = (G.grp 1).one := by
    unfold a b
    rw [G.d_mul _ _ _ _ (by decide), G.d_inv _ _ _ (by decide),
      G.ds_eq 1 1 _ (by decide), G.ds_succ 1 0 _ (by decide), Grp.inv_mul]
  have hD : G.d 1 2 D = (G.grp 1).one := by
    unfold D
    rw [dc G 2 _ _ (by decide), G.ds_gt 0 2 0 _ (by decide) (by decide),
      hz 1 (by decide), G.s_one _ _ (by decide), cL]
  have h := swap G (central G D _ (zeroD G z y hy) he (by
    intro i l u
    have : i = 2 := by omega
    exact Or.inl (this.symm ▸ hD)))
  let R := a * D * a⁻¹
  let U := b * D * b⁻¹
  have hr : Homotopic G 2 R U := by
    have k := mulH G (mulH G (reflH G a) h) (reflH G b⁻¹)
    change Homotopic G 2 (a * (D * (a⁻¹ * b)) * b⁻¹) (a * (a⁻¹ * b * D) * b⁻¹) at k
    simpa only [R, U, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using k
  have hR : G.d 1 0 R = (G.grp 1).one := by
    change G.d 1 0 (conj (G.grp _) a D) = _
    simp only [conj, G.d_mul 1 0 _ _ (by decide), G.d_inv 1 0 _ (by decide),
      D, zeroD G z y hy, Grp.mul_one, Grp.mul_inv]
  have hs : Homotopic G 2 (R * S) (S * U) :=
    transH G (swap G (act G hR (cycleS G hx hy))) (mulH G (reflH G S) hr)
  have ht : Homotopic G 2 (a * T * a⁻¹) T := act G ha (cycleS G hz hy)
  have k := mulH G (mulH G ht hs) (reflH G U⁻¹)
  change Homotopic G 2 (a * T * a⁻¹ * (R * S) * U⁻¹) (T * (S * U) * U⁻¹) at k
  rw [mul_assoc T, mul_assoc S, mul_inv_cancel, mul_one] at k
  have eq : samelson11 G ((G.grp 1).mul x z) y = a * T * a⁻¹ * (R * S) * U⁻¹ := by
    unfold samelson11
    rw [G.s_mul 1 1 _ _ (by decide), G.s_mul 1 0 _ _ (by decide)]
    let c := G.s 1 1 z
    let d := G.s 1 0 z
    let e := G.s 1 0 y
    let f := G.s 1 1 y
    change a*c*e*(a*c)⁻¹*e⁻¹ * (b*d*f*(b*d)⁻¹*f⁻¹)⁻¹ =
      a * (c*e*c⁻¹*e⁻¹ * (d*f*d⁻¹*f⁻¹)⁻¹) * a⁻¹ *
      (a * (d*f*d⁻¹*f⁻¹) * a⁻¹ * (a*e*a⁻¹*e⁻¹ * (b*f*b⁻¹*f⁻¹)⁻¹)) *
      (b * (d*f*d⁻¹*f⁻¹) * b⁻¹)⁻¹
    group
  rw [eq]
  exact transH G k (swap G (act G (cycleS G hz hy 0 (by decide)) (cycleS G hx hy)))

lemma vanish {x y : G.obj 1} (hx : IsMooreBoundary G 1 x) (hy : IsMooreCycle G 1 y) :
    IsMooreBoundary G 2 (samelson11 G x y) := by
  obtain ⟨u, hu, rfl⟩ := hx
  let P := G.grp 3
  refine ⟨P.mul (P.mul (comm P (G.s 2 2 u) (G.s 2 0 (G.s 1 0 y)))
    (P.inv (comm P (G.s 2 1 u) (G.s 2 2 (G.s 1 0 y)))))
    (comm P (G.s 2 0 u) (G.s 2 1 (G.s 1 1 y))), ?_, ?_⟩
  · intro i l hi
    unfold P
    simp only [G.d_mul 2 i _ _ hi, G.d_inv 2 i _ hi, dc G i _ _ hi]
    interval_cases i
    · rw [G.ds_lt 1 1 2 _ (by decide) (by decide), hu 1 (by decide) (by decide),
        G.s_one _ _ (by decide), cL, Grp.one_mul, G.ds_eq 2 1 _ (by decide),
        G.ds_lt 1 1 2 _ (by decide) (by decide), G.ds_succ 1 0 _ (by decide),
        G.ds_succ 2 0 _ (by decide), G.ds_eq 2 1 _ (by decide), Grp.inv_mul]
    · rw [G.ds_eq 2 2 _ (by decide), G.ds_gt 1 2 0 _ (by decide) (by decide),
        G.ds_succ 1 0 _ (by decide), G.ds_succ 2 1 _ (by decide), G.ds_eq 2 2 _ (by decide),
        Grp.mul_inv, G.ds_gt 1 2 0 _ (by decide) (by decide), hu 1 (by decide) (by decide),
        G.s_one _ _ (by decide), cL, Grp.one_mul]
    · rw [G.ds_gt 1 3 0 _ (by decide) (by decide), G.ds_gt 0 2 0 _ (by decide) (by decide),
        hy 1 (by decide), G.s_one _ _ (by decide), G.s_one _ _ (by decide), cR,
        G.ds_gt 1 3 1 u (by decide) (by decide), hu 2 (by decide) (by decide),
        G.s_one _ _ (by decide), cL, Grp.mul_inv, G.ds_gt 1 3 0 _ (by decide) (by decide),
        hu 2 (by decide) (by decide), G.s_one _ _ (by decide), cL, Grp.one_mul]
  unfold P
  simp only [G.d_mul 2 0 _ _ (by decide), G.d_inv 2 0 _ (by decide), dc G (n := 2) 0 _ _ (by decide)]
  rw [G.ds_lt 1 0 2 _ (by decide) (by decide), G.ds_eq 2 0 _ (by decide),
    G.ds_lt 1 0 1 _ (by decide) (by decide), G.ds_lt 1 0 2 _ (by decide) (by decide),
    G.ds_eq 1 0 _ (by decide), G.ds_lt 1 0 1 _ (by decide) (by decide),
    G.ds_lt 0 0 1 _ (by decide) (by decide), hy 0 (by decide), G.s_one _ _ (by decide),
    G.s_one _ _ (by decide), cR, Grp.mul_one]
  rfl

lemma descend {x z y : G.obj 1} (hx : IsMooreCycle G 1 x)
    (hz : IsMooreCycle G 1 z) (hy : IsMooreCycle G 1 y) (h : Homotopic G 1 x z) :
    Homotopic G 2 (samelson11 G x y) (samelson11 G z y) := by
  let w := (G.grp 1).mul x ((G.grp 1).inv z)
  have hw : IsMooreCycle G 1 w := by
    intro i hi
    unfold w
    rw [G.d_mul _ _ _ _ hi, G.d_inv _ _ _ hi, hx i hi, hz i hi, Grp.mul_inv]
  have k := linearS G hw hz hy
  have e : (G.grp 1).mul w z = x := by
    unfold w
    rw [Grp.mul_assoc, Grp.inv_mul, Grp.mul_one]
  rw [e] at k
  apply transH G k
  unfold Homotopic
  rw [Grp.mul_assoc, Grp.mul_inv, Grp.mul_one]
  exact vanish G h hy

end OMA.Aux_mo_296479

open OMA.Aux_mo_296479 in
theorem OMA.solution : type_of% @OMA.S_mo_296479.main := by
  intro G
  refine ⟨⟨?_, ?_, fun _ => reflH G, fun _ _ _ => symH G, fun _ _ _ _ => transH G,
    fun _ _ _ _ _ _ _ _ _ => mulH G⟩,
    ⟨fun _ _ => cycleS G, fun _ _ => symmetryS G⟩,
    ⟨fun _ _ _ => linearS G, ?_⟩, fun _ _ => vanish G, ?_⟩
  · intro m g z hg hz
    exact ⟨act G hg hz, act G hg hz⟩
  · intro m x y hx hy
    exact swap G (act G (hx 0 (by omega)) hy)
  · intro x y z hx hy hz
    exact transH G (symmetryS G (cycMul G hy hz) hx)
      (transH G (linearS G hy hz hx) (mulH G (symmetryS G hx hy) (symmetryS G hx hz)))
  · intro x z y w hx hz hy hw h k
    exact transH G (descend G hx hz hy h)
      (transH G (symmetryS G hy hz) (transH G (descend G hy hw hz k) (symmetryS G hz hw)))
