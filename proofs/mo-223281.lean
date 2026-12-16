import OMAStatements.S_mo_223281
import Mathlib

-- Problem: mo-223281
-- Upstream: https://mathoverflow.net/questions/223281
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P223281
open OMA.S_mo_223281

noncomputable instance fld (K : FieldData) : Field K.Carrier :=
  letI : DecidableEq K.Carrier := K.decEq
  have az : ∀ a, K.add a K.zero = a := fun a => by rw [K.add_comm]; exact K.zero_add a
  have rd : ∀ a b c, K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := fun a b c => by
    rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]
  have mz : ∀ a, K.mul a K.zero = K.zero := fun a => by
    have h := K.left_distrib a K.zero K.zero
    rw [K.zero_add] at h
    have h2 := congrArg (K.add (K.neg (K.mul a K.zero))) h
    rw [K.add_left_neg, ← K.add_assoc, K.add_left_neg, K.zero_add] at h2
    exact h2.symm
  { add := K.add
    zero := K.zero
    neg := K.neg
    mul := K.mul
    one := K.one
    inv := fun a => if a = K.zero then K.zero else K.inv a
    add_assoc := K.add_assoc
    zero_add := K.zero_add
    add_zero := az
    add_comm := K.add_comm
    neg_add_cancel := K.add_left_neg
    mul_assoc := K.mul_assoc
    mul_comm := K.mul_comm
    one_mul := K.one_mul
    mul_one := fun a => by
      change K.mul a K.one = a
      rw [K.mul_comm]; exact K.one_mul a
    left_distrib := K.left_distrib
    right_distrib := rd
    zero_mul := fun a => by
      change K.mul K.zero a = K.zero
      rw [K.mul_comm]; exact mz a
    mul_zero := mz
    exists_pair_ne := ⟨K.zero, K.one, K.zero_ne_one⟩
    mul_inv_cancel := fun a ha => by
      change K.mul a (if a = K.zero then K.zero else K.inv a) = K.one
      have ha' : a ≠ K.zero := ha
      rw [if_neg ha']; exact K.mul_inv_cancel a ha'
    inv_zero := if_pos rfl
    nsmul := @nsmulRec _ ⟨K.zero⟩ ⟨K.add⟩
    zsmul := @zsmulRec _ ⟨K.zero⟩ ⟨K.add⟩ ⟨K.neg⟩ (@nsmulRec _ ⟨K.zero⟩ ⟨K.add⟩)
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl }

abbrev V (K : FieldData) (n : ℕ) : Type := Fin n → K.Carrier

theorem finSum_eq (K : FieldData) : ∀ {n : ℕ} (f : Fin n → K.Carrier), finSum K f = ∑ i, f i
  | 0, _ => rfl
  | n + 1, f => by
    rw [Fin.sum_univ_succ, ← finSum_eq K (fun i => f i.succ)]; rfl

noncomputable def lin {K : FieldData} {m n : ℕ} (A : Mat K m n) : V K n →ₗ[K.Carrier] V K m :=
  Matrix.toLin' (Matrix.of A)

theorem lin_apply {K : FieldData} {m n : ℕ} (A : Mat K m n) (v : Vec K n) :
    matVec K A v = lin A v := by
  funext i
  refine (finSum_eq K _).trans ?_
  simp only [lin, Matrix.toLin'_apply]
  rfl

theorem lin_mul {K : FieldData} {m k n : ℕ} (A : Mat K m k) (B : Mat K k n) :
    lin (matMul K A B) = lin A ∘ₗ lin B := by
  unfold lin
  rw [← Matrix.toLin'_mul]
  congr 1
  funext i j
  exact finSum_eq K _

theorem lin_inj {K : FieldData} {m n : ℕ} {A B : Mat K m n} (h : lin A = lin B) : A = B :=
  Matrix.toLin'.injective h

theorem lin_surj {K : FieldData} {m n : ℕ} (f : V K n →ₗ[K.Carrier] V K m) :
    ∃ A : Mat K m n, lin A = f :=
  ⟨LinearMap.toMatrix' f, Matrix.toLin'_toMatrix' f⟩

theorem lin_zero {K : FieldData} {m n : ℕ} : lin (matZero K m n) = 0 :=
  (Matrix.toLin' (R := K.Carrier)).map_zero

theorem lin_id {K : FieldData} {n : ℕ} : lin (matId K n) = LinearMap.id := by
  rw [← Matrix.toLin'_one]
  unfold lin
  congr 1

theorem sub_eq {K : FieldData} {n : ℕ} (u v : V K n) : vecAdd K u (vecNeg K v) = u - v := by
  rw [sub_eq_add_neg]; rfl

theorem q1 {K : FieldData} {a c e : ℕ} (A : Mat K a c) (D : Mat K a e) (u v : Vec K c)
    (w : Vec K e) : vecAdd K (matVec K A u) (vecNeg K (matVec K A v)) = matVec K D w ↔
      lin A u - lin A v = lin D w := by
  rw [lin_apply, lin_apply, lin_apply]
  exact ⟨fun h => (sub_eq _ _).symm.trans h, fun h => (sub_eq _ _).trans h⟩

theorem q2 {K : FieldData} {a e : ℕ} (D : Mat K a e) (u v : Vec K a)
    (w : Vec K e) : vecAdd K u (vecNeg K v) = matVec K D w ↔
      @HSub.hSub (V K a) (V K a) (V K a) _ u v = lin D w := by
  rw [lin_apply]
  exact ⟨fun h => (sub_eq _ _).symm.trans h, fun h => (sub_eq _ _).trans h⟩

theorem q3 {K : FieldData} {a c e : ℕ} (A : Mat K a c) (D : Mat K a e) (u : Vec K c)
    (v : Vec K a) (w : Vec K e) : vecAdd K (matVec K A u) (vecNeg K v) = matVec K D w ↔
      @HSub.hSub (V K a) (V K a) (V K a) _ (lin A u) v = lin D w := by
  rw [lin_apply, lin_apply]
  exact ⟨fun h => (sub_eq _ _).symm.trans h, fun h => (sub_eq _ _).trans h⟩

def pdim {K : FieldData} (E : BChainCx K) : ℕ → ℕ
  | 0 => 0
  | n + 1 => E.dim n

noncomputable def dout {K : FieldData} (E : BChainCx K) :
    ∀ n, V K (E.dim n) →ₗ[K.Carrier] V K (pdim E n)
  | 0 => 0
  | n + 1 => lin (E.d n)

theorem cyc_iff {K : FieldData} (E : BChainCx K) (n : ℕ) (v : V K (E.dim n)) :
    IsCycle E n v ↔ dout E n v = 0 := by
  cases n with
  | zero => exact ⟨fun _ => rfl, fun _ => trivial⟩
  | succ n =>
    exact ⟨fun h => (lin_apply (E.d n) v).symm.trans h, fun h => (lin_apply (E.d n) v).trans h⟩

theorem dd {K : FieldData} (E : BChainCx K) (n : ℕ) : dout E n ∘ₗ lin (E.d n) = 0 := by
  cases n with
  | zero => exact LinearMap.zero_comp _
  | succ n =>
    change lin (E.d n) ∘ₗ lin (E.d (n+1)) = 0
    rw [← lin_mul, E.dd_zero, lin_zero]

theorem qi_iff {K : FieldData} {E E' : BChainCx K} (f : ChainMap E E') :
    IsQuasiIso f ↔
      (∀ n (u v : V K (E.dim n)), dout E n u = 0 → dout E n v = 0 →
        (∃ w' : V K (E'.dim (n+1)), lin (f.f n) u - lin (f.f n) v = lin (E'.d n) w') →
        ∃ w : V K (E.dim (n+1)), u - v = lin (E.d n) w) ∧
      (∀ n (z' : V K (E'.dim n)), dout E' n z' = 0 →
        ∃ z : V K (E.dim n), dout E n z = 0 ∧
          ∃ w' : V K (E'.dim (n+1)), lin (f.f n) z - z' = lin (E'.d n) w') := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun n u v hu hv ⟨w', hw⟩ => ?_, fun n z' hz => ?_⟩
    · obtain ⟨w, hw2⟩ := h1 n ⟨u, (cyc_iff E n u).2 hu⟩ ⟨v, (cyc_iff E n v).2 hv⟩
        ⟨w', (q1 _ _ _ _ _).2 hw⟩
      exact ⟨w, (q2 _ _ _ _).1 hw2⟩
    · obtain ⟨z, w', hw⟩ := h2 n ⟨z', (cyc_iff E' n z').2 hz⟩
      exact ⟨z.1, (cyc_iff E n z.1).1 z.2, w', (q3 _ _ _ _ _).1 hw⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun n u v ⟨w', hw⟩ => ?_, fun n z' => ?_⟩
    · obtain ⟨w, hw2⟩ := h1 n u.1 v.1 ((cyc_iff E n u.1).1 u.2) ((cyc_iff E n v.1).1 v.2)
        ⟨w', (q1 _ _ _ _ _).1 hw⟩
      exact ⟨w, (q2 _ _ _ _).2 hw2⟩
    · obtain ⟨z, hz, w', hw⟩ := h2 n z'.1 ((cyc_iff E' n z'.1).1 z'.2)
      exact ⟨⟨z, (cyc_iff E n z).2 hz⟩, w', (q3 _ _ _ _ _).2 hw⟩

theorem cm_ext {K : FieldData} {E E' : BChainCx K} {f g : ChainMap E E'} (h : f.f = g.f) :
    f = g := by
  cases f; cases g; cases h; rfl

theorem split {k : Type} [Field k] {a b c : ℕ} (g : (Fin a → k) →ₗ[k] (Fin b → k))
    (f : (Fin b → k) →ₗ[k] (Fin c → k)) (h : f ∘ₗ g = 0) :
    ∃ (m : ℕ) (i : (Fin m → k) →ₗ[k] (Fin b → k)) (p : (Fin b → k) →ₗ[k] (Fin m → k)),
      p ∘ₗ i = LinearMap.id ∧ f ∘ₗ i = 0 ∧ p ∘ₗ g = 0 ∧
      (∀ v, f v = 0 → ∃ w, v - i (p v) = g w) ∧
      b = m + Module.finrank k (LinearMap.range g) + Module.finrank k (LinearMap.range f) := by
  let B := LinearMap.range g
  let Z := LinearMap.ker f
  have hBZ : B ≤ Z := by
    rintro _ ⟨w, rfl⟩
    exact LinearMap.congr_fun h w
  let φ : Z →ₗ[k] ((Fin b → k) ⧸ B) := B.mkQ ∘ₗ Z.subtype
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective φ.rangeRestrict
    (LinearMap.range_rangeRestrict φ)
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range φ).subtype
    (Submodule.ker_subtype _)
  let e := (Module.finBasis k (LinearMap.range φ)).equivFun
  have hs' : ∀ y, B.mkQ (s y : Fin b → k) = (y : (Fin b → k) ⧸ B) := fun y =>
    congrArg Subtype.val (LinearMap.congr_fun hs y)
  have hr' : ∀ y : LinearMap.range φ, r (y : (Fin b → k) ⧸ B) = y := fun y =>
    LinearMap.congr_fun hr y
  refine ⟨_, Z.subtype ∘ₗ s ∘ₗ e.symm.toLinearMap, e.toLinearMap ∘ₗ r ∘ₗ B.mkQ, ?_, ?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    change e (r (B.mkQ (s (e.symm x) : Fin b → k))) = x
    rw [hs', hr', e.apply_symm_apply]
  · apply LinearMap.ext
    intro x
    exact (s (e.symm x)).2
  · apply LinearMap.ext
    intro x
    change e (r (B.mkQ (g x))) = 0
    have : B.mkQ (g x) = 0 := (Submodule.Quotient.mk_eq_zero B).2 ⟨x, rfl⟩
    rw [this, map_zero, map_zero]
  · intro v hv
    have : v - (s (e.symm (e (r (B.mkQ v)))) : Fin b → k) ∈ B := by
      rw [← Submodule.Quotient.mk_eq_zero B]
      change B.mkQ (v - _) = 0
      rw [map_sub, hs', e.symm_apply_apply]
      have h2 := hr' (φ.rangeRestrict ⟨v, hv⟩)
      have h3 : ((φ.rangeRestrict ⟨v, hv⟩ : LinearMap.range φ) : (Fin b → k) ⧸ B) = B.mkQ v := rfl
      rw [h3] at h2
      rw [h2, h3, sub_self]
    obtain ⟨w, hw⟩ := this
    exact ⟨w, hw.symm⟩
  · have h1 := LinearMap.finrank_range_add_finrank_ker f
    have h2 := LinearMap.finrank_range_add_finrank_ker φ
    have h3 : LinearMap.ker φ = Submodule.comap Z.subtype B := by
      rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    have h4 := (Submodule.comapSubtypeEquivOfLe hBZ).finrank_eq
    rw [h3, h4] at h2
    rw [Module.finrank_fin_fun] at h1
    change _ + Module.finrank k Z = b at h1
    change b = _ + Module.finrank k B + _
    omega

structure SD {K : FieldData} (E : BChainCx K) (b : ℕ → ℕ) (i : ∀ n, Mat K (E.dim n) (b n))
    (p : ∀ n, Mat K (b n) (E.dim n)) : Prop where
  pi : ∀ n, lin (p n) ∘ₗ lin (i n) = LinearMap.id
  di : ∀ n, dout E n ∘ₗ lin (i n) = 0
  pd : ∀ n, lin (p n) ∘ₗ lin (E.d n) = 0
  ex : ∀ n v, dout E n v = 0 → ∃ w, v - lin (i n) (lin (p n) v) = lin (E.d n) w

noncomputable def rk {K : FieldData} (E : BChainCx K) (n : ℕ) : ℕ :=
  Module.finrank K.Carrier (LinearMap.range (lin (E.d n)))

theorem exists_SD {K : FieldData} (E : BChainCx K) :
    ∃ b i p, SD E b i p ∧ E.dim 0 = b 0 + rk E 0 ∧
      ∀ n, E.dim (n+1) = b (n+1) + rk E (n+1) + rk E n := by
  have H := fun n => split (lin (E.d n)) (dout E n) (dd E n)
  choose b i p h1 h2 h3 h4 h5 using H
  choose i' hi using fun n => lin_surj (i n)
  choose p' hp using fun n => lin_surj (p n)
  refine ⟨b, i', p', ⟨?_, ?_, ?_, ?_⟩, ?_, fun n => h5 (n+1)⟩
  · intro n; rw [hi, hp]; exact h1 n
  · intro n; rw [hi]; exact h2 n
  · intro n; rw [hp]; exact h3 n
  · intro n; rw [hi, hp]; exact h4 n
  · have h := h5 0
    have h0 : Module.finrank K.Carrier (LinearMap.range (dout E 0)) = 0 := by
      change Module.finrank K.Carrier (LinearMap.range (0 : V K (E.dim 0) →ₗ[K.Carrier] V K 0)) = 0
      rw [LinearMap.range_zero, finrank_bot]
    rw [h0] at h
    exact h

theorem dout_zd {K : FieldData} (top : ℕ) (b : ℕ → ℕ) (hs : ∀ n, top < n → b n = 0) (n : ℕ)
    (v : V K (b n)) : dout (zeroDiffCx K top b hs) n v = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    change lin (matZero K (b n) (b (n+1))) v = 0
    rw [lin_zero]; rfl

theorem SD.qi {K : FieldData} {E : BChainCx K} {b i p} (h : SD E b i p) (top : ℕ)
    (hs : ∀ n, top < n → b n = 0) :
    ∃ (incl : ChainMap (zeroDiffCx K top b hs) E) (proj : ChainMap E (zeroDiffCx K top b hs)),
      IsQuasiIso incl ∧ IsQuasiIso proj ∧ chainComp proj incl = chainId (zeroDiffCx K top b hs) := by
  have pi' : ∀ n x, lin (p n) (lin (i n) x) = x := fun n x => LinearMap.congr_fun (h.pi n) x
  have di' : ∀ n x, dout E n (lin (i n) x) = 0 := fun n x => LinearMap.congr_fun (h.di n) x
  have pd' : ∀ n x, lin (p n) (lin (E.d n) x) = 0 := fun n x => LinearMap.congr_fun (h.pd n) x
  have z0 : ∀ n (x : V K (b (n+1))), lin ((zeroDiffCx K top b hs).d n) x = 0 := fun n x => by
    change lin (matZero K (b n) (b (n+1))) x = 0
    rw [lin_zero]; rfl
  refine ⟨⟨i, fun n => ?_⟩, ⟨p, fun n => ?_⟩, ?_, ?_, ?_⟩
  · apply lin_inj
    refine ((lin_mul (E.d n) (i (n+1))).trans (h.di (n+1))).trans ?_
    change _ = lin (matMul K (i n) (matZero K (b n) (b (n+1))))
    rw [lin_mul, lin_zero, LinearMap.comp_zero]
    rfl
  · apply lin_inj
    refine Eq.trans ?_ ((lin_mul (p n) (E.d n)).trans (h.pd n)).symm
    change lin (matMul K (matZero K (b n) (b (n+1))) (p (n+1))) = _
    rw [lin_mul, lin_zero, LinearMap.zero_comp]
  · rw [qi_iff]
    refine ⟨fun n u v _ _ ⟨w, hw⟩ => ⟨0, ?_⟩, fun n z hz => ?_⟩
    · have h1 := congrArg (lin (p n)) hw
      rw [map_sub, pd'] at h1
      rw [map_zero]
      have h2 : lin (p n) (lin (i n) u) - lin (p n) (lin (i n) v) = 0 := h1
      exact sub_eq_zero.2 ((pi' n u).symm.trans ((sub_eq_zero.1 h2).trans (pi' n v)))
    · obtain ⟨w, hw⟩ := h.ex n z hz
      refine ⟨lin (p n) z, dout_zd _ _ _ _ _, -w, ?_⟩
      rw [map_neg, ← hw, neg_sub]
      rfl
  · rw [qi_iff]
    refine ⟨fun n u v hu hv ⟨w, hw⟩ => ?_, fun n z _ => ?_⟩
    · obtain ⟨a, ha⟩ := h.ex n u hu
      obtain ⟨c, hc⟩ := h.ex n v hv
      have h1 : lin (p n) u - lin (p n) v = 0 := hw.trans (z0 n w)
      refine ⟨a - c, ?_⟩
      rw [map_sub, ← ha, ← hc, sub_eq_zero.1 h1]
      abel
    · refine ⟨lin (i n) z, di' n z, 0, ?_⟩
      rw [map_zero]
      exact sub_eq_zero.2 (pi' n z)
  · apply cm_ext
    funext n
    apply lin_inj
    change lin (matMul K (p n) (i n)) = lin (matId K (b n))
    rw [lin_mul, lin_id, h.pi]

theorem alt_succ (n : ℕ) (f : ℕ → ℕ) : altNatSum (n+1) f =
    altNatSum n f + (if n % 2 = 0 then 1 else -1) * (f n : ℤ) := rfl

theorem alt_aux (D b r : ℕ → ℕ) (h0 : D 0 = b 0 + r 0)
    (hs : ∀ n, D (n+1) = b (n+1) + r (n+1) + r n) (n : ℕ) :
    altNatSum (n+1) D = altNatSum (n+1) b + (if n % 2 = 0 then 1 else -1) * (r n : ℤ) := by
  induction n with
  | zero => simp [altNatSum, h0]
  | succ n ih =>
    rw [alt_succ (n+1) D, ih, alt_succ (n+1) b, hs]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h' : (n+1) % 2 = 1 := by omega
      rw [h, h']; push_cast; simp; ring
    · have h' : (n+1) % 2 = 0 := by omega
      rw [h, h']; push_cast; simp; ring

theorem alt_ext (b : ℕ → ℕ) (N : ℕ) (h : ∀ n, N ≤ n → b n = 0) (k : ℕ) :
    altNatSum (N + k) b = altNatSum N b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, alt_succ, ih, h (N+k) (by omega)]
    simp

theorem full {K : FieldData} (E : BChainCx K) :
    ∃ b i p, SD E b i p ∧ (∀ n, E.top < n → b n = 0) ∧
      eulerChar E = altNatSum (E.top + 1) b := by
  obtain ⟨b, i, p, h, h0, hs⟩ := exists_SD E
  refine ⟨b, i, p, h, fun n hn => ?_, ?_⟩
  · have := E.dim_support n hn
    cases n with
    | zero => omega
    | succ n => have := hs n; omega
  · unfold eulerChar
    rw [alt_aux E.dim b (rk E) h0 hs]
    have h1 := LinearMap.finrank_range_le (lin (E.d E.top))
    rw [Module.finrank_fin_fun] at h1
    have h3 := E.dim_support (E.top+1) (by omega)
    have h2 : rk E E.top = 0 := Nat.le_zero.1 (le_trans h1 (le_of_eq h3))
    rw [h2]; simp

theorem betti {K : FieldData} {E E' : BChainCx K} {b i p b' i' p'} (h : SD E b i p)
    (h' : SD E' b' i' p') (f : ChainMap E E') (hf : IsQuasiIso f) (n : ℕ) : b n = b' n := by
  rw [qi_iff] at hf
  have pi1 : ∀ n x, lin (p n) (lin (i n) x) = x := fun n x => LinearMap.congr_fun (h.pi n) x
  have di1 : ∀ n x, dout E n (lin (i n) x) = 0 := fun n x => LinearMap.congr_fun (h.di n) x
  have pd1 : ∀ n x, lin (p n) (lin (E.d n) x) = 0 := fun n x => LinearMap.congr_fun (h.pd n) x
  have pi2 : ∀ n x, lin (p' n) (lin (i' n) x) = x := fun n x => LinearMap.congr_fun (h'.pi n) x
  have di2 : ∀ n x, dout E' n (lin (i' n) x) = 0 := fun n x => LinearMap.congr_fun (h'.di n) x
  have pd2 : ∀ n x, lin (p' n) (lin (E'.d n) x) = 0 := fun n x => LinearMap.congr_fun (h'.pd n) x
  have cm : ∀ n x, lin (E'.d n) (lin (f.f (n+1)) x) = lin (f.f n) (lin (E.d n) x) := fun n x => by
    have := congrArg lin (f.comm n)
    rw [lin_mul, lin_mul] at this
    exact LinearMap.congr_fun this x
  have cy : ∀ n x, dout E n x = 0 → dout E' n (lin (f.f n) x) = 0 := by
    intro n x hx
    cases n with
    | zero => rfl
    | succ n =>
      refine (cm n x).trans ?_
      have : lin (E.d n) x = 0 := hx
      exact (congrArg (lin (f.f n)) this).trans (map_zero _)
  let φ : V K (b n) →ₗ[K.Carrier] V K (b' n) := lin (p' n) ∘ₗ lin (f.f n) ∘ₗ lin (i n)
  have hφ : Function.Bijective φ := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro u hu
      have hu' : lin (p' n) (lin (f.f n) (lin (i n) u)) = 0 := hu
      obtain ⟨w, hw⟩ := h'.ex n _ (cy n _ (di1 n u))
      rw [hu', map_zero, sub_zero] at hw
      obtain ⟨w2, hw2⟩ := hf.1 n (lin (i n) u) 0 (di1 n u) (map_zero _)
        ⟨w, by rw [map_zero, sub_zero]; exact hw⟩
      rw [sub_zero] at hw2
      rw [← pi1 n u, hw2, pd1]
    · intro y
      obtain ⟨z, hz, w, hw⟩ := hf.2 n (lin (i' n) y) (di2 n y)
      obtain ⟨a, ha⟩ := h.ex n z hz
      refine ⟨lin (p n) z, ?_⟩
      change lin (p' n) (lin (f.f n) (lin (i n) (lin (p n) z))) = y
      have e1 : lin (i n) (lin (p n) z) = z - lin (E.d n) a := by rw [← ha]; abel
      have e2 := congrArg (lin (p' n)) hw
      rw [map_sub, pi2, pd2] at e2
      rw [e1, map_sub, map_sub, ← cm, pd2, sub_zero]
      exact sub_eq_zero.1 e2
  have := (LinearEquiv.ofBijective φ hφ).finrank_eq
  rwa [Module.finrank_fin_fun, Module.finrank_fin_fun] at this

theorem euler_inv {K : FieldData} {E E' : BChainCx K} (f : ChainMap E E') (hf : IsQuasiIso f) :
    eulerChar E = eulerChar E' := by
  obtain ⟨b, i, p, h, hs, he⟩ := full E
  obtain ⟨b', i', p', h', hs', he'⟩ := full E'
  obtain rfl : b = b' := funext (betti h h' f hf)
  rw [he, he', ← alt_ext b (E.top+1) (fun n hn => hs n hn) (E'.top+1),
    ← alt_ext b (E'.top+1) (fun n hn => hs' n hn) (E.top+1), Nat.add_comm]

theorem deg0 {K : FieldData} (E : BChainCx K) (hE : HasDeg0Homology E) :
    ∃ (n : Nat) (incl : ChainMap (concCx K n) E) (proj : ChainMap E (concCx K n)),
      IsQuasiIso incl ∧ IsQuasiIso proj ∧ chainComp proj incl = chainId (concCx K n) := by
  obtain ⟨b, i, p, h, hs, -⟩ := full E
  have hb : ∃ m, b = fun i => if i = 0 then m else 0 := by
    refine ⟨b 0, funext fun n => ?_⟩
    by_cases hn : n = 0
    · rw [hn]; rfl
    · rw [if_neg hn]
      by_contra hne
      have : Nonempty (Fin (b n)) := ⟨⟨0, Nat.pos_of_ne_zero hne⟩⟩
      obtain ⟨x, hx⟩ := exists_ne (0 : V K (b n))
      apply hx
      obtain ⟨w, hw⟩ := hE n hn ⟨lin (i n) x, (cyc_iff E n _).2 (LinearMap.congr_fun (h.di n) x)⟩
      rw [lin_apply] at hw
      have hw' : lin (i n) x = lin (E.d n) w := hw
      have e : lin (p n) (lin (i n) x) = x := LinearMap.congr_fun (h.pi n) x
      rw [← e, hw']
      exact LinearMap.congr_fun (h.pd n) w
  obtain ⟨m, rfl⟩ := hb
  exact ⟨m, h.qi 0 _⟩

theorem conc_qi {K : FieldData} {n : ℕ} (f : ChainMap (concCx K n) (concCx K n)) :
    IsQuasiIso f ↔ Function.Bijective (lin (m := n) (n := n) (f.f 0)) := by
  have z0 : ∀ k x, lin ((concCx K n).d k) x = 0 := fun k x => by
    change lin (matZero K _ _) x = 0
    rw [lin_zero]; rfl
  rw [qi_iff]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · intro u v huv
      obtain ⟨w, hw⟩ := h1 0 u v rfl rfl ⟨0, by rw [map_zero]; exact sub_eq_zero.2 huv⟩
      rw [z0] at hw
      exact sub_eq_zero.1 hw
    · intro y
      obtain ⟨z, -, w, hw⟩ := h2 0 y rfl
      rw [z0] at hw
      exact ⟨z, sub_eq_zero.1 hw⟩
  · intro h
    refine ⟨fun k u v _ _ ⟨w, hw⟩ => ⟨0, ?_⟩, fun k z _ => ?_⟩
    · cases k with
      | zero =>
        rw [z0] at hw ⊢
        exact sub_eq_zero.2 (h.1 (sub_eq_zero.1 hw))
      | succ k => funext j; exact (show Fin 0 from j).elim0
    · cases k with
      | zero =>
        obtain ⟨y, hy⟩ := h.2 z
        refine ⟨y, rfl, 0, ?_⟩
        rw [z0]
        exact sub_eq_zero.2 hy
      | succ k =>
        exact ⟨0, map_zero _, 0, funext fun j => (show Fin 0 from j).elim0⟩

theorem inv_ex {K : FieldData} {n : ℕ} (A : Mat K n n) (h : Function.Bijective (lin A)) :
    ∃ G : GLMat K n, G.mat = A := by
  obtain ⟨B, hB⟩ := lin_surj (LinearEquiv.ofBijective (lin A) h).symm.toLinearMap
  refine ⟨⟨A, B, ?_, ?_⟩, rfl⟩
  · apply lin_inj
    rw [lin_mul, lin_id, hB]
    exact LinearMap.ext fun x => (LinearEquiv.ofBijective (lin A) h).symm_apply_apply x
  · apply lin_inj
    rw [lin_mul, lin_id, hB]
    exact LinearMap.ext fun x => (LinearEquiv.ofBijective (lin A) h).apply_symm_apply x

theorem gl_ext {K : FieldData} {n : ℕ} {G H : GLMat K n} (h : G.mat = H.mat) : G = H := by
  obtain ⟨A, B, h1, h2⟩ := G
  obtain ⟨A', B', h1', h2'⟩ := H
  obtain rfl : A = A' := h
  have : B = B' := by
    apply lin_inj
    have e1 := congrArg lin h1
    have e2 := congrArg lin h2'
    rw [lin_mul, lin_id] at e1 e2
    calc lin B = lin B ∘ₗ (lin A ∘ₗ lin B') := by rw [e2, LinearMap.comp_id]
      _ = (lin B ∘ₗ lin A) ∘ₗ lin B' := rfl
      _ = lin B' := by rw [e1, LinearMap.id_comp]
  subst this
  rfl

theorem gl_bij (K : FieldData) (n : ℕ) :
    ∃ Φ : { f : ChainMap (concCx K n) (concCx K n) // IsQuasiIso f } → GLMat K n,
      (∀ f, (Φ f).mat = f.val.f 0) ∧ IsBijective Φ := by
  choose Φ hΦ using fun f : { f : ChainMap (concCx K n) (concCx K n) // IsQuasiIso f } =>
    inv_ex (n := n) (f.1.f 0) ((conc_qi f.1).1 f.2)
  refine ⟨Φ, hΦ, fun x y hxy => ?_, fun G => ?_⟩
  · apply Subtype.ext
    apply cm_ext
    funext k
    cases k with
    | zero => exact (hΦ x).symm.trans ((congrArg GLMat.mat hxy).trans (hΦ y))
    | succ k => funext j; exact (show Fin 0 from j).elim0
  · let F : ∀ k, Mat K ((concCx K n).dim k) ((concCx K n).dim k) := fun k =>
      match k with
      | 0 => G.mat
      | k + 1 => matZero K _ _
    let f : ChainMap (concCx K n) (concCx K n) := ⟨F, fun k => by
      funext a c
      exact (show Fin 0 from c).elim0⟩
    have hf : IsQuasiIso f := by
      rw [conc_qi]
      change Function.Bijective (lin G.mat)
      have e1 := congrArg lin G.left_inv
      have e2 := congrArg lin G.right_inv
      rw [lin_mul, lin_id] at e1 e2
      exact Function.bijective_iff_has_inverse.2
        ⟨lin G.inv, fun x => LinearMap.congr_fun e1 x, fun x => LinearMap.congr_fun e2 x⟩
    exact ⟨⟨f, hf⟩, gl_ext (hΦ ⟨f, hf⟩)⟩

theorem acyc_qi {K : FieldData} {E E' : BChainCx K} (h : IsAcyclic E) (h' : IsAcyclic E')
    (f : ChainMap E E') : IsQuasiIso f := by
  have g : ∀ {E : BChainCx K}, IsAcyclic E → ∀ n v, dout E n v = 0 → ∃ w, v = lin (E.d n) w := by
    intro E h n v hv
    obtain ⟨w, hw⟩ := h n ⟨v, (cyc_iff E n v).2 hv⟩
    rw [lin_apply] at hw
    exact ⟨w, hw⟩
  rw [qi_iff]
  refine ⟨fun n u v hu hv _ => ?_, fun n z hz => ?_⟩
  · obtain ⟨a, ha⟩ := g h n u hu
    obtain ⟨c, hc⟩ := g h n v hv
    exact ⟨a - c, by rw [map_sub, ← ha, ← hc]⟩
  · obtain ⟨a, ha⟩ := g h' n z hz
    exact ⟨0, map_zero _, -a, by rw [map_zero, map_neg, ← ha, zero_sub]⟩

theorem zero_acyc (K : FieldData) : IsAcyclic (zeroCx K) := fun _ _ =>
  ⟨fun j => (show Fin 0 from j).elim0, funext fun j => (show Fin 0 from j).elim0⟩

def zobj (K : FieldData) : ZeroObj (acycCat K) where
  zero := ⟨zeroCx K, zero_acyc K⟩
  toObj := fun X => ⟨⟨fun _ _ j => (show Fin 0 from j).elim0, fun n => by
    funext a c; exact (show Fin 0 from c).elim0⟩, acyc_qi (zero_acyc K) X.2 _⟩
  fromObj := fun X => ⟨⟨fun _ j _ => (show Fin 0 from j).elim0, fun n => by
    funext a c; exact (show Fin 0 from a).elim0⟩, acyc_qi X.2 (zero_acyc K) _⟩
  to_uniq := fun X f => by
    apply Subtype.ext
    apply cm_ext
    funext n a c; exact (show Fin 0 from c).elim0
  from_uniq := fun X f => by
    apply Subtype.ext
    apply cm_ext
    funext n a c; exact (show Fin 0 from a).elim0

theorem nt_htpy {C D : SmallCat} {F G : CatFunctor C D} (η : NatTrans F G) :
    Nonempty (CatNerveHtpy (nerveOfFunctor F) (nerveOfFunctor G)) :=
  ⟨{ h0 := η.app
     diag := fun {X Y} f => D.comp (η.app Y) (F.map f)
     lower_tri := fun _ => rfl
     upper_tri := fun f => (η.naturality f).symm }⟩

theorem z_from {C : SmallCat} (z : ZeroObj C) :
    Nonempty (CatNerveHtpy (nerveOfFunctor (constFunctor C C z.zero)) (catNerveId C)) :=
  nt_htpy (F := constFunctor C C z.zero) (G := functorId C)
    ⟨z.toObj, fun {_ Y} _ => (z.to_uniq Y _).trans (z.to_uniq Y _).symm⟩

theorem z_to {C : SmallCat} (z : ZeroObj C) :
    Nonempty (CatNerveHtpy (catNerveId C) (nerveOfFunctor (constFunctor C C z.zero))) :=
  nt_htpy (F := functorId C) (G := constFunctor C C z.zero)
    ⟨z.fromObj, fun {X _} _ => (z.from_uniq X _).trans (z.from_uniq X _).symm⟩

def wdim : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 1
  | _ + 3 => 0

def d0 : Mat f2Field 1 3 := fun _ j => decide (j.val = 0)
def d1 : Mat f2Field 3 1 := fun i _ => decide (i.val = 2)
def i1 : Mat f2Field 3 1 := fun i _ => decide (i.val = 1)
def p1 : Mat f2Field 1 3 := fun _ j => decide (j.val = 1)

def wd : ∀ n, Mat f2Field (wdim n) (wdim (n+1))
  | 0 => d0
  | 1 => d1
  | _ + 2 => matZero f2Field _ _

def B (x : f2Field.Carrier) : Bool := x

theorem wdd0 : ∀ a c : Fin 1, B (matMul f2Field d0 d1 a c) = false := by decide +kernel

def wE : BChainCx f2Field where
  top := 2
  dim := wdim
  dim_support := fun n hn => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    rfl
  d := wd
  dd_zero := fun n => by
    cases n with
    | zero => funext a c; exact wdd0 a c
    | succ n => funext a c; exact (show Fin 0 from c).elim0

def wb : ℕ → ℕ := fun n => if n = 1 then 1 else 0

def wi : ∀ n, Mat f2Field (wE.dim n) (wb n)
  | 0 => matZero f2Field _ _
  | 1 => i1
  | _ + 2 => matZero f2Field _ _

def wp : ∀ n, Mat f2Field (wb n) (wE.dim n)
  | 0 => matZero f2Field _ _
  | 1 => p1
  | _ + 2 => matZero f2Field _ _

theorem w1 : ∀ a c : Fin 1, B (matMul f2Field p1 i1 a c) = B (matId f2Field 1 a c) := by
  decide +kernel
theorem w2 : ∀ a c : Fin 1, B (matMul f2Field d0 i1 a c) = false := by decide +kernel
theorem w3 : ∀ a c : Fin 1, B (matMul f2Field p1 d1 a c) = false := by decide +kernel
theorem w4 : ∀ v : Fin 1 → Bool, ∃ w : Fin 3 → Bool, ∀ r : Fin 1,
    v r = B (matVec f2Field d0 w r) := by decide +kernel
theorem w5 : ∀ v : Fin 3 → Bool, (∀ r : Fin 1, B (matVec f2Field d0 v r) = false) →
    ∃ w : Fin 1 → Bool, ∀ r : Fin 3,
    B (vecAdd f2Field v (vecNeg f2Field (matVec f2Field i1 (matVec f2Field p1 v))) r) =
      B (matVec f2Field d1 w r) := by
  decide +kernel
theorem w6 : ∀ v : Fin 1 → Bool, (∀ r : Fin 3, B (matVec f2Field d1 v r) = false) →
    ∀ r, v r = false := by decide +kernel

theorem q4 {K : FieldData} {a c e : ℕ} (A : Mat K a c) (C : Mat K c a) (D : Mat K a e)
    (v : Vec K a) (w : Vec K e)
    (h : vecAdd K v (vecNeg K (matVec K A (matVec K C v))) = matVec K D w) :
    @HSub.hSub (V K a) (V K a) (V K a) _ v (lin A (lin C v)) = lin D w := by
  have h1 := (q2 _ _ _ _).1 h
  have h2 : matVec K A (matVec K C v) = lin A (lin C v) :=
    (lin_apply A _).trans (congrArg (lin A) (lin_apply C v))
  exact (congrArg (fun x : V K a => @HSub.hSub (V K a) (V K a) (V K a) _ v x) h2).symm.trans h1

theorem lin_sub0 {K : FieldData} {a c : ℕ} (A : Mat K a c) (h : c = 0) : lin A = 0 := by
  subst h
  apply LinearMap.ext
  intro x
  rw [Subsingleton.elim x 0, map_zero, map_zero]

theorem lin_sub1 {K : FieldData} {a c : ℕ} (A : Mat K a c) (h : a = 0) : lin A = 0 := by
  subst h
  apply LinearMap.ext
  intro x
  exact Subsingleton.elim _ _

theorem wSD : SD wE wb wi wp where
  pi := fun n => by
    match n with
    | 0 => exact LinearMap.ext fun x => funext fun j => (show Fin 0 from j).elim0
    | 1 =>
      change lin p1 ∘ₗ lin i1 = LinearMap.id
      rw [← lin_mul, ← lin_id]
      exact congrArg lin (funext fun a => funext fun c => w1 a c)
    | n + 2 => exact LinearMap.ext fun x => funext fun j => (show Fin 0 from j).elim0
  di := fun n => by
    match n with
    | 0 => rfl
    | 1 =>
      change lin d0 ∘ₗ lin i1 = 0
      rw [← lin_mul, ← lin_zero]
      exact congrArg lin (funext fun a => funext fun c => w2 a c)
    | n + 2 => rw [lin_sub0 (wi (n+2)) rfl, LinearMap.comp_zero]
  pd := fun n => by
    match n with
    | 0 => rw [lin_sub1 (wp 0) rfl, LinearMap.zero_comp]
    | 1 =>
      change lin p1 ∘ₗ lin d1 = 0
      rw [← lin_mul, ← lin_zero]
      exact congrArg lin (funext fun a => funext fun c => w3 a c)
    | n + 2 => rw [lin_sub1 (wp (n+2)) rfl, LinearMap.zero_comp]
  ex := fun n v hv => by
    match n, v, hv with
    | 0, v, _ =>
      obtain ⟨w, hw⟩ := w4 v
      refine ⟨w, ?_⟩
      rw [lin_sub0 (wi 0) rfl, LinearMap.zero_apply, sub_zero]
      have h1 : @Eq (Vec f2Field 1) v (matVec f2Field d0 w) := funext hw
      exact h1.trans (lin_apply d0 w)
    | 1, v, hv =>
      have hv' : matVec f2Field d0 v = vecZero f2Field 1 := (lin_apply d0 v).trans hv
      obtain ⟨w, hw⟩ := w5 v (fun r => congrFun hv' r)
      exact ⟨w, q4 i1 p1 d1 v w (funext hw)⟩
    | 2, v, hv =>
      have hv' : matVec f2Field d1 v = vecZero f2Field 3 := (lin_apply d1 v).trans hv
      have h0 := w6 v (fun r => congrFun hv' r)
      have h1 : v = 0 := funext h0
      refine ⟨0, ?_⟩
      rw [h1, map_zero, map_zero, map_zero, sub_zero]
    | n + 3, v, hv => exact ⟨0, funext fun j => (show Fin 0 from j).elim0⟩

end OMA.P223281

open OMA.S_mo_223281 OMA.P223281 in
theorem OMA.solution : type_of% @OMA.S_mo_223281.main := by
  refine ⟨⟨fun C D F G η => nt_htpy η, fun C z => ⟨z_from z, z_to z⟩,
    fun V C I H η ε => ⟨nt_htpy η, nt_htpy ε⟩⟩, fun K => ⟨zobj K, rfl, z_from _⟩,
    ⟨fun K E => ?_, fun K E E' f hf => euler_inv f hf, fun K E hE => deg0 E hE, gl_bij⟩, ?_⟩
  · obtain ⟨b, i, p, h, hs, he⟩ := full E
    obtain ⟨incl, proj, h1, h2, h3⟩ := h.qi E.top hs
    exact ⟨b, hs, incl, proj, h1, h2, h3, he⟩
  · refine ⟨wE, rfl, rfl, rfl, rfl, fun h => ?_, fun h => ?_, by decide +kernel, ?_⟩
    · exact Bool.noConfusion (show true = false from
        congrFun (congrFun h (⟨0, by decide⟩ : Fin 1)) (⟨0, by decide⟩ : Fin 3))
    · exact Bool.noConfusion (show true = false from
        congrFun (congrFun h (⟨2, by decide⟩ : Fin 3)) (⟨0, by decide⟩ : Fin 1))
    · have hs : ∀ n, 2 < n → wb n = 0 := fun n hn => if_neg (by omega)
      obtain ⟨incl, proj, h1, h2, -⟩ := wSD.qi 2 hs
      exact ⟨hs, incl, proj, h1, h2⟩
