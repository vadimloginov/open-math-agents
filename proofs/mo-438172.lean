import OMAStatements.S_mo_438172
import Mathlib

-- Problem: mo-438172
-- Upstream: https://mathoverflow.net/questions/438172
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_438172
open OMA.S_mo_438172

variable {G H : AbGrp}

lemma az (x : G.Carrier) : G.add x G.zero = x := by rw [G.add_comm, G.zero_add]
lemma nz (A : AbGrp) : A.neg A.zero = A.zero := by
  simpa only [az] using A.neg_add_cancel A.zero
lemma an (x : G.Carrier) : G.add x (G.neg x) = G.zero := by
  rw [G.add_comm, G.neg_add_cancel]
lemma cancel (x y : G.Carrier) : G.add (G.add x y) (G.neg y) = x := by
  rw [G.add_assoc, an, az]
lemma eqz (x y : G.Carrier) : G.add x (G.neg y) = G.zero ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ an y⟩
  rw [← az x, ← G.neg_add_cancel y, ← G.add_assoc, h, G.zero_add]
lemma nn (x : G.Carrier) : G.neg (G.neg x) = x := by
  apply (eqz _ _).mp
  exact G.neg_add_cancel _
lemma na (x y : G.Carrier) : G.neg (G.add x y) = G.add (G.neg x) (G.neg y) := by
  symm
  rw [← eqz, nn, G.add_assoc, G.add_comm x y, ← G.add_assoc (G.neg y),
    G.neg_add_cancel, G.zero_add, G.neg_add_cancel]

def D (K : Bicomplex) (n : ℕ) : AbHom (TotGrp K n) (TotGrp K (n+1)) where
  toFun := totDiffFun K n
  map_zero := by
    funext p q h
    cases p <;> cases q <;> simp only [TotGrp, totDiffFun, AbHom.map_zero, signNeg,
      nz, ite_self, AbGrp.zero_add]
    omega
  map_add := by
    intro x y
    funext p q h
    cases p <;> cases q <;> simp only [TotGrp, totDiffFun, AbHom.map_add, signNeg]
    · omega
    · split <;> simp only [na, AbGrp.add_assoc]
      all_goals
        congr 1
        rw [← AbGrp.add_assoc, AbGrp.add_comm _ ((K.dh _ _).toFun _) _, AbGrp.add_assoc]
  map_neg := by
    intro x
    funext p q h
    cases p <;> cases q <;> simp only [TotGrp, totDiffFun, AbHom.map_neg, signNeg, na]
    · omega
    · split <;> rfl

lemma ds (K : Bicomplex) (n : ℕ) (x : TotCarrier K n) :
    totDiffFun K (n+1) (totDiffFun K n x) = (TotGrp K (n+2)).zero := by
  funext p q h
  rcases p with _|_|p <;> rcases q with _|_|q <;>
    try omega
  all_goals simp only [TotGrp, totDiffFun, signNeg, AbHom.map_add, K.dh_sq, K.dv_sq,
    K.comm, AbGrp.zero_add]
  all_goals
    split_ifs <;> first | contradiction | omega | simp only [AbHom.map_neg, K.dv_sq, nz, az,
      AbGrp.neg_add_cancel, an]

def T (K : Bicomplex) : CochainComplex := ⟨TotGrp K, D K, ds K⟩
lemma ist (K : Bicomplex) : IsTotComplex K (T K) := ⟨fun _ => rfl, fun _ _ => rfl⟩

variable {A B C : CochainComplex}

lemma cb0 (A : CochainComplex) (n : ℕ) : IsCoboundary A n (A.obj n).zero := by
  cases n with
  | zero => rfl
  | succ n => exact ⟨_, (A.d n).map_zero⟩

lemma same (A : CochainComplex) (n : ℕ) (x : (A.obj n).Carrier) :
    Cohomologous A n x x := by unfold Cohomologous; rw [an]; exact cb0 _ _

lemma cd {n : ℕ} {x y : (A.obj n).Carrier} (h : Cohomologous A n x y) :
    (A.d n).toFun x = (A.d n).toFun y := by
  rw [← eqz, ← AbHom.map_neg, ← AbHom.map_add]
  cases n with
  | zero => exact (congrArg (A.d 0).toFun h).trans (A.d 0).map_zero
  | succ n =>
    obtain ⟨z,hz⟩ := h
    rw [← hz, A.d_sq]

lemma step {n : ℕ} (x y : (A.obj (n+1)).Carrier) (z : (A.obj n).Carrier)
    (h : Cohomologous A (n+1) y ((A.obj _).add x ((A.obj _).neg ((A.d n).toFun z)))) :
    Cohomologous A (n+1) y x := by
  obtain ⟨w,hw⟩ := h
  refine ⟨(A.obj n).add w ((A.obj n).neg z), ?_⟩
  rw [AbHom.map_add, AbHom.map_neg, hw, na, nn, ← AbGrp.add_assoc _ y, cancel]

lemma qi (f : CochainMap A B) (inj : ∀ n, IsAbInj (f.f n))
    (red : ∀ n x a, (B.d n).toFun x = (f.f (n+1)).toFun a →
      ∃ b, Cohomologous B n ((f.f n).toFun b) x) : IsQuasiIso f := by
  intro n
  constructor
  · intro x _ h
    cases n with
    | zero => exact inj 0 _ _ (Eq.trans h (f.f 0).map_zero.symm)
    | succ n =>
      obtain ⟨y,hy⟩ := h
      obtain ⟨b,hb⟩ := red n y x hy
      exact ⟨b, inj _ _ _ ((f.comm n b).symm.trans ((cd hb).trans hy))⟩
  · intro y hy
    obtain ⟨b,hb⟩ := red n y _ (Eq.trans hy (f.f _).map_zero.symm)
    exact ⟨b, inj _ _ _ ((f.comm n b).symm.trans ((cd hb).trans
      (Eq.trans hy (f.f _).map_zero.symm))), hb⟩

variable {K : Bicomplex}

def spike (n p q : ℕ) (a : (K.obj p q).Carrier) : TotCarrier K n :=
  fun i j _ => if hi : i = p then if hj : j = q then hi.symm ▸ hj.symm ▸ a
    else (K.obj i j).zero else (K.obj i j).zero

variable (e : VertAugmentation K A)

def edgeF (n : ℕ) (a : (A.obj n).Carrier) : TotCarrier K n
  | 0, q, h => (e.eps q).toFun (by obtain rfl : n = q := (by omega); exact a)
  | p+1, q, _ => (K.obj (p+1) q).zero

def edge : CochainMap A (T K) where
  f n := {
    toFun := edgeF e n
    map_zero := by
      funext p q h
      cases p with
      | zero => obtain rfl : n = q := (by omega); exact (e.eps n).map_zero
      | succ => rfl
    map_add := by
      intro a b
      funext p q h
      cases p with
      | zero => obtain rfl : n = q := (by omega); exact (e.eps n).map_add _ _
      | succ => exact (AbGrp.zero_add _ _).symm
    map_neg := by
      intro a
      funext p q h
      cases p with
      | zero => obtain rfl : n = q := (by omega); exact (e.eps n).map_neg _
      | succ => exact (nz _).symm }
  comm := by
    intro n a
    change totDiffFun K n (edgeF e n a) = edgeF e (n+1) ((A.d n).toFun a)
    funext p q h
    rcases p with _|_|p <;> cases q
    · omega
    · rename_i q
      obtain rfl : n = q := by omega
      exact e.comm_dv n a
    · obtain rfl : n = 0 := by omega
      exact e.dh_eps 0 a
    · rename_i q
      obtain rfl : n = q+1 := by omega
      simp only [totDiffFun, edgeF, e.dh_eps, AbHom.map_zero, signNeg, nz, ite_self,
        AbGrp.zero_add]
    · exact AbHom.map_zero _
    · simp only [totDiffFun, edgeF, AbHom.map_zero, signNeg, nz, ite_self, AbGrp.zero_add]

lemma lead (n p q : ℕ) (x : TotCarrier K n) (h : p+q=n)
    (hx : ∀ i j (w : i+j=n), p < i → x i j w = (K.obj i j).zero) :
    totDiffFun K n x (p+1) q (by omega) = (K.dh p q).toFun (x p q h) := by
  cases q with
  | zero => rfl
  | succ q =>
    simp only [totDiffFun, hx (p+1) q _ (by omega), AbHom.map_zero, signNeg, nz,
      ite_self, az]

lemma reduceEdge (E : HasExactRows K A e) (n : ℕ) (x : TotCarrier K n)
    (a : (A.obj (n+1)).Carrier) (dx : totDiffFun K n x = edgeF e (n+1) a)
    (m : ℕ) (hm : m ≤ n)
    (hx : ∀ i j (w : i+j=n), m < i → x i j w = (K.obj i j).zero) :
    ∃ b, Cohomologous (T K) n (edgeF e n b) x := by
  induction m generalizing x with
  | zero =>
    have h := lead n 0 n x (by omega) hx
    rw [dx] at h
    obtain ⟨b,hb⟩ := (E.2.1 n _).mp h.symm
    have he : edgeF e n b = x := by
      funext i j w
      cases i with
      | zero => obtain rfl : j = n := (by omega); exact hb
      | succ i => exact (hx _ _ _ (by omega)).symm
    exact ⟨b, he.symm ▸ same (T K) n x⟩
  | succ p ih =>
    cases n with
    | zero => omega
    | succ n =>
      let q := n-p
      have h := lead (n+1) (p+1) q x (by omega) hx
      rw [dx] at h
      obtain ⟨b,hb⟩ := (E.2.2 p q _).mp h.symm
      let z := spike (K := K) n p q b
      have hz : ∀ i j (w : i+j=n), p < i → z i j w = (K.obj i j).zero := by
        intro i j w hi
        simp [z, spike, hi.ne']
      let y : TotCarrier K (n+1) := (TotGrp K _).add x ((TotGrp K _).neg (totDiffFun K n z))
      have dy : totDiffFun K (n+1) y = edgeF e _ a := by
        change ((T K).d (n+1)).toFun ((T K).obj _ |>.add x
          (((T K).obj _).neg (((T K).d n).toFun z))) = _
        erw [AbHom.map_add, AbHom.map_neg, CochainComplex.d_sq, nz, az]
        exact dx
      have hy : ∀ i j (w : i+j=n+1), p < i → y i j w = (K.obj i j).zero := by
        intro i j w hi
        cases i with
        | zero => omega
        | succ i =>
          apply (eqz (x (i+1) j w) (totDiffFun K n z (i+1) j w)).mpr
          rw [lead n i j z (by omega) (fun u v t hu => hz u v t (by omega))]
          by_cases hip : i = p
          · subst i
            obtain rfl : j = q := by omega
            simpa [z, spike] using hb.symm
          · rw [hx _ _ _ (by omega), hz _ _ _ (by omega), AbHom.map_zero]
      obtain ⟨c,hc⟩ := ih y dy (by omega) hy
      exact ⟨c, step (A := T K) x _ z hc⟩

lemma qedge (E : HasExactRows K A e) : IsQuasiIso (edge e) := by
  apply qi
  · intro n a b h
    exact E.1 n a b (congrArg (fun x : TotCarrier K n => x 0 n (by omega)) h)
  · intro n x a h
    exact reduceEdge e E n x a h n le_rfl (by intros; omega)

section

variable (e : HorizAugmentation K A)

def colF (n : ℕ) (a : (A.obj n).Carrier) : TotCarrier K n
  | q, 0, h => (e.eta q).toFun (by obtain rfl : n = q := (by omega); exact a)
  | q, p+1, _ => (K.obj q (p+1)).zero

def col : CochainMap A (T K) where
  f n := {
    toFun := colF e n
    map_zero := by
      funext q p h
      cases p with
      | zero => obtain rfl : n = q := (by omega); exact (e.eta n).map_zero
      | succ => rfl
    map_add := by
      intro a b
      funext q p h
      cases p with
      | zero => obtain rfl : n = q := (by omega); exact (e.eta n).map_add _ _
      | succ => exact (AbGrp.zero_add _ _).symm
    map_neg := by
      intro a
      funext q p h
      cases p with
      | zero => obtain rfl : n = q := (by omega); exact (e.eta n).map_neg _
      | succ => exact (nz _).symm }
  comm := by
    intro n a
    change totDiffFun K n (colF e n a) = colF e (n+1) ((A.d n).toFun a)
    funext q p h
    rcases p with _|_|p <;> cases q
    · omega
    · rename_i q
      obtain rfl : n = q := by omega
      exact e.comm_dh n a
    · obtain rfl : n = 0 := by omega
      exact e.dv_eta 0 a
    · rename_i q
      obtain rfl : n = q+1 := by omega
      simp only [totDiffFun, colF, e.dv_eta, AbHom.map_zero, signNeg, nz, ite_self,
        AbGrp.zero_add]
    · exact AbHom.map_zero _
    · simp only [totDiffFun, colF, AbHom.map_zero, signNeg, nz, ite_self, AbGrp.zero_add]

lemma clead (n p q : ℕ) (x : TotCarrier K n) (h : q+p=n)
    (hx : ∀ i j (w : j+i=n), p < i → x j i w = (K.obj j i).zero) :
    totDiffFun K n x q (p+1) (by omega) = signNeg _ q ((K.dv q p).toFun (x q p h)) := by
  cases q with
  | zero => rfl
  | succ q =>
    simp only [totDiffFun, hx (p+1) q _ (by omega), AbHom.map_zero, AbGrp.zero_add]

lemma signzero (p : ℕ) (u : G.Carrier) (h : signNeg G p u = G.zero) : u = G.zero := by
  unfold signNeg at h
  split at h
  · exact h
  · rw [← nn u, h, nz]

lemma reduceCol (E : HasExactColumns K A e) (n : ℕ) (x : TotCarrier K n)
    (a : (A.obj (n+1)).Carrier) (dx : totDiffFun K n x = colF e (n+1) a)
    (m : ℕ) (hm : m ≤ n)
    (hx : ∀ i j (w : j+i=n), m < i → x j i w = (K.obj j i).zero) :
    ∃ b, Cohomologous (T K) n (colF e n b) x := by
  induction m generalizing x with
  | zero =>
    have h := clead n 0 n x (by omega) hx
    rw [dx] at h
    obtain ⟨b,hb⟩ := (E.2.1 n _).mp (signzero _ _ h.symm)
    have he : colF e n b = x := by
      funext j i w
      cases i with
      | zero => obtain rfl : j = n := (by omega); exact hb
      | succ i => exact (hx _ _ _ (by omega)).symm
    exact ⟨b, he.symm ▸ same (T K) n x⟩
  | succ p ih =>
    cases n with
    | zero => omega
    | succ n =>
      let q := n-p
      have h := clead (n+1) (p+1) q x (by omega) hx
      rw [dx] at h
      obtain ⟨u,hu⟩ := (E.2.2 q p _).mp (signzero _ _ h.symm)
      let b := signNeg _ q u
      have hb : signNeg _ q ((K.dv q p).toFun b) = x q (p+1) (by omega) := by
        unfold b signNeg
        split
        · exact hu
        · rw [AbHom.map_neg, nn, hu]
      let z := spike (K := K) n q p b
      have hz : ∀ i j (w : j+i=n), p < i → z j i w = (K.obj j i).zero := by
        intro i j w hi
        simp [z, spike, hi.ne']
      let y : TotCarrier K (n+1) := (TotGrp K _).add x ((TotGrp K _).neg (totDiffFun K n z))
      have dy : totDiffFun K (n+1) y = colF e _ a := by
        change ((T K).d (n+1)).toFun ((T K).obj _ |>.add x
          (((T K).obj _).neg (((T K).d n).toFun z))) = _
        erw [AbHom.map_add, AbHom.map_neg, CochainComplex.d_sq, nz, az]
        exact dx
      have hy : ∀ i j (w : j+i=n+1), p < i → y j i w = (K.obj j i).zero := by
        intro i j w hi
        cases i with
        | zero => omega
        | succ i =>
          apply (eqz (x j (i+1) w) (totDiffFun K n z j (i+1) w)).mpr
          rw [clead n i j z (by omega) (fun u v t hu => hz u v t (by omega))]
          by_cases hip : i = p
          · subst i
            obtain rfl : j = q := by omega
            simpa [z, spike] using hb.symm
          · rw [hx _ _ _ (by omega), hz _ _ _ (by omega), AbHom.map_zero]
            simp only [signNeg, nz, ite_self]
      obtain ⟨c,hc⟩ := ih y dy (by omega) hy
      exact ⟨c, step (A := T K) x _ z hc⟩

lemma qcol (E : HasExactColumns K A e) : IsQuasiIso (col e) := by
  apply qi
  · intro n a b h
    exact E.1 n a b (congrArg (fun x : TotCarrier K n => x n 0 (by omega)) h)
  · intro n x a h
    exact reduceCol e E n x a h n le_rfl (by intros; omega)

end

variable (S : ShortExactCochain A B C)

lemma adjust (n : ℕ) (b : (B.obj n).Carrier) (c : (C.obj n).Carrier)
    (h : Cohomologous C n ((S.p.f n).toFun b) c) :
    ∃ b', (S.p.f n).toFun b' = c ∧ Cohomologous B n b' b := by
  cases n with
  | zero => exact ⟨b, (eqz _ _).mp h, same _ _ _⟩
  | succ n =>
    obtain ⟨x,hx⟩ := h
    obtain ⟨y,hy⟩ := S.p_surj n x
    refine ⟨(B.obj _).add b ((B.obj _).neg ((B.d n).toFun y)), ?_, (B.obj n).neg y, ?_⟩
    · rw [AbHom.map_add, AbHom.map_neg, ← S.p.comm, hy, hx, na, nn,
        ← AbGrp.add_assoc, an, AbGrp.zero_add]
    · rw [AbHom.map_neg, AbGrp.add_comm _ b, cancel]

lemma pi0 (n : ℕ) (a : (A.obj n).Carrier) :
    (S.p.f n).toFun ((S.i.f n).toFun a) = (C.obj n).zero :=
  (S.exact n _).mpr ⟨a,rfl⟩

lemma reflectCycle (n : ℕ) (a : (A.obj n).Carrier)
    (h : IsCocycle B n ((S.i.f n).toFun a)) : IsCocycle A n a :=
  S.i_inj _ _ _ ((S.i.comm n a).symm.trans (Eq.trans h (S.i.f _).map_zero.symm))

lemma middle (n : ℕ) (b : (B.obj n).Carrier) (hb : IsCocycle B n b)
    (h : IsCoboundary C n ((S.p.f n).toFun b)) :
    ∃ a, IsCocycle A n a ∧ Cohomologous B n ((S.i.f n).toFun a) b := by
  obtain ⟨b',hp,hb'⟩ := adjust S n b (C.obj n).zero (by
    unfold Cohomologous
    rwa [nz, az])
  obtain ⟨a,ha⟩ := (S.exact n _).mp hp
  rw [← ha] at hb'
  exact ⟨a, reflectCycle S n a ((cd hb').trans hb), hb'⟩

lemma connect (n : ℕ) (c : (C.obj n).Carrier) (hc : IsCocycle C n c) :
    ∃ a, IsCocycle A (n+1) a ∧
      (IsCoboundary A (n+1) a ↔
        ∃ b, IsCocycle B n b ∧ Cohomologous C n ((S.p.f n).toFun b) c) ∧
      IsCoboundary B (n+1) ((S.i.f (n+1)).toFun a) := by
  obtain ⟨b,hb⟩ := S.p_surj n c
  obtain ⟨a,ha⟩ := (S.exact (n+1) ((B.d n).toFun b)).mp (by
    rw [← S.p.comm, hb]; exact hc)
  refine ⟨a, reflectCycle S _ a (by unfold IsCocycle; rw [ha, B.d_sq]), ?_, b, ha.symm⟩
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨(B.obj n).add b ((B.obj n).neg ((S.i.f n).toFun x)), ?_, ?_⟩
    · unfold IsCocycle
      rw [AbHom.map_add, AbHom.map_neg, S.i.comm, hx, ha, an]
    · rw [AbHom.map_add, AbHom.map_neg, pi0, nz, az, hb]
      exact same _ _ _
  · rintro ⟨y,hy,hyc⟩
    obtain ⟨z,hz,hzy⟩ := adjust S n y c hyc
    have dz := (cd hzy).trans hy
    obtain ⟨x,hx⟩ := (S.exact n ((B.obj n).add b ((B.obj n).neg z))).mp (by
      rw [AbHom.map_add, AbHom.map_neg, hb, hz, an])
    refine ⟨x, S.i_inj _ _ _ ?_⟩
    rw [← S.i.comm, hx, AbHom.map_add, AbHom.map_neg, dz, nz, az, ha]

def flatC (f : ℕ → AbGrp) : CochainComplex :=
  ⟨f, fun n => abZeroHom (f n) (f (n+1)), fun _ _ => rfl⟩

lemma flatB (f : ℕ → AbGrp) (n : ℕ) (x : (f n).Carrier) :
    IsCoboundary (flatC f) n x ↔ x = (f n).zero := by
  cases n with
  | zero => exact Iff.rfl
  | succ n =>
    constructor
    · rintro ⟨y,hy⟩
      exact hy.symm
    · intro h
      exact ⟨(f n).zero,h.symm⟩

lemma emB (F : AbGrp) (n k : ℕ) (x : ((EMComplex F n).obj k).Carrier) :
    IsCoboundary (EMComplex F n) k x ↔ x = ((EMComplex F n).obj k).zero :=
  flatB (EMComplex F n).obj k x

lemma ident (X Y : CochainComplex) (h : X = Y) : ∃ f : CochainMap X Y, IsQuasiIso f := by
  subst Y
  exact ⟨⟨fun _ => ⟨id,rfl,fun _ _ => rfl,fun _ => rfl⟩,fun _ _ => rfl⟩,
    fun _ => ⟨fun _ _ h => h,fun x h => ⟨x,h,same _ _ _⟩⟩⟩

lemma shiftE (F : AbGrp) (n : ℕ) :
    shiftDown (EMComplex F (n+1)) = EMComplex F n := by
  apply congrArg flatC (a₁ := (shiftDown (EMComplex F (n+1))).obj)
    (a₂ := (EMComplex F n).obj)
  funext k
  simp [shiftDown, EMComplex]

def grid : ℕ → ℕ → AbGrp
  | 0, 0 => ZGrp
  | 1, 0 => ZGrp
  | 0, 1 => ZGrp
  | _, _ => ZeroGrp

def oneZ : AbHom ZGrp ZGrp := ⟨id,rfl,fun _ _ => rfl,fun _ => rfl⟩

def hor : ∀ p q, AbHom (grid p q) (grid (p+1) q)
  | 0, 0 => oneZ
  | _, _ => abZeroHom _ _

def ver : ∀ p q, AbHom (grid p q) (grid p (q+1))
  | 0, 0 => oneZ
  | _, _ => abZeroHom _ _

def exK : Bicomplex where
  obj := grid
  dh := hor
  dv := ver
  dh_sq := by intro p q x; cases p <;> cases q <;> rfl
  dv_sq := by intro p q x; cases p <;> cases q <;> rfl
  comm := by intro p q x; cases p <;> cases q <;> rfl

def exV : VertAugmentation exK (EMComplex ZGrp 1) where
  eps
    | 0 => abZeroHom _ _
    | 1 => oneZ
    | _+2 => abZeroHom _ _
  dh_eps := by intro q a; rcases q with _|_|q <;> rfl
  comm_dv := by intro q a; rcases q with _|_|q <;> rfl

def exH : HorizAugmentation exK (EMComplex ZGrp 1) where
  eta
    | 0 => abZeroHom _ _
    | 1 => oneZ
    | _+2 => abZeroHom _ _
  dv_eta := by intro q a; rcases q with _|_|q <;> rfl
  comm_dh := by intro q a; rcases q with _|_|q <;> rfl

lemma trivialExact {U V : AbGrp} (f : AbHom U ZeroGrp) (g : AbHom ZeroGrp V) :
    IsExactAt f g := by
  intro b
  exact ⟨fun _ => ⟨U.zero,rfl⟩,fun _ => g.map_zero⟩

lemma leftExact : IsExactAt (abZeroHom ZeroGrp ZGrp) oneZ := by
  intro b
  exact ⟨fun h => ⟨(),h.symm⟩,fun ⟨_,h⟩ => h.symm⟩

lemma rightExact : IsExactAt oneZ (abZeroHom ZGrp ZeroGrp) := by
  intro b
  exact ⟨fun _ => ⟨b,rfl⟩,fun _ => rfl⟩

lemma rows : HasExactRows exK (EMComplex ZGrp 1) exV := by
  refine ⟨?_,?_,?_⟩
  · intro q a b h
    rcases q with _|_|q
    · rfl
    · exact h
    · rfl
  · intro q
    rcases q with _|_|q
    · exact leftExact
    · exact rightExact
    · exact trivialExact _ _
  · intro p q
    cases p <;> cases q
    · exact rightExact
    all_goals exact trivialExact _ _

lemma cols : HasExactColumns exK (EMComplex ZGrp 1) exH := by
  refine ⟨?_,?_,?_⟩
  · intro q a b h
    rcases q with _|_|q
    · rfl
    · exact h
    · rfl
  · intro q
    rcases q with _|_|q
    · exact leftExact
    · exact rightExact
    · exact trivialExact _ _
  · intro p q
    rcases p with _|_|p <;> cases q
    · exact rightExact
    all_goals exact trivialExact _ _

end OMA.Aux_mo_438172

open OMA.S_mo_438172 OMA.Aux_mo_438172

theorem OMA.solution : type_of% @OMA.S_mo_438172.main := by
  refine ⟨⟨fun K => ⟨T K, ist K⟩,
    fun K _ e h => ⟨T K, edge e, ist K, qedge e h⟩, ?_⟩, ?_,
    fun K _ _ e f h g => ⟨T K, edge e, col f, ist K, qedge e h, qcol f g⟩, ?_⟩
  · intro A B C S n
    refine ⟨middle S n, connect S n, ?_⟩
    rintro a _ ⟨b,hb⟩
    refine ⟨(S.p.f n).toFun b, b, ?_, rfl, hb.symm⟩
    unfold IsCocycle
    rw [S.p.comm, hb, pi0]
  · intro F n
    refine ⟨?_,?_,ident _ _ (shiftE F n)⟩
    · intro x
      refine ⟨rfl,fun y => ?_⟩
      unfold Cohomologous
      rw [emB, eqz]
    · intro k hk x _
      rw [emB]
      have h : (EMComplex F n).obj k = ZeroGrp := if_neg hk
      exact (show ∀ (G : AbGrp), G = ZeroGrp → ∀ u : G.Carrier, u = G.zero from
        by rintro _ rfl u; rfl) _ h x
  · refine ⟨exK,exV,exH,(1 : Int),rows,cols,rfl,?_⟩
    erw [emB]
    exact Int.one_ne_zero
