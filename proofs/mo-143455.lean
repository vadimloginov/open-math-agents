import OMAStatements.S_mo_143455
import Mathlib

-- Problem: mo-143455
-- Upstream: https://mathoverflow.net/questions/143455
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_143455
namespace OMA.Aux_mo_143455

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
variable {n : ℕ} {p q : X → Prop}

noncomputable def splitB : Baire ≃ᵐ Baire × Baire :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℕ) Equiv.natSumNatEquivNat.symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => ℕ))

lemma sc (h : SigmaLevel n p) (e : ∀ x, p x ↔ q x) : SigmaLevel n q :=
  (show p = q from funext fun x => propext (e x)) ▸ h

lemma pre (h : SigmaLevel n p) {f : Y → X} (hf : Measurable f) :
    SigmaLevel n (fun y => p (f y)) := by
  induction n generalizing X Y with
  | zero => exact hf h
  | succ k ih =>
    rw [SigmaLevel] at h ⊢
    obtain ⟨r, hr, e⟩ := h
    exact ⟨_, ih hr ((hf.comp measurable_fst).prodMk measurable_snd), fun y => e (f y)⟩

lemma both (n : ℕ) : ∀ {X : Type} [MeasurableSpace X] {p q : X → Prop},
    SigmaLevel n p → SigmaLevel n q →
    SigmaLevel n (fun x => p x ∧ q x) ∧ SigmaLevel n (fun x => p x ∨ q x) := by
  induction n with
  | zero =>
    intro X _ p q a b
    rw [SigmaLevel] at a b
    exact ⟨a.inter b, a.union b⟩
  | succ k ih =>
    intro X _ p q a b
    simp only [SigmaLevel] at a b ⊢
    obtain ⟨r, hr, er⟩ := a
    obtain ⟨s, hs, es⟩ := b
    constructor
    · have h := ih (pre hr (measurable_fst.prodMk
        (splitB.measurable.fst.comp measurable_snd) (α := X × Baire)))
        (pre hs (measurable_fst.prodMk (splitB.measurable.snd.comp measurable_snd)))
      refine ⟨_, h.2, fun x => ?_⟩
      rw [er, es]
      constructor
      · rintro ⟨⟨u, hu⟩, v, hv⟩
        exact ⟨splitB.symm (u,v), by simp [hu, hv]⟩
      · rintro ⟨w, hw⟩
        exact ⟨⟨_, fun t => hw (.inl t)⟩, _, fun t => hw (.inr t)⟩
    · refine ⟨_, (ih hr hs).1, fun x => ?_⟩
      rw [er, es]
      grind

lemma sa (a : SigmaLevel n p) (b : SigmaLevel n q) :
    SigmaLevel n (fun x => p x ∧ q x) := (both n a b).1
lemma so (a : SigmaLevel n p) (b : SigmaLevel n q) :
    SigmaLevel n (fun x => p x ∨ q x) := (both n a b).2

lemma liftPi (a : PiLevel n p) : SigmaLevel (n+1) p := by
  rw [SigmaLevel]
  exact ⟨_, pre a (measurable_fst (β := Baire)), fun x => by simp⟩

lemma borel (n : ℕ) (h : MeasurableSet {x | p x}) : SigmaLevel n p := by
  induction n generalizing p with
  | zero => exact h
  | succ k ih => exact liftPi (ih h.compl)

lemma proj {r : X × Baire → Prop} (h : SigmaLevel (n+1) r) :
    SigmaLevel (n+1) (fun x => ∃ y, r (x,y)) := by
  rw [SigmaLevel] at h ⊢
  obtain ⟨s, hs, e⟩ := h
  let f : X × Baire → (X × Baire) × Baire :=
    fun z => ((z.1,(splitB z.2).1),(splitB z.2).2)
  have hf : Measurable f := (measurable_fst.prodMk
    (splitB.measurable.fst.comp measurable_snd)).prodMk
    (splitB.measurable.snd.comp measurable_snd)
  refine ⟨_, pre hs hf, fun x => ?_⟩
  simp only [e]
  constructor
  · rintro ⟨u,v,hv⟩
    exact ⟨splitB.symm (u,v), by simpa [f]⟩
  · rintro ⟨w,hw⟩
    exact ⟨(splitB w).1, (splitB w).2, hw⟩

def Rel (n : ℕ) (v p : X → Prop) : Prop :=
  ∃ q, SigmaLevel n q ∧ ∀ x, v x → (q x ↔ p x)

def D (n : ℕ) (v p : X → Prop) := Rel n v p ∧ Rel n v (fun x => ¬ p x)

variable {v : X → Prop}

lemma dn (a : D n v p) : D n v (fun x => ¬ p x) :=
  ⟨a.2, by simpa using a.1⟩

lemma dc (a : D n v p) (e : ∀ x, v x → (p x ↔ q x)) : D n v q := by
  obtain ⟨⟨r, hr, er⟩, s, hs, es⟩ := a
  exact ⟨⟨r, hr, fun x h => (er x h).trans (e x h)⟩,
    s, hs, fun x h => (es x h).trans (not_congr (e x h))⟩

lemma da (a : D n v p) (b : D n v q) : D n v (fun x => p x ∧ q x) := by
  obtain ⟨⟨r, hr, er⟩, s, hs, es⟩ := a
  obtain ⟨⟨t, ht, et⟩, u, hu, eu⟩ := b
  exact ⟨⟨_, sa hr ht, fun x h => and_congr (er x h) (et x h)⟩,
    _, so hs hu, fun x h => by rw [es x h, eu x h]; tauto⟩

lemma dor (a : D n v p) (b : D n v q) : D n v (fun x => p x ∨ q x) :=
  dc (dn (da (dn a) (dn b))) (by intros; tauto)

lemma di (a : D n v p) (b : D n v q) : D n v (fun x => p x ↔ q x) :=
  dc (dor (da a b) (da (dn a) (dn b))) (by intros; tauto)

lemma gameQ (hn : n ≠ 0) {r : (X × Baire) × Baire → Prop}
    (a : D n (fun z => v z.1.1) r) :
    Rel (n+1) v (fun x => ∃ s, ∀ m, r ((x,s),m)) := by
  obtain ⟨t, ht, et⟩ := a.2
  have h : SigmaLevel (n+1) (fun z : X × Baire => ∀ m, ¬ t (z,m)) := by
    apply liftPi
    cases n with
    | zero => contradiction
    | succ k => exact sc (proj ht) (by simp)
  exact ⟨_, proj h, fun x hx => exists_congr fun s => forall_congr' fun m =>
    (not_congr (et ((x,s),m) hx)).trans not_not⟩

variable (N : CompleteNorm n) (C : ContinuousCodes)
def valid (x : Baire) := N.U (splitB x).1
noncomputable def arg (x y : Baire) := (C.eval ((splitB x).2,y), (splitB x).1)
def cut (x y : Baire) := N.belowSigma (arg C x y)

lemma marg {x y : X → Baire} (a : Measurable x) (b : Measurable y) :
    Measurable (fun z => arg C (x z) (y z)) :=
  (C.measurable_eval.comp ((splitB.measurable.snd.comp a).prodMk b)).prodMk
    (splitB.measurable.fst.comp a)

lemma dcut {x y : X → Baire} (a : Measurable x) (b : Measurable y)
    (h : ∀ z, v z → valid N (x z)) : D n v (fun z => cut N C (x z) (y z)) := by
  refine ⟨⟨_, pre N.sigma_class (marg C a b), fun _ _ => Iff.rfl⟩,
    _, pre N.pi_class (marg C a b), fun z hz => not_congr ?_⟩
  exact (N.pi_spec _ (h z hz) _).trans (N.sigma_spec _ (h z hz) _).symm

lemma deltaCut {x : Baire} (h : valid N x) : DeltaLevel n (cut N C x) := by
  obtain ⟨⟨_, a, e⟩, _, b, f⟩ := dcut N C (v := fun _ => True)
    (measurable_const (a := x)) measurable_id (fun _ _ => h)
  exact ⟨sc a fun y => e y trivial, sc b fun y => f y trivial⟩

abbrev PairB := Baire × Baire
abbrev Arena := (PairB × Baire) × Baire
def ok (x : PairB) := valid N x.1 ∧ valid N x.2

lemma dw (P : Plays) (B : Baire → Baire → Prop)
    (hb : ∀ y : Arena → Baire, Measurable y →
      D n (fun z : Arena => ok N z.1.1) (fun z => B z.1.1.2 (y z))) :
    D n (fun z : Arena => ok N z.1.1)
      (fun z => P.win (cut N C z.1.1.1) (B z.1.1.2) (z.1.2,z.2)) := by
  have hm : Measurable (fun z : Arena => (z.1.2,z.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hl : MeasurableSet {z : Arena | P.legal (z.1.2,z.2)} := hm P.measurable_legal
  exact da ⟨⟨_, borel n hl, fun _ _ => Iff.rfl⟩,
    _, borel n hl.compl, fun _ _ => Iff.rfl⟩
    (di (dcut N C (measurable_fst.comp (measurable_fst.comp measurable_fst))
      (P.measurable_left.comp hm) (fun _ h => h.1)) (hb _ (P.measurable_right.comp hm)))

lemma dg (hn : n ≠ 0) (G : WadgeGames n) (B : Baire → Baire → Prop)
    (db : ∀ x, valid N x → DeltaLevel n (B x))
    (hb : ∀ y : Arena → Baire, Measurable y →
      D n (fun z : Arena => ok N z.1.1) (fun z => B z.1.1.2 (y z))) :
    D (n+1) (ok N) (fun z => WadgeLE (cut N C z.1) (B z.2)) := by
  obtain ⟨_, a, e⟩ := gameQ hn (dw N C G.second B hb)
  obtain ⟨_, b, f⟩ := gameQ hn (dn (dw N C G.first B hb))
  exact ⟨⟨_, a, fun z h => (e z h).trans
    (G.second_spec _ _ (deltaCut N C h.1) (db _ h.2)).symm⟩,
    _, b, fun z h => (f z h).trans
    (G.first_spec _ _ (deltaCut N C h.1) (db _ h.2)).symm⟩

lemma up (a : SigmaLevel n p) : SigmaLevel (n+1) p := by
  induction n generalizing X with
  | zero => exact borel 1 a
  | succ k ih =>
    rw [SigmaLevel] at a ⊢
    obtain ⟨r,h,e⟩ := a
    exact ⟨r,ih h,e⟩

lemma cover (hn : n ≠ 0) (A : Baire → Prop) (h : DeltaLevel n A) :
    ∃ x, valid N x ∧ cut N C x = A := by
  obtain ⟨f, hf⟩ := N.complete A h.2
  let T := fun y => ∃ x, A x ∧ f x = y
  have ht : SigmaLevel n T := by
    have a := sa (pre h.1 (measurable_snd (α := Baire)))
      (borel n (measurableSet_eq_fun (f.continuous.measurable.comp measurable_snd)
        measurable_fst))
    cases n with
    | zero => contradiction
    | succ k => exact proj a
  obtain ⟨t,hu,ht'⟩ := N.bounded T ht (by
    rintro _ ⟨x,hx,rfl⟩
    exact (hf x).mp hx)
  obtain ⟨c,hc⟩ := C.codes f
  refine ⟨splitB.symm (t,c), by simpa [valid], ?_⟩
  funext x
  apply propext
  simp only [cut, arg, MeasurableEquiv.apply_symm_apply, hc, N.sigma_spec t hu]
  exact ⟨fun h => (hf x).mpr h.1, fun h => ⟨(hf x).mp h, ht' _ ⟨x,h,rfl⟩⟩⟩

variable {α : Ordinal.{0}} (R : WadgeRanking n α)

open scoped Classical in
noncomputable def score (x : Baire) : Set.Iio (Order.succ α) :=
  if h : valid N x then
    ⟨(R.rank ⟨cut N C x, deltaCut N C h⟩).val,
      Order.lt_succ_of_le (Set.mem_Iio.mp (R.rank ⟨cut N C x, deltaCut N C h⟩).property).le⟩
  else ⟨α, Order.lt_succ α⟩

lemma ontoScore (hn : n ≠ 0) : Function.Surjective (score N C R) := by
  intro y
  rcases (Order.lt_succ_iff.mp (Set.mem_Iio.mp y.property)).eq_or_lt with e|l
  · obtain ⟨f,hf⟩ := N.complete (fun _ => False)
      (borel n (by simp))
    let x := splitB.symm (f 0, (0 : Baire))
    have hx : ¬ valid N x := by simp [valid,x, ← hf]
    exact ⟨x, Subtype.ext (by simp [score,hx,e])⟩
  · obtain ⟨A,hA⟩ := R.onto ⟨y.val,l⟩
    obtain ⟨x,hx,ex⟩ := cover N C hn A.val A.property
    have ea : (⟨cut N C x, deltaCut N C hx⟩ : {A // DeltaLevel n A}) = A :=
      Subtype.ext ex
    refine ⟨x, Subtype.ext ?_⟩
    simp [score,hx,ea,hA]

lemma scoreD (hn : n ≠ 0) (G : WadgeGames n) :
    DeltaLevel (n+1) (fun z : PairB => score N C R z.1 ≤ score N C R z.2) := by
  have hb : ∀ y : Arena → Baire, Measurable y →
      D n (fun z : Arena => ok N z.1.1) (fun z => cut N C z.1.1.2 (y z)) :=
    fun _ hy => dcut N C (measurable_snd.comp (measurable_fst.comp measurable_fst))
      hy (fun _ h => h.2)
  have a := dg N C hn G (cut N C) (fun _ h => deltaCut N C h) hb
  have b := dg N C hn G (fun x y => ¬ cut N C x y)
    (fun _ h => ⟨(deltaCut N C h).2, sc (deltaCut N C h).1 (by simp)⟩)
    (fun y hy => dn (hb y hy))
  have d : D (n+1) (ok N) (fun z => score N C R z.1 ≤ score N C R z.2) := by
    apply dc (dor a b)
    intro z h
    simp only [score, dif_pos h.1, dif_pos h.2]
    exact (R.compare ⟨_,deltaCut N C h.1⟩ ⟨_,deltaCut N C h.2⟩).symm
  obtain ⟨⟨_,hp,ep⟩,_,hq,eq⟩ := d
  have nv : SigmaLevel n (fun x => ¬ valid N x) :=
    pre N.coanalytic splitB.measurable.fst
  have vl := pre (liftPi (p := valid N) nv) (measurable_fst (β := Baire))
  have vr := pre (liftPi (p := valid N) nv) (measurable_snd (α := Baire))
  have nl := pre (up nv) (measurable_fst (β := Baire))
  have nr := pre (up nv) (measurable_snd (α := Baire))
  have top (x y : Baire) (hy : ¬ valid N y) : score N C R x ≤ score N C R y := by
    change (score N C R x).val ≤ (score N C R y).val
    rw [show (score N C R y).val = α by simp [score,hy]]
    exact Order.lt_succ_iff.mp (Set.mem_Iio.mp (score N C R x).property)
  have low (x y : Baire) (hx : ¬ valid N x) (hy : valid N y) :
      ¬ score N C R x ≤ score N C R y := by
    apply not_le.mpr
    change (score N C R y).val < (score N C R x).val
    simp only [score,dif_neg hx,dif_pos hy]
    exact (R.rank ⟨_,deltaCut N C hy⟩).property
  constructor
  · apply sc (so nr (sa (sa vl vr) hp))
    intro z
    have := ep z
    have := top z.1 z.2
    have := low z.1 z.2
    grind [ok]
  · apply sc (sa vr (so nl (sa vl hq)))
    intro z
    have := eq z
    have := top z.1 z.2
    have := low z.1 z.2
    grind [ok]

end OMA.Aux_mo_143455

open OMA.Aux_mo_143455

theorem OMA.solution : type_of% @OMA.S_mo_143455.main := by
  intro n odd α N C G R
  have hn : n ≠ 0 := by rintro rfl; simp at odd
  apply lt_of_lt_of_le (Order.lt_succ α)
  unfold projectiveOrdinal
  apply le_csSup
  · refine ⟨(Order.succ (Cardinal.mk Baire)).ord, ?_⟩
    rintro β ⟨r,hr,_⟩
    have h := Cardinal.mk_le_of_surjective (Ordinal.ToType.mk.surjective.comp hr)
    rw [Cardinal.mk_toType] at h
    exact (Cardinal.lt_ord.mpr (Order.lt_succ_of_le h)).le
  · exact ⟨score N C R, ontoScore N C R hn, scoreD N C R hn G⟩
