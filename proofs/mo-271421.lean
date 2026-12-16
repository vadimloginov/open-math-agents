import OMAStatements.S_mo_271421
import Mathlib

-- Problem: mo-271421
-- Upstream: https://mathoverflow.net/questions/271421
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_271421
open OMA.S_mo_271421

def bits : Grp0 where
  Carrier := Bool
  one := false
  mul := Bool.xor
  inv := id
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide
  mul_inv_cancel := by decide

def act (s : Bool) : GrpAct bits (Option Bool) where
  smul g := Option.map (Bool.xor (s && g))
  one_smul := by rintro (_|(_|_)) <;> cases s <;> rfl
  mul_smul := by
    change ∀ g h : Bool, ∀ x : Option Bool, _ = _
    cases s <;> rintro (_|_) (_|_) (_|(_|_)) <;> rfl

def sys (s : Bool) : ReductiveParabolicSystem where
  geomG := bits
  gal := bits
  P := Option Bool
  le x y := x = y ∨ y = none
  isBorel x := x ≠ none
  top := none
  conj := act true
  galAct := act s
  le_refl _ := .inl rfl
  le_antisymm := by grind
  le_trans := by grind
  le_top _ := .inr rfl
  top_fixed _ := rfl
  borel_exists := ⟨some true, by simp⟩
  borel_minimal := by grind
  borel_le_of_parabolic := by
    rintro (_|b)
    · exact ⟨some true, by simp⟩
    · exact ⟨some b, by simp⟩
  borel_conj := by
    rintro (_|a) (_|b) ha hb <;> try contradiction
    exact ⟨a ^^ b, by cases a <;> cases b <;> rfl⟩
  isBorel_of_conj := by rintro g (_|b) h <;> [contradiction; exact nofun]
  isBorel_of_gal := by rintro g (_|b) h <;> [contradiction; exact nofun]
  gal_le := by rintro g x y (rfl|rfl) <;> [left; right] <;> rfl
  conj_le := by rintro g x y (rfl|rfl) <;> [left; right] <;> rfl
  gal_conj_preserve := by
    rintro g x _ ⟨h,rfl⟩
    exact ⟨h, by
      change Bool at g h
      cases s <;> cases g <;> cases h <;> rcases x with _|(_|_) <;> rfl⟩
  std_conj_unique := by
    rintro b x _ hb hx hy ⟨g,rfl⟩
    cases x with
    | none => rfl
    | some a =>
      simp [act] at hx hy
      exact hx.symm.trans hy
  minFParabolic_exists := by
    cases s
    · exact ⟨some true, fun _ => rfl, by simp⟩
    · refine ⟨none, fun _ => rfl, ?_⟩
      rintro (_|(_|_)) h _ <;> first | rfl | exact absurd (h true) nofun
  minFParabolic_conj := by
    intro x y fx mx fy my
    cases s
    · have h (z : Option Bool) (m : ∀ q, IsFixed (act false) q →
          q = z ∨ z = none → q = z) : z ≠ none := by
        rintro rfl
        exact absurd (m (some true) (fun _ => rfl) (.inr rfl)) nofun
      have hx := h x mx
      have hy := h y my
      rcases x with _|a <;> rcases y with _|b <;> try contradiction
      exact ⟨a ^^ b, by cases a <;> cases b <;> rfl⟩
    · have h (z : Option Bool) (f : IsFixed (act true) z) : z = none := by
        rcases z with _|(_|_) <;> first | rfl | exact absurd (f true) nofun
      rw [h x fx, h y fy]
      exact ⟨false,rfl⟩

theorem minimal (S : ReductiveParabolicSystem) (p : S.P) (hp : IsMinFParabolic S p) :
    IsQuasiSplit S ↔ S.isBorel p := by
  refine ⟨?_, fun h => ⟨p,h,hp.1⟩⟩
  rintro ⟨b,hb,fb⟩
  obtain ⟨g,rfl⟩ := S.minFParabolic_conj b p fb
    (fun q _ => S.borel_minimal b q hb) hp.1 hp.2
  exact S.isBorel_of_conj g b hb

def index (S : ReductiveParabolicSystem) : TitsIndexData S where
  Delta := Unit
  resTrivial _ := ¬ IsQuasiSplit S
  minParabolic_isBorel_iff p hp := by simp [← minimal S p hp]

theorem forms (S : ReductiveParabolicSystem) (T : TitsIndexData S) :
    (IsQuasiSplit S ↔ Form1EveryMinSolvable S) ∧
    (IsQuasiSplit S ↔ Form1SomeMinSolvable S) ∧
    (IsQuasiSplit S ↔ Form2NoTrivialSimpleRoot T) ∧
    (IsQuasiSplit S ↔ Form3GaloisConjClass S) := by
  obtain ⟨p,hp⟩ := S.minFParabolic_exists
  refine ⟨⟨fun h q hq => (minimal S q hq).mp h, fun h => (minimal S p hp).mpr (h p hp)⟩,
    ⟨fun h => ⟨p,hp,(minimal S p hp).mp h⟩, ?_⟩,
    (minimal S p hp).trans (T.minParabolic_isBorel_iff p hp), ?_⟩
  · rintro ⟨q,hq,bq⟩
    exact (minimal S q hq).mpr bq
  constructor
  · rintro ⟨b,hb,fb⟩ x hx
    obtain ⟨c,hc,lc⟩ := S.borel_le_of_parabolic x
    obtain ⟨g,hg⟩ := S.borel_conj c b hc hb
    have l := S.conj_le g c x lc
    rw [hg] at l
    refine ⟨_, ?_, g, rfl⟩
    intro γ
    have l' := S.gal_le γ _ _ l
    rw [fb γ] at l'
    apply S.std_conj_unique b _ _ hb l' l
    obtain ⟨a,ha⟩ := S.gal_conj_preserve γ x _ ⟨g,rfl⟩
    obtain ⟨d,hd⟩ := hx γ
    refine ⟨S.geomG.mul (S.geomG.mul g d) (S.geomG.inv a), ?_⟩
    rw [← ha, ← S.conj.mul_smul, S.geomG.mul_assoc, S.geomG.inv_mul_cancel,
      S.geomG.mul_one, S.conj.mul_smul, hd]
  · intro h
    obtain ⟨b,hb⟩ := S.borel_exists
    obtain ⟨_,fq,g,rfl⟩ := h b (fun γ => S.borel_conj _ _ (S.isBorel_of_gal γ b hb) hb)
    exact ⟨_,S.isBorel_of_conj g b hb,fq⟩

theorem fixed (H : FrobGrp) (h : LangSurjective H) (B : FrobBorelVariety H) :
    ∃ b, B.frobPt b = b := by
  obtain ⟨b,_⟩ := B.nonempty
  obtain ⟨a,ha⟩ := B.transitive (B.frobPt b) b
  obtain ⟨g,hg⟩ := h a
  rw [← hg] at ha
  unfold langMap at ha
  refine ⟨B.act.smul g b, ?_⟩
  rw [B.frob_compat]
  have e := congrArg (B.act.smul g) ha
  rwa [← B.act.mul_smul, ← H.grp.mul_assoc, H.grp.mul_inv_cancel, H.grp.one_mul] at e

theorem liftPt (T : SmoothLiftingTower) (x : T.pts 0) :
    ∃ L : TowerLimitPoint T, L.val 0 = x :=
  ⟨⟨Nat.rec (motive := T.pts) x T.liftStep, fun n => T.proj_liftStep n _⟩,rfl⟩

theorem good (D : GoodReductionLocalData) : IsQuasiSplit D.sys := by
  obtain ⟨b,h⟩ := fixed D.frobG D.langSurj D.frobBorel
  obtain ⟨L,_⟩ := liftPt _ (D.specialFiberToTower b h)
  exact ⟨_,(D.integralToRationalBorel L).property⟩

theorem shift (f : List Int) (x : Int) (k : Nat) :
    evalPoly (derivPolyAux (k+1) f) x =
    evalPoly (derivPolyAux k f) x + evalPoly f x := by
  induction f generalizing k with
  | nil => simp [derivPolyAux,evalPoly]
  | cons c cs ih =>
    simp only [derivPolyAux,evalPoly,ih (k+1),Int.ofNat_eq_natCast,Nat.cast_add,Nat.cast_one]
    ring

theorem derivative (c : Int) (cs : List Int) (x : Int) :
    evalPoly (derivPoly (c::cs)) x = evalPoly cs x + x * evalPoly (derivPoly cs) x := by
  rw [derivPoly, shift cs x 0]
  cases cs <;> simp [derivPoly,derivPolyAux,evalPoly,add_comm]

theorem taylor (f : List Int) (x d : Int) :
    ∃ r : Int, evalPoly f (x+d) = evalPoly f x + d * evalPoly (derivPoly f) x + d^2*r := by
  induction f with
  | nil => exact ⟨0, by simp [derivPoly,evalPoly]⟩
  | cons c cs ih =>
    obtain ⟨r,hr⟩ := ih
    refine ⟨evalPoly (derivPoly cs) x + (x+d)*r, ?_⟩
    rw [derivative,evalPoly,evalPoly,hr]
    ring

theorem newton (f : List Int) (m x u : Int)
    (hx : m ∣ evalPoly f x) (hu : m ∣ u * evalPoly (derivPoly f) x - 1) :
    ∃ a : Nat → Int, a 0 = x ∧ (∀ n, m^(n+1) ∣ evalPoly f (a n)) ∧
      (∀ n, m^(n+1) ∣ a (n+1) - a n) := by
  let a : Nat → Int := Nat.rec x (fun _ y => y + -u * evalPoly f y)
  have step (n : Nat) : a (n+1) = a n + -u * evalPoly f (a n) := rfl
  have inv (n : Nat) : m^(n+1) ∣ evalPoly f (a n) ∧
      m ∣ u * evalPoly (derivPoly f) (a n) - 1 := by
    induction n with
    | zero => exact ⟨by rw [pow_one]; exact hx,hu⟩
    | succ n ih =>
      let d := -u * evalPoly f (a n)
      have hd : m^(n+1) ∣ d := dvd_mul_of_dvd_right ih.1 _
      have dm : m ∣ d := dvd_trans (dvd_pow_self m (Nat.succ_ne_zero n)) hd
      change m^(n+1+1) ∣ evalPoly f (a n + d) ∧
        m ∣ u * evalPoly (derivPoly f) (a n + d) - 1
      constructor
      · obtain ⟨r,hr⟩ := taylor f (a n) d
        rw [hr,pow_succ m (n+1)]
        apply dvd_add
        · convert dvd_neg.mpr (mul_dvd_mul ih.1 ih.2) using 1
          dsimp [d]
          ring
        · rw [sq]
          exact dvd_mul_of_dvd_left (mul_dvd_mul hd dm) _
      · obtain ⟨r,hr⟩ := taylor (derivPoly f) (a n) d
        rw [hr]
        convert dvd_add ih.2 (dvd_mul_of_dvd_left dm
          (u * (evalPoly (derivPoly (derivPoly f)) (a n) + d*r))) using 1
        all_goals first | rfl | ring
  refine ⟨a,rfl,fun n => (inv n).1,fun n => ?_⟩
  rw [step,add_sub_cancel_left]
  exact dvd_mul_of_dvd_right (inv n).1 _

theorem splitEx : IsQuasiSplit (sys false) := ⟨some true, nofun, fun _ => rfl⟩

theorem nonsplit : ¬ IsQuasiSplit (sys true) := by
  rintro ⟨b,h,f⟩
  change Option Bool at b
  rcases b with _|(_|_)
  · exact h rfl
  · exact absurd (f true) nofun
  · exact absurd (f true) nofun

def fiber : FrobGrp where
  grp := bits
  frob _ := false
  frob_one := rfl
  frob_mul _ _ := rfl

def variety : FrobBorelVariety fiber where
  Pt := Bool
  act := {
    smul := Bool.xor
    one_smul := by decide
    mul_smul := bits.mul_assoc }
  frobPt _ := false
  nonempty := ⟨false,trivial⟩
  transitive a b := ⟨a ^^ b, by cases a <;> cases b <;> rfl⟩
  frob_compat _ _ := rfl

theorem model :
    ∃ M : GlobalReductiveModel Nat, M.badPlaces = [0,1] ∧
      ¬ IsQuasiSplit (M.localSys 0) ∧ ¬ IsQuasiSplit (M.localSys 1) ∧
      ∀ v, v ≠ 0 → v ≠ 1 → IsQuasiSplit (M.localSys v) := by
  obtain ⟨a,_,roots,_⟩ := newton [-2,1,1] 2 0 1 (by decide) (by decide)
  let T : SmoothLiftingTower := {
    pts n := {z : Int // z = a n ∧ (2 : Int)^(n+1) ∣ evalPoly [-2,1,1] z}
    proj n z := ⟨z.val - (a (n+1) - a n), by rw [z.property.1, sub_sub_cancel]; exact ⟨rfl,roots n⟩⟩
    liftStep n z := ⟨z.val + (a (n+1) - a n), by
      rw [z.property.1, add_sub_cancel]; exact ⟨rfl,roots _⟩⟩
    proj_liftStep _ _ := Subtype.ext (add_sub_cancel_right _ _) }
  let D : GoodReductionLocalData := {
    sys := sys false
    tits := index _
    frobG := fiber
    langSurj := fun h => ⟨h,bits.mul_one h⟩
    frobBorel := variety
    borelTower := T
    specialFiberToTower _ _ := ⟨a 0,rfl,roots 0⟩
    integralToRationalBorel _ := ⟨some true,nofun,fun _ => rfl⟩ }
  let M : GlobalReductiveModel Nat := {
    badPlaces := [0,1]
    localSys v := if v ∈ [0,1] then sys true else sys false
    localTits _ := index _
    goodData v h := ⟨D,by rw [if_neg h]⟩ }
  refine ⟨M,rfl,nonsplit,nonsplit,?_⟩
  intro v hv hw
  change IsQuasiSplit (if v ∈ [0,1] then sys true else sys false)
  rw [if_neg (by simp [hv,hw])]
  exact splitEx

end OMA.Aux_mo_271421

open OMA.S_mo_271421 OMA.Aux_mo_271421 in
theorem OMA.solution : type_of% @OMA.S_mo_271421.main := by
  refine ⟨forms, ⟨fun H => ⟨Iff.rfl, fixed H⟩,liftPt,?_⟩,
    ?_, ⟨sys false,index _,sys true,index _,splitEx,nonsplit⟩,model⟩
  · intro P M v hv
    obtain ⟨D,hD⟩ := M.goodData v hv
    have h : IsQuasiSplit (M.localSys v) := hD ▸ good D
    obtain ⟨e,_,t,c⟩ := forms _ (M.localTits v)
    exact ⟨h,e.mp h,t.mp h,c.mp h⟩
  · intro f m x u hx hu
    simpa only [Int.ofNat_eq_natCast,Nat.cast_pow] using newton f m x u hx hu
