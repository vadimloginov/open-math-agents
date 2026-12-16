import OMAStatements.S_mo_268684
import Mathlib

-- Problem: mo-268684
-- Upstream: https://mathoverflow.net/questions/268684
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P268684
open OMA.S_mo_268684

instance grp (G : GroupObj) : Group G.Carrier where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.mul_left_inv

def toM {G H : GroupObj} (f : GroupHom G H) : G.Carrier →* H.Carrier where
  toFun := f.toFun
  map_one' := f.map_one
  map_mul' := f.map_mul

def ofM {G H : GroupObj} (f : G.Carrier →* H.Carrier) : GroupHom G H where
  toFun := f
  map_one := f.map_one
  map_mul := f.map_mul

def sg {α H : Type} [Group H] (f : α → H) : SignedGen α → H
  | SignedGen.pos a => f a
  | SignedGen.neg a => (f a)⁻¹

def ev {α H : Type} [Group H] (f : α → H) (w : List (SignedGen α)) : H := (w.map (sg f)).prod

theorem ev_app {α H : Type} [Group H] (f : α → H) (u v : List (SignedGen α)) :
    ev f (u ++ v) = ev f u * ev f v := by simp [ev]

section word
variable {α : Type} {R : List (SignedGen α) → List (SignedGen α) → Prop}
    {h1 : ∀ u v a, R (u ++ [SignedGen.pos a, SignedGen.neg a] ++ v) (u ++ v)}
    {h2 : ∀ u v a, R (u ++ [SignedGen.neg a, SignedGen.pos a] ++ v) (u ++ v)}
    {h3 : ∀ {w₁ w₂} (u v), R w₁ w₂ → R (u ++ w₁ ++ v) (u ++ w₂ ++ v)}

def wlift {H : Type} [Group H] (f : α → H) (h : ∀ w₁ w₂, R w₁ w₂ → ev f w₁ = ev f w₂) :
    (wordGroup R h1 h2 h3).Carrier →* H where
  toFun := Quot.lift (ev f) h
  map_one' := rfl
  map_mul' := by
    rintro ⟨u⟩ ⟨v⟩
    exact ev_app f u v

theorem wind (S : Subgroup (wordGroup R h1 h2 h3).Carrier)
    (h : ∀ a, (Quot.mk R [SignedGen.pos a] : (wordGroup R h1 h2 h3).Carrier) ∈ S)
    (x : (wordGroup R h1 h2 h3).Carrier) : x ∈ S := by
  obtain ⟨w⟩ := x
  induction w with
  | nil => exact S.one_mem
  | cons g w ih =>
    cases g with
    | pos a => exact S.mul_mem (h a) ih
    | neg a => exact S.mul_mem (S.inv_mem (h a)) ih
end word

theorem K0app (E : ExactCat) : ∀ {w₁ w₂ : List (SignedGen E.Obj)} (u v : List (SignedGen E.Obj)),
    K0Rel E w₁ w₂ → K0Rel E (u ++ w₁ ++ v) (u ++ w₂ ++ v) := fun u v h => by
  cases h with
  | cancel_pos_neg a b X =>
    simpa [List.append_assoc] using K0Rel.cancel_pos_neg (E := E) (u ++ a) (b ++ v) X
  | cancel_neg_pos a b X =>
    simpa [List.append_assoc] using K0Rel.cancel_neg_pos (E := E) (u ++ a) (b ++ v) X
  | zero_rel a b =>
    simpa [List.append_assoc] using K0Rel.zero_rel (E := E) (u ++ a) (b ++ v)
  | iso_rel a b iso =>
    simpa [List.append_assoc] using K0Rel.iso_rel (E := E) (u ++ a) (b ++ v) iso
  | ses_rel a b hses =>
    simpa [List.append_assoc] using K0Rel.ses_rel (E := E) (u ++ a) (b ++ v) hses

theorem P1app (E : ExactCat) : ∀ {w₁ w₂ : List (SignedGen (QSpan E))}
    (u v : List (SignedGen (QSpan E))),
    Pi1QRel E w₁ w₂ → Pi1QRel E (u ++ w₁ ++ v) (u ++ w₂ ++ v) := fun u v h => by
  cases h with
  | cancel_pos_neg a b e =>
    simpa [List.append_assoc] using Pi1QRel.cancel_pos_neg (E := E) (u ++ a) (b ++ v) e
  | cancel_neg_pos a b e =>
    simpa [List.append_assoc] using Pi1QRel.cancel_neg_pos (E := E) (u ++ a) (b ++ v) e
  | tree_trivial a b X =>
    simpa [List.append_assoc] using Pi1QRel.tree_trivial (E := E) (u ++ a) (b ++ v) X
  | span_iso a b hiso =>
    simpa [List.append_assoc] using Pi1QRel.span_iso (E := E) (u ++ a) (b ++ v) hiso
  | comp_rel a b hcomp =>
    simpa [List.append_assoc] using Pi1QRel.comp_rel (E := E) (u ++ a) (b ++ v) hcomp

theorem K0ind {E : ExactCat} (S : Subgroup (K0 E).Carrier) (h : ∀ X, K0.ofObj X ∈ S)
    (x : (K0 E).Carrier) : x ∈ S := wind (h3 := K0app E) S h x

theorem P1ind {E : ExactCat} (S : Subgroup (pi1Q E).Carrier) (h : ∀ X, pi1Q.ofSpan X ∈ S)
    (x : (pi1Q E).Carrier) : x ∈ S := wind (h3 := P1app E) S h x

theorem K0ext {E : ExactCat} {H : Type} [Group H] (f g : (K0 E).Carrier →* H)
    (h : ∀ X, f (K0.ofObj X) = g (K0.ofObj X)) (x : (K0 E).Carrier) : f x = g x :=
  K0ind (f.eqLocus g) h x

theorem P1ext {E : ExactCat} {H : Type} [Group H] (f g : (pi1Q E).Carrier →* H)
    (h : ∀ X, f (pi1Q.ofSpan X) = g (pi1Q.ofSpan X)) (x : (pi1Q E).Carrier) : f x = g x :=
  P1ind (f.eqLocus g) h x

theorem K0zero (E : ExactCat) : (K0.ofObj E.zero : (K0 E).Carrier) = 1 :=
  Quot.sound (K0Rel.zero_rel [] [])

theorem K0iso {E : ExactCat} {X Y : E.Obj} (h : ExactIso E X Y) :
    (K0.ofObj X : (K0 E).Carrier) = K0.ofObj Y :=
  Quot.sound (K0Rel.iso_rel [] [] h)

theorem K0ses {E : ExactCat} {X Y Z : E.Obj} {i : E.Hom X Y} {p : E.Hom Y Z} (h : E.SES i p) :
    (K0.ofObj X : (K0 E).Carrier) * K0.ofObj Z = K0.ofObj Y :=
  Quot.sound (K0Rel.ses_rel [] [] h)

theorem K0comm {E : ExactCat} (a b : (K0 E).Carrier) : a * b = b * a := by
  have h1 : ∀ X Y : E.Obj, (K0.ofObj X : (K0 E).Carrier) * K0.ofObj Y = K0.ofObj Y * K0.ofObj X := by
    intro X Y
    obtain ⟨i, p, h⟩ := E.biprod_ses_left X Y
    obtain ⟨i', p', h'⟩ := E.biprod_ses_right X Y
    rw [K0ses h, K0ses h']
  have h2 : ∀ (X : E.Obj) (x : (K0 E).Carrier), x * K0.ofObj X = K0.ofObj X * x := by
    intro X x
    have := K0ind (Subgroup.centralizer (Set.singleton (K0.ofObj X : (K0 E).Carrier))) (fun Y => by
      rw [Subgroup.mem_centralizer_iff]
      rintro _ rfl
      exact h1 X Y) x
    exact (Subgroup.mem_centralizer_iff.1 this _ rfl).symm
  have := K0ind (Subgroup.centralizer (Set.singleton b)) (fun Y => by
      rw [Subgroup.mem_centralizer_iff]
      rintro _ rfl
      exact h2 Y _) a
  exact (Subgroup.mem_centralizer_iff.1 this _ rfl).symm

def K0lift {E : ExactCat} {H : Type} [Group H] (f : E.Obj → H) (hz : f E.zero = 1)
    (hs : ∀ {X Y Z : E.Obj} {i : E.Hom X Y} {p : E.Hom Y Z}, E.SES i p → f X * f Z = f Y) :
    (K0 E).Carrier →* H :=
  wlift (h3 := K0app E) f (by
    intro w₁ w₂ h
    cases h with
    | cancel_pos_neg u v X => simp [ev, sg]
    | cancel_neg_pos u v X => simp [ev, sg]
    | zero_rel u v => simp [ev, sg, hz]
    | iso_rel u v iso =>
      have := hs (E.iso_ses iso.fwd iso.bwd iso.fwd_bwd iso.bwd_fwd)
      rw [hz, one_mul] at this
      simp [ev, sg, this]
    | ses_rel u v h =>
      have := hs h
      simp [ev, sg, ← this, mul_assoc])

def P1lift {E : ExactCat} {H : Type} [Group H] (f : QSpan E → H)
    (ht : ∀ X, f (QSpan.treeMono E X) = 1)
    (hi : ∀ {e₁ e₂}, QSpanIso E e₁ e₂ → f e₁ = f e₂)
    (hc : ∀ {e₁ e₂ e₃}, QSpanComp E e₁ e₂ e₃ → f e₂ * f e₁ = f e₃) :
    (pi1Q E).Carrier →* H :=
  wlift (h3 := P1app E) f (by
    intro w₁ w₂ h
    cases h with
    | cancel_pos_neg u v X => simp [ev, sg]
    | cancel_neg_pos u v X => simp [ev, sg]
    | tree_trivial u v X => simp [ev, sg, ht]
    | span_iso u v h => simp [ev, sg, hi h]
    | comp_rel u v h => simp [ev, sg, ← hc h, mul_assoc])

theorem Stree {E : ExactCat} (X : E.Obj) :
    (pi1Q.ofSpan (QSpan.treeMono E X) : (pi1Q E).Carrier) = 1 :=
  Quot.sound (Pi1QRel.tree_trivial [] [] X)

theorem Scomp {E : ExactCat} {e₁ e₂ e₃ : QSpan E} (h : QSpanComp E e₁ e₂ e₃) :
    (pi1Q.ofSpan e₂ : (pi1Q E).Carrier) * pi1Q.ofSpan e₁ = pi1Q.ofSpan e₃ :=
  Quot.sound (Pi1QRel.comp_rel [] [] h)

def me {E : ExactCat} {X Y : E.Obj} (j : E.Hom X Y) (hj : E.IsMono j) : QSpan E :=
  ⟨X, Y, X, E.id X, j, E.epi_id X, hj⟩
def ee {E : ExactCat} {Y Z : E.Obj} (q : E.Hom Y Z) (hq : E.IsEpi q) : QSpan E :=
  ⟨Z, Y, Y, q, E.id Y, hq, E.mono_id Y⟩

theorem Sme {E : ExactCat} {X Y : E.Obj} (j : E.Hom X Y) (hj : E.IsMono j) :
    (pi1Q.ofSpan (me j hj) : (pi1Q E).Carrier) = 1 := by
  have h : QSpanComp E (QSpan.treeMono E X) (me j hj) (QSpan.treeMono E Y) :=
    ⟨rfl, rfl, rfl, E.id E.zero, E.fromZero X, E.zero, E.fromZero X, E.fromZero E.zero,
      E.epi_id _, E.mono_fromZero _, (E.id_comp _).trans (E.comp_id _).symm,
      E.ses_zero_left X, E.ses_zero_left _, E.fromZero_unique _, (E.id_comp _).symm,
      (E.fromZero_unique _).symm⟩
  have := Scomp h
  rwa [Stree, Stree, mul_one] at this

theorem Sfac {E : ExactCat} (e : QSpan E) :
    (pi1Q.ofSpan e : (pi1Q E).Carrier) = pi1Q.ofSpan (ee e.epi e.isEpi) := by
  have h : QSpanComp E (ee e.epi e.isEpi) (me e.mono e.isMono) e :=
    ⟨rfl, rfl, rfl, E.id e.mid, E.id e.mid, E.zero, E.fromZero _, E.fromZero _,
      E.epi_id _, E.mono_id _, rfl,
      E.ses_zero_left _, E.ses_zero_left _, E.fromZero_unique _, (E.id_comp _).symm,
      (E.id_comp _).symm⟩
  have := Scomp h
  rw [Sme, one_mul] at this
  exact this.symm

theorem See {E : ExactCat} {X Y Z : E.Obj} {i : E.Hom X Y} {p : E.Hom Y Z} (h : E.SES i p) :
    (pi1Q.ofSpan (ee p (E.ses_epi h)) : (pi1Q E).Carrier) = pi1Q.ofSpan (QSpan.epiEdge E X) := by
  have hc : QSpanComp E (QSpan.treeMono E Z) (ee p (E.ses_epi h))
      ⟨E.zero, Y, X, E.toZero X, i, E.epi_toZero X, E.ses_mono h⟩ :=
    ⟨rfl, rfl, rfl, E.toZero X, i, X, i, E.id X, E.epi_toZero X, E.ses_mono h,
      (E.ses_comp_zero h).symm, h, E.ses_zero_right X, E.id_comp _, (E.comp_id _).symm,
      (E.comp_id _).symm⟩
  have := Scomp hc
  rw [Stree, mul_one] at this
  rw [this, Sfac]
  rfl

theorem Sses {E : ExactCat} {X Y Z : E.Obj} {i : E.Hom X Y} {p : E.Hom Y Z} (h : E.SES i p) :
    (pi1Q.ofSpan (QSpan.epiEdge E X) : (pi1Q E).Carrier) * pi1Q.ofSpan (QSpan.epiEdge E Z) =
      pi1Q.ofSpan (QSpan.epiEdge E Y) := by
  rw [← See h]
  exact Scomp ⟨rfl, rfl, rfl, p, E.id Y, X, i, i, E.ses_epi h, E.mono_id Y,
    (E.comp_id _).trans (E.id_comp _).symm, h, h, E.comp_id _, (E.toZero_unique _).symm,
    (E.comp_id _).symm⟩

theorem Saux {E : ExactCat} (z W : E.Obj) (hz : z = E.zero) (q : E.Hom W z) (hq : E.IsEpi q)
    (m : E.Hom W W) (hm : E.IsMono m) (h : m = E.id W) :
    (pi1Q.ofSpan ⟨z, W, W, q, m, hq, hm⟩ : (pi1Q E).Carrier) = pi1Q.ofSpan (QSpan.epiEdge E W) := by
  subst hz
  subst h
  obtain rfl := E.toZero_unique q
  rfl

theorem Szero (E : ExactCat) :
    (pi1Q.ofSpan (QSpan.epiEdge E E.zero) : (pi1Q E).Carrier) = 1 := by
  have h := Sses (E.ses_zero_left E.zero)
  exact mul_eq_left.mp h

def kc {E : ExactCat} (e : QSpan E) : (K0 E).Carrier := K0.ofObj (E.kerObj e.epi e.isEpi)

theorem kc_eq {E : ExactCat} (e : QSpan E) {K : E.Obj} {i : E.Hom K e.mid} (h : E.SES i e.epi) :
    kc e = K0.ofObj K := by
  obtain ⟨a, b, h1, h2, -⟩ := E.ses_ker_iso (E.ker_ses e.epi e.isEpi) h
  exact K0iso ⟨a, b, h1, h2⟩

theorem ker3 {E : ExactCat} {P Z X K₁ K₁₂ K₂ : E.Obj}
    {π₁ : E.Hom P Z} {q₁ : E.Hom Z X}
    {i₁ : E.Hom K₁ P} {i₁₂ : E.Hom K₁₂ P} {i₂ : E.Hom K₂ Z}
    (h1 : E.SES i₁ π₁) (h2 : E.SES i₁₂ (E.comp π₁ q₁)) (h3 : E.SES i₂ q₁) :
    (K0.ofObj K₁ : (K0 E).Carrier) * K0.ofObj K₂ = K0.ofObj K₁₂ := by
  obtain ⟨a, b, h⟩ := E.epi_comp_ker_ses h1 h2 h3
  exact K0ses h

def fwdM (E : ExactCat) : (K0 E).Carrier →* (pi1Q E).Carrier :=
  K0lift (fun X => pi1Q.ofSpan (QSpan.epiEdge E X)) (Szero E) (fun h => Sses h)

def bwdM (E : ExactCat) : (pi1Q E).Carrier →* (K0 E).Carrier :=
  P1lift kc
    (fun X => (kc_eq (QSpan.treeMono E X) (E.ses_zero_left E.zero)).trans (K0zero E))
    (by
      rintro ⟨s₁, t₁, m₁, ep₁, mn₁, hep₁, hmn₁⟩ ⟨s₂, t₂, m₂, ep₂, mn₂, hep₂, hmn₂⟩ ⟨hs, ht, θ, h1, h2⟩
      dsimp at hs ht θ h1 h2
      subst hs
      subst ht
      dsimp at h1 h2
      subst h1
      have := ker3 (E.iso_ses θ.fwd θ.bwd θ.fwd_bwd θ.bwd_fwd) (E.ker_ses _ hep₁) (E.ker_ses _ hep₂)
      rw [K0zero, one_mul] at this
      exact this.symm)
    (by
      rintro ⟨s₁, t₁, m₁, ep₁, mn₁, hep₁, hmn₁⟩ ⟨s₂, t₂, m₂, ep₂, mn₂, hep₂, hmn₂⟩
        ⟨s₃, t₃, m₃, ep₃, mn₃, hep₃, hmn₃⟩
        ⟨hm, hs, ht, π₁, π₂, K, k, k', a1, a2, a3, a4, a5, a6, a7, a8⟩
      dsimp at hm hs ht π₁ π₂ k k' a1 a2 a3 a4 a5 a6 a7 a8
      subst hm
      subst hs
      subst ht
      dsimp at a7 a8
      subst a7
      rw [kc_eq ⟨_, _, _, ep₂, mn₂, hep₂, hmn₂⟩ a4]
      exact ker3 a5 (E.ker_ses _ hep₃) (E.ker_ses _ hep₁))

def Phi (E : ExactCat) : GroupIso (K0 E) (pi1Q E) where
  toHom := ofM (fwdM E)
  invHom := ofM (bwdM E)
  left_inv := by
    refine K0ext ((bwdM E).comp (fwdM E)) (MonoidHom.id _) (fun X => ?_)
    exact kc_eq (QSpan.epiEdge E X) (E.ses_zero_right X)
  right_inv := by
    refine P1ext ((fwdM E).comp (bwdM E)) (MonoidHom.id _) (fun e => ?_)
    exact (See (E.ker_ses e.epi e.isEpi)).symm.trans (Sfac e).symm

theorem Phi_gen (E : ExactCat) (X : E.Obj) :
    (Phi E).toHom.toFun (K0.ofObj X) = pi1Q.ofSpan (QSpan.epiEdge E X) := rfl

theorem nat {E₁ E₂ : ExactCat} (F : ExactFunctor E₁ E₂) (hzero : F.obj E₁.zero = E₂.zero)
    (Φ₁ : GroupIso (K0 E₁) (pi1Q E₁)) (Φ₂ : GroupIso (K0 E₂) (pi1Q E₂))
    (h1 : ∀ X : E₁.Obj, Φ₁.toHom.toFun (K0.ofObj X) = pi1Q.ofSpan (QSpan.epiEdge E₁ X))
    (h2 : ∀ Y : E₂.Obj, Φ₂.toHom.toFun (K0.ofObj Y) = pi1Q.ofSpan (QSpan.epiEdge E₂ Y))
    (x : (K0 E₁).Carrier) :
    (pi1Q.map F hzero).toFun (Φ₁.toHom.toFun x) = Φ₂.toHom.toFun ((K0.map F).toFun x) := by
  refine K0ext ((toM (pi1Q.map F hzero)).comp (toM Φ₁.toHom))
    ((toM Φ₂.toHom).comp (toM (K0.map F))) (fun X => ?_) x
  change (pi1Q.map F hzero).toFun (Φ₁.toHom.toFun (K0.ofObj X)) =
    Φ₂.toHom.toFun (K0.ofObj (F.obj X))
  rw [h1, h2]
  exact Saux _ _ hzero _ _ _ _ (F.map_id X)

section serre
variable {A : ExactCat} {B : SerreSubcat A} (L : SerreLocalization A B)

theorem comp_one (x : (K0 (serreExactCat A B)).Carrier) :
    (K0.map L.s).toFun ((K0.map (serreIncl A B)).toFun x) = (K0 L.quotCat).one := by
  refine K0ext ((toM (K0.map L.s)).comp (toM (K0.map (serreIncl A B)))) 1 (fun X => ?_) x
  obtain ⟨h⟩ := (L.s_zero_iff X.1).2 X.2
  exact (K0iso h).trans (K0zero _)

theorem surj : IsSurjective (K0.map L.s) := by
  intro y
  refine K0ind (toM (K0.map L.s)).range (fun Y => ?_) y
  obtain ⟨h⟩ := L.liftObj_iso Y
  exact ⟨K0.ofObj (L.liftObj Y), K0iso h⟩

theorem exactA : IsExactAt (K0.map (serreIncl A B)) (K0.map L.s) := by
  refine ⟨comp_one L, ?_⟩
  let H := (toM (K0.map (serreIncl A B))).range
  haveI : H.Normal := ⟨fun n hn g => by
    rw [K0comm g n, mul_assoc, mul_inv_cancel, mul_one]; exact hn⟩
  let q : (K0 A).Carrier →* (K0 A).Carrier ⧸ H := QuotientGroup.mk' H
  have hB : ∀ X, B.mem X → q (K0.ofObj X) = 1 := fun X hX =>
    (QuotientGroup.eq_one_iff _).2 ⟨K0.ofObj (⟨X, hX⟩ : (serreExactCat A B).Obj), rfl⟩
  have hiso : ∀ X₁ X₂, Nonempty (ExactIso L.quotCat (L.s.obj X₁) (L.s.obj X₂)) →
      q (K0.ofObj X₁) = q (K0.ofObj X₂) := by
    intro X₁ X₂ h
    obtain ⟨Z, I₁, I₂, K₁, C₁, K₂, C₂, k₁, q₁, j₁, c₁, k₂, q₂, j₂, c₂, b1, b2, b3, b4, s1, s2, s3, s4⟩ :=
      L.iso_roof h
    rw [← K0ses s2, ← K0ses s4, map_mul, map_mul, hB _ b2, hB _ b4, mul_one, mul_one]
    have e1 := congrArg q (K0ses s1)
    have e2 := congrArg q (K0ses s3)
    rw [map_mul, hB _ b1, one_mul] at e1
    rw [map_mul, hB _ b3, one_mul] at e2
    rw [e1, e2]
  have tr : ∀ {X Y Z : L.quotCat.Obj}, ExactIso L.quotCat X Z → ExactIso L.quotCat Y Z →
      Nonempty (ExactIso L.quotCat X Y) := by
    intro X Y Z a b
    refine ⟨⟨L.quotCat.comp a.fwd b.bwd, L.quotCat.comp b.fwd a.bwd, ?_, ?_⟩⟩
    · rw [L.quotCat.comp_assoc, ← L.quotCat.comp_assoc b.bwd, b.bwd_fwd, L.quotCat.id_comp, a.fwd_bwd]
    · rw [L.quotCat.comp_assoc, ← L.quotCat.comp_assoc a.bwd, a.bwd_fwd, L.quotCat.id_comp, b.fwd_bwd]
  have hl : ∀ X Y, Nonempty (ExactIso L.quotCat (L.s.obj X) Y) →
      q (K0.ofObj (L.liftObj Y)) = q (K0.ofObj X) := by
    rintro X Y ⟨h⟩
    obtain ⟨h'⟩ := L.liftObj_iso Y
    exact hiso _ _ (tr h' h)
  let ψ : (K0 L.quotCat).Carrier →* (K0 A).Carrier ⧸ H :=
    K0lift (fun Y => q (K0.ofObj (L.liftObj Y)))
      (hB _ ((L.s_zero_iff _).1 (L.liftObj_iso _)))
      (by
        intro X Y Z i p h
        obtain ⟨X₁, X₂, X₃, iA, pA, hs, i1, i2, i3⟩ := L.lift_ses h
        show q _ * q _ = q _
        rw [hl _ _ i1, hl _ _ i2, hl _ _ i3, ← map_mul, K0ses hs])
  intro y hy
  have h := K0ext (ψ.comp (toM (K0.map L.s))) q (fun X =>
    hl X (L.s.obj X) ⟨⟨L.quotCat.id _, L.quotCat.id _, L.quotCat.id_comp _, L.quotCat.id_comp _⟩⟩) y
  have h' : ψ ((K0.map L.s).toFun y) = q y := h
  rw [hy] at h'
  have h'' : q y = 1 := h'.symm.trans ψ.map_one
  exact (QuotientGroup.eq_one_iff y).1 h''

theorem pi_one (x : (pi1Q (serreExactCat A B)).Carrier) :
    (pi1Q.map L.s L.s_zero).toFun ((pi1Q.map (serreIncl A B) rfl).toFun x) =
          (pi1Q L.quotCat).one := by
  rw [← (Phi _).right_inv x, nat _ rfl (Phi _) (Phi A) (Phi_gen _) (Phi_gen _),
    nat _ L.s_zero (Phi _) (Phi _) (Phi_gen _) (Phi_gen _), comp_one]
  exact (Phi _).toHom.map_one

theorem fib (F E Q : PointedHomotopyData)
    (i : PointedHomotopyMap F E) (p : PointedHomotopyMap E Q)
    (eF : GroupIso (F.piSucc 0) (pi1Q (serreExactCat A B)))
    (eE : GroupIso (E.piSucc 0) (pi1Q A))
    (hi : ∀ x, eE.toHom.toFun ((i.mapSucc 0).toFun x) =
          (pi1Q.map (serreIncl A B) rfl).toFun (eF.toHom.toFun x))
    (h : HomotopyFibrationSeq F E Q i p) :
    ∃ d0 : GroupHom (Q.piSucc 1) (K0 (serreExactCat A B)),
          IsExactAt d0 (K0.map (serreIncl A B)) := by
  have N := nat (serreIncl A B) rfl (Phi _) (Phi A) (Phi_gen _) (Phi_gen _)
  refine ⟨ofM ((toM (Phi _).invHom).comp ((toM eF.toHom).comp (toM (h.boundary 0)))), ?_, ?_⟩
  · intro x
    change (K0.map (serreIncl A B)).toFun ((Phi _).invHom.toFun (eF.toHom.toFun ((h.boundary 0).toFun x))) = _
    rw [← (Phi A).left_inv ((K0.map (serreIncl A B)).toFun _), ← N, (Phi _).right_inv, ← hi,
      (h.exact_F 0).1, eE.toHom.map_one]
    exact (Phi A).invHom.map_one
  · intro y hy
    have h1 := N y
    rw [hy, (Phi A).toHom.map_one, ← eF.right_inv ((Phi _).toHom.toFun y), ← hi] at h1
    have h2 := congrArg eE.invHom.toFun h1
    rw [eE.left_inv, eE.invHom.map_one] at h2
    obtain ⟨x, hx⟩ := (h.exact_F 0).2 _ h2
    refine ⟨x, ?_⟩
    change (Phi _).invHom.toFun (eF.toHom.toFun ((h.boundary 0).toFun x)) = y
    rw [hx, eF.right_inv, (Phi _).left_inv]
end serre

/-! Part 3 -/
def triv : GroupObj where
  Carrier := Unit
  mul := fun _ _ => ()
  one := ()
  inv := fun _ => ()
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun _ => rfl
  mul_one := fun _ => rfl
  mul_left_inv := fun _ => rfl
  mul_right_inv := fun _ => rfl

def oneH (G H : GroupObj) : GroupHom G H := ofM 1

def PT : PointedHomotopyData := ⟨Unit, (), fun _ => triv⟩
def PE : PointedHomotopyData := ⟨Unit, (), fun n => match n with | 0 => triv | _ + 1 => intGroup⟩

theorem part3 : ∃ (F E B : PointedHomotopyData)
       (i : PointedHomotopyMap F E) (p : PointedHomotopyMap E B),
      (∀ x y : F.pi0, x = y) ∧
      (∀ x y : E.pi0, x = y) ∧
      (∀ x y : B.pi0, x = y) ∧
      IsExactAt (i.mapSucc 0) (p.mapSucc 0) ∧
      IsSurjective (p.mapSucc 0) ∧
      ¬ Nonempty (HomotopyFibrationSeq F E B i p) := by
  refine ⟨PT, PE, PT, ⟨fun _ => (), rfl, fun _ => oneH _ _⟩, ⟨fun _ => (), rfl, fun _ => oneH _ _⟩,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ⟨fun _ => rfl, fun _ _ => ⟨(), rfl⟩⟩,
    fun _ => ⟨(), rfl⟩, ?_⟩
  rintro ⟨h⟩
  obtain ⟨x, hx⟩ := (h.exact_E 1).2 (1 : Int) rfl
  have : (0 : Int) = 1 := hx
  omega

/-! Part 4 -/
def NH (m n : ℕ) : Type := {b : Bool // b = true → m = n ∧ m ≠ 0}
def can (m n : ℕ) : NH m n := ⟨decide (m = n ∧ m ≠ 0), by simp⟩
def nc {m n k : ℕ} (f : NH m n) (g : NH n k) : NH m k := ⟨f.1 && g.1, by
  intro h
  rw [Bool.and_eq_true] at h
  have h1 := f.2 h.1
  have h2 := g.2 h.2
  omega⟩

theorem NHext {m n : ℕ} {f g : NH m n} (h : f.1 = true ↔ g.1 = true) : f = g :=
  Subtype.ext (Bool.eq_iff_iff.2 h)

theorem can_val (m n : ℕ) : (can m n).1 = true ↔ (m = n ∧ m ≠ 0) := by simp [can]
theorem nc_val {m n k : ℕ} (f : NH m n) (g : NH n k) : (nc f g).1 = true ↔ (f.1 = true ∧ g.1 = true) := by
  simp [nc]

theorem can_comp {m n k : ℕ} (h : (m ≤ n ∧ n ≤ k) ∨ (n ≤ m ∧ k ≤ n)) :
    nc (can m n) (can n k) = can m k := by
  apply NHext
  rw [nc_val, can_val, can_val, can_val]
  omega

theorem can_zero_r {m : ℕ} (f : NH m 0) : f = can m 0 := by
  apply NHext
  rw [can_val]
  constructor
  · intro h; exact f.2 h
  · intro h; omega
theorem can_zero_l {m : ℕ} (f : NH 0 m) : f = can 0 m := by
  apply NHext
  rw [can_val]
  constructor
  · intro h; exact f.2 h
  · intro h; omega

theorem nc_id {m n : ℕ} (f : NH m n) : nc f (can n n) = f := by
  apply NHext
  rw [nc_val, can_val]
  constructor
  · exact fun h => h.1
  · intro h; have := f.2 h; exact ⟨h, rfl, by omega⟩
theorem id_nc {m n : ℕ} (f : NH m n) : nc (can m m) f = f := by
  apply NHext
  rw [nc_val, can_val]
  constructor
  · exact fun h => h.2
  · intro h; have := f.2 h; exact ⟨⟨rfl, by omega⟩, h⟩

theorem Niso {m n : ℕ} {f : NH m n} {g : NH n m} (h1 : nc f g = can m m) (h2 : nc g f = can n n) :
    m = n ∧ f = can m n := by
  have e1 : (nc f g).1 = true ↔ (can m m).1 = true := by rw [h1]
  have e2 : (nc g f).1 = true ↔ (can n n).1 = true := by rw [h2]
  rw [nc_val, can_val] at e1 e2
  have hf := f.2
  have key : m = n := by
    by_cases hm : m = 0
    · by_cases hn : n = 0
      · omega
      · exact (hf (e2.2 ⟨rfl, hn⟩).2).1
    · exact (hf (e1.2 ⟨rfl, hm⟩).1).1
  refine ⟨key, NHext ?_⟩
  rw [can_val]
  exact ⟨hf, fun h => (e1.2 ⟨rfl, h.2⟩).1⟩

def NC : ExactCat where
  Obj := ℕ
  Hom := NH
  id := fun m => can m m
  comp := nc
  id_comp := id_nc
  comp_id := nc_id
  comp_assoc := fun f g h => Subtype.ext (Bool.and_assoc _ _ _)
  zero := 0
  toZero := fun m => can m 0
  fromZero := fun m => can 0 m
  toZero_unique := can_zero_r
  fromZero_unique := can_zero_l
  IsMono := fun {m n} f => m ≤ n ∧ f = can m n
  IsEpi := fun {m n} f => n ≤ m ∧ f = can m n
  mono_id := fun _ => ⟨le_rfl, rfl⟩
  epi_id := fun _ => ⟨le_rfl, rfl⟩
  mono_fromZero := fun _ => ⟨Nat.zero_le _, rfl⟩
  epi_toZero := fun _ => ⟨Nat.zero_le _, rfl⟩
  mono_comp := by
    rintro X Y Z f g ⟨h1, rfl⟩ ⟨h2, rfl⟩
    exact ⟨h1.trans h2, can_comp (Or.inl ⟨h1, h2⟩)⟩
  epi_comp := by
    rintro X Y Z f g ⟨h1, rfl⟩ ⟨h2, rfl⟩
    exact ⟨h2.trans h1, can_comp (Or.inr ⟨h1, h2⟩)⟩
  SES := fun {X Y Z} i p => X + Z = Y ∧ i = can X Y ∧ p = can Y Z
  ses_mono := by
    rintro X Y Z i p ⟨h, h1, h2⟩
    exact ⟨by omega, h1⟩
  ses_epi := by
    rintro X Y Z i p ⟨h, h1, h2⟩
    exact ⟨by omega, h2⟩
  ses_comp_zero := by
    rintro X Y Z i p ⟨h, rfl, rfl⟩
    apply NHext
    rw [nc_val, nc_val, can_val, can_val, can_val, can_val]
    omega
  ses_zero_left := fun X => ⟨Nat.zero_add X, rfl, rfl⟩
  ses_zero_right := fun X => ⟨Nat.add_zero X, rfl, rfl⟩
  iso_ses := by
    intro X Y f g h1 h2
    obtain ⟨h, h'⟩ := Niso h1 h2
    exact ⟨(Nat.zero_add Y).trans h.symm, rfl, h'⟩
  biproduct := fun X Y => X + Y
  biprod_ses_left := fun X Y => ⟨can _ _, can _ _, rfl, rfl, rfl⟩
  biprod_ses_right := fun X Y => ⟨can _ _, can _ _, Nat.add_comm _ _, rfl, rfl⟩
  kerObj := fun {Y Z} _ _ => Y - Z
  kerHom := fun {Y Z} _ _ => can (Y - Z) Y
  ker_ses := by
    rintro Y Z p ⟨h, h'⟩
    exact ⟨Nat.sub_add_cancel h, rfl, h'⟩
  ses_ker_iso := by
    rintro X₁ X₂ Y Z i₁ i₂ p ⟨h1, rfl, h2⟩ ⟨h3, rfl, h4⟩
    obtain rfl : X₁ = X₂ := by omega
    exact ⟨can _ _, can _ _, id_nc _, id_nc _, id_nc _⟩
  epi_comp_ker_ses := by
    rintro P Z X K₁ K₁₂ K₂ π₁ q₁ i₁ i₁₂ i₂ ⟨h1, -, -⟩ ⟨h2, -, -⟩ ⟨h3, -, -⟩
    exact ⟨can _ _, can _ _, by omega, rfl, rfl⟩

def PC (E F : ExactCat) : ExactCat where
  Obj := E.Obj × F.Obj
  Hom := fun X Y => E.Hom X.1 Y.1 × F.Hom X.2 Y.2
  id := fun X => (E.id X.1, F.id X.2)
  comp := fun f g => (E.comp f.1 g.1, F.comp f.2 g.2)
  id_comp := fun f => Prod.ext (E.id_comp _) (F.id_comp _)
  comp_id := fun f => Prod.ext (E.comp_id _) (F.comp_id _)
  comp_assoc := fun f g h => Prod.ext (E.comp_assoc _ _ _) (F.comp_assoc _ _ _)
  zero := (E.zero, F.zero)
  toZero := fun X => (E.toZero X.1, F.toZero X.2)
  fromZero := fun X => (E.fromZero X.1, F.fromZero X.2)
  toZero_unique := fun f => Prod.ext (E.toZero_unique _) (F.toZero_unique _)
  fromZero_unique := fun f => Prod.ext (E.fromZero_unique _) (F.fromZero_unique _)
  IsMono := fun f => E.IsMono f.1 ∧ F.IsMono f.2
  IsEpi := fun f => E.IsEpi f.1 ∧ F.IsEpi f.2
  mono_id := fun _ => ⟨E.mono_id _, F.mono_id _⟩
  epi_id := fun _ => ⟨E.epi_id _, F.epi_id _⟩
  mono_fromZero := fun _ => ⟨E.mono_fromZero _, F.mono_fromZero _⟩
  epi_toZero := fun _ => ⟨E.epi_toZero _, F.epi_toZero _⟩
  mono_comp := fun h h' => ⟨E.mono_comp h.1 h'.1, F.mono_comp h.2 h'.2⟩
  epi_comp := fun h h' => ⟨E.epi_comp h.1 h'.1, F.epi_comp h.2 h'.2⟩
  SES := fun i p => E.SES i.1 p.1 ∧ F.SES i.2 p.2
  ses_mono := fun h => ⟨E.ses_mono h.1, F.ses_mono h.2⟩
  ses_epi := fun h => ⟨E.ses_epi h.1, F.ses_epi h.2⟩
  ses_comp_zero := fun h => Prod.ext (E.ses_comp_zero h.1) (F.ses_comp_zero h.2)
  ses_zero_left := fun _ => ⟨E.ses_zero_left _, F.ses_zero_left _⟩
  ses_zero_right := fun _ => ⟨E.ses_zero_right _, F.ses_zero_right _⟩
  iso_ses := fun f g h1 h2 =>
    ⟨E.iso_ses f.1 g.1 (congrArg Prod.fst h1) (congrArg Prod.fst h2),
     F.iso_ses f.2 g.2 (congrArg Prod.snd h1) (congrArg Prod.snd h2)⟩
  biproduct := fun X Y => (E.biproduct X.1 Y.1, F.biproduct X.2 Y.2)
  biprod_ses_left := fun X Y => by
    obtain ⟨i, p, h⟩ := E.biprod_ses_left X.1 Y.1
    obtain ⟨i', p', h'⟩ := F.biprod_ses_left X.2 Y.2
    exact ⟨(i, i'), (p, p'), h, h'⟩
  biprod_ses_right := fun X Y => by
    obtain ⟨i, p, h⟩ := E.biprod_ses_right X.1 Y.1
    obtain ⟨i', p', h'⟩ := F.biprod_ses_right X.2 Y.2
    exact ⟨(i, i'), (p, p'), h, h'⟩
  kerObj := fun p hp => (E.kerObj p.1 hp.1, F.kerObj p.2 hp.2)
  kerHom := fun p hp => (E.kerHom p.1 hp.1, F.kerHom p.2 hp.2)
  ker_ses := fun p hp => ⟨E.ker_ses p.1 hp.1, F.ker_ses p.2 hp.2⟩
  ses_ker_iso := fun h h' => by
    obtain ⟨a, b, h1, h2, h3⟩ := E.ses_ker_iso h.1 h'.1
    obtain ⟨a', b', h1', h2', h3'⟩ := F.ses_ker_iso h.2 h'.2
    exact ⟨(a, a'), (b, b'), Prod.ext h1 h1', Prod.ext h2 h2', Prod.ext h3 h3'⟩
  epi_comp_ker_ses := fun h1 h2 h3 => by
    obtain ⟨a, b, h⟩ := E.epi_comp_ker_ses h1.1 h2.1 h3.1
    obtain ⟨a', b', h'⟩ := F.epi_comp_ker_ses h1.2 h2.2 h3.2
    exact ⟨(a, a'), (b, b'), h, h'⟩

def AA : ExactCat := PC NC NC

theorem memaux (x y z : ℕ) (h : x + z = y) : y = 0 ↔ x = 0 ∧ z = 0 := by omega

def BB : SerreSubcat AA where
  mem := fun X => X.1 = (0 : ℕ)
  mem_zero := rfl
  mem_iso := fun {X Y} h hX =>
    ((Niso (congrArg Prod.fst h.fwd_bwd) (congrArg Prod.fst h.bwd_fwd)).1.symm.trans hX)
  mem_ses := fun h => memaux _ _ _ h.1.1

def idIso (E : ExactCat) (X : E.Obj) : ExactIso E X X := ⟨E.id X, E.id X, E.id_comp _, E.id_comp _⟩

def LL : SerreLocalization AA BB where
  quotCat := NC
  s :=
    { obj := fun X => X.1
      map := fun f => f.1
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map_zero_iso := idIso NC NC.zero
      map_mono := fun h => h.1
      map_epi := fun h => h.1
      map_ses := fun h => h.1 }
  s_zero := rfl
  s_zero_iff := by
    intro X
    constructor
    · rintro ⟨h⟩
      exact (Niso h.fwd_bwd h.bwd_fwd).1
    · intro h
      have h' : X.1 = NC.zero := h
      change Nonempty (ExactIso NC X.1 NC.zero)
      rw [h']
      exact ⟨idIso NC _⟩
  liftObj := fun n => (n, NC.zero)
  liftObj_iso := fun n => ⟨idIso NC n⟩
  lift_ses := by
    intro Y₁ Y₂ Y₃ i p h
    exact ⟨(Y₁, NC.zero), (Y₂, NC.zero), (Y₃, NC.zero), (i, NC.fromZero _), (p, NC.id _),
      ⟨h, NC.ses_zero_left _⟩, ⟨idIso NC _⟩, ⟨idIso NC _⟩, ⟨idIso NC _⟩⟩
  iso_roof := by
    rintro ⟨n, a⟩ ⟨m, b⟩ ⟨h⟩
    obtain rfl : n = m := (Niso h.fwd_bwd h.bwd_fwd).1
    exact ⟨(n, NC.zero), (n, NC.zero), (n, NC.zero), AA.zero, (NC.zero, a), AA.zero, (NC.zero, b),
      AA.fromZero _, AA.id _, (NC.id n, NC.fromZero a), (NC.toZero n, NC.id a),
      AA.fromZero _, AA.id _, (NC.id n, NC.fromZero b), (NC.toZero n, NC.id b),
      rfl, rfl, rfl, rfl, AA.ses_zero_left _, ⟨NC.ses_zero_right n, NC.ses_zero_left a⟩,
      AA.ses_zero_left _, ⟨NC.ses_zero_right n, NC.ses_zero_left b⟩⟩

theorem powl {E : ExactCat} (o : ℕ → E.Obj) (h0 : o 0 = E.zero)
    (h : ∀ m, ∃ (i : E.Hom (o m) (o (m+1))) (p : E.Hom (o (m+1)) (o 1)), E.SES i p) (m : ℕ) :
    (K0.ofObj (o m) : (K0 E).Carrier) = K0.ofObj (o 1) ^ (m : ℤ) := by
  induction m with
  | zero => rw [h0, K0zero]; simp
  | succ m ih =>
    obtain ⟨i, p, hs⟩ := h m
    rw [← K0ses hs, ih]
    push_cast
    rw [zpow_add_one]

def I1 : intGroup.Carrier := (1 : ℤ)

theorem I1pow (k : ℤ) : I1 ^ k = (show intGroup.Carrier from k) := by
  induction k using Int.induction_on with
  | zero => exact zpow_zero I1
  | succ n ih => rw [zpow_add_one, ih]; rfl
  | pred n ih => rw [zpow_sub_one, ih]; rfl

def degM {E : ExactCat} (f : E.Obj → ℕ) (hz : f E.zero = 0)
    (hs : ∀ {X Y Z : E.Obj} {i : E.Hom X Y} {p : E.Hom Y Z}, E.SES i p → f X + f Z = f Y) :
    (K0 E).Carrier →* intGroup.Carrier :=
  K0lift (fun X => (show intGroup.Carrier from ((f X : ℕ) : ℤ))) (by
      change ((f E.zero : ℕ) : ℤ) = 0
      rw [hz]; rfl) (by
    intro X Y Z i p h
    change ((f X : ℕ) : ℤ) + (f Z : ℕ) = (f Y : ℕ)
    have := hs h
    omega)

def zM {E : ExactCat} (g : (K0 E).Carrier) : intGroup.Carrier →* (K0 E).Carrier where
  toFun := fun k => g ^ (show ℤ from k)
  map_one' := zpow_zero g
  map_mul' := fun a b => zpow_add g a b

theorem isoZ {E : ExactCat} (f : E.Obj → ℕ) (hz : f E.zero = 0)
    (hs : ∀ {X Y Z : E.Obj} {i : E.Hom X Y} {p : E.Hom Y Z}, E.SES i p → f X + f Z = f Y)
    (o : ℕ → E.Obj) (h0 : o 0 = E.zero)
    (h : ∀ m, ∃ (i : E.Hom (o m) (o (m+1))) (p : E.Hom (o (m+1)) (o 1)), E.SES i p)
    (hfo : ∀ X, o (f X) = X) (h1 : f (o 1) = 1) :
    Nonempty (GroupIso (K0 E) intGroup) := by
  refine ⟨⟨ofM (degM f hz hs), ofM (zM (K0.ofObj (o 1))), ?_, ?_⟩⟩
  · refine K0ext ((zM (K0.ofObj (o 1))).comp (degM f hz hs)) (MonoidHom.id _) (fun X => ?_)
    have := powl o h0 h (f X)
    rw [hfo] at this
    exact this.symm
  · intro k
    have e : degM f hz hs (K0.ofObj (o 1)) = I1 := by
      change ((f (o 1) : ℕ) : ℤ) = 1
      rw [h1]; rfl
    change degM f hz hs (K0.ofObj (o 1) ^ (show ℤ from k)) = k
    rw [map_zpow, e]
    exact I1pow k

theorem part4 : ∃ (A : ExactCat) (B : SerreSubcat A) (L : SerreLocalization A B),
      Nonempty (GroupIso (K0 (serreExactCat A B)) intGroup) ∧
      Nonempty (GroupIso (K0 A) (prodGroup intGroup intGroup)) ∧
      Nonempty (GroupIso (K0 L.quotCat) intGroup) := by
  refine ⟨AA, BB, LL, ?_, ?_, ?_⟩
  · refine isoZ (E := serreExactCat AA BB) (fun X => X.1.2) rfl (fun h => h.2.1)
      (fun n => ⟨((0 : ℕ), n), rfl⟩) rfl ?_ ?_ rfl
    · intro m
      exact ⟨(can 0 0, can m (m+1)), (can 0 0, can (m+1) 1), ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
    · rintro ⟨⟨a, b⟩, h⟩
      have h' : a = (0 : ℕ) := h
      subst h'
      rfl
  · let d1 : (K0 AA).Carrier →* intGroup.Carrier := degM (E := AA) (fun X => X.1) rfl (fun h => h.1.1)
    let d2 : (K0 AA).Carrier →* intGroup.Carrier := degM (E := AA) (fun X => X.2) rfl (fun h => h.2.1)
    let o1 : ℕ → AA.Obj := fun n => (n, (0 : ℕ))
    let o2 : ℕ → AA.Obj := fun n => ((0 : ℕ), n)
    have p1 := powl (E := AA) o1 rfl (fun m =>
      ⟨(can m (m+1), can 0 0), (can (m+1) 1, can 0 0), ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩)
    have p2 := powl (E := AA) o2 rfl (fun m =>
      ⟨(can 0 0, can m (m+1)), (can 0 0, can (m+1) 1), ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩)
    let g1 : (K0 AA).Carrier := K0.ofObj (o1 1)
    let g2 : (K0 AA).Carrier := K0.ofObj (o2 1)
    let φ : (K0 AA).Carrier →* (prodGroup intGroup intGroup).Carrier :=
      { toFun := fun x => (d1 x, d2 x)
        map_one' := Prod.ext d1.map_one d2.map_one
        map_mul' := fun a b => Prod.ext (d1.map_mul a b) (d2.map_mul a b) }
    let ψ : (prodGroup intGroup intGroup).Carrier →* (K0 AA).Carrier :=
      { toFun := fun x => zM g1 x.1 * zM g2 x.2
        map_one' := by
          change zM g1 1 * zM g2 1 = 1
          rw [map_one, map_one, mul_one]
        map_mul' := fun a b => by
          change zM g1 (a.1 * b.1) * zM g2 (a.2 * b.2) = (zM g1 a.1 * zM g2 a.2) * (zM g1 b.1 * zM g2 b.2)
          rw [map_mul, map_mul]
          exact Commute.mul_mul_mul_comm (K0comm _ _) _ _ }
    refine ⟨⟨ofM φ, ofM ψ, ?_, ?_⟩⟩
    · refine K0ext (ψ.comp φ) (MonoidHom.id _) ?_
      rintro ⟨a, b⟩
      have hs : AA.SES (X := o1 a) (Y := (a, b)) (Z := o2 b) (can a a, can 0 b) (can a 0, can b b) :=
        ⟨NC.ses_zero_right a, NC.ses_zero_left b⟩
      exact (congrArg₂ (fun s t : (K0 AA).Carrier => s * t) (p1 a) (p2 b)).symm.trans (K0ses hs)
    · rintro ⟨a, b⟩
      have e11 : d1 g1 = I1 := rfl
      have e12 : d1 g2 = 1 := rfl
      have e21 : d2 g1 = 1 := rfl
      have e22 : d2 g2 = I1 := rfl
      refine Prod.ext ?_ ?_
      · change d1 (g1 ^ (show ℤ from a) * g2 ^ (show ℤ from b)) = a
        rw [map_mul, map_zpow, map_zpow, e11, e12, one_zpow, mul_one]
        exact I1pow a
      · change d2 (g1 ^ (show ℤ from a) * g2 ^ (show ℤ from b)) = b
        rw [map_mul, map_zpow, map_zpow, e21, e22, one_zpow, one_mul]
        exact I1pow b
  · exact isoZ (E := NC) (fun X => X) rfl (fun h => h.1) (fun n => n) rfl
      (fun m => ⟨can m (m+1), can (m+1) 1, rfl, rfl, rfl⟩) (fun _ => rfl) rfl

theorem conn (E : ExactCat) (x y : pi0Q E) : x = y := by
  have h : ∀ z : pi0Q E, Quot.mk (Pi0QRel E) E.zero = z := by
    rintro ⟨X⟩
    exact Quot.sound (Pi0QRel.edge (QSpan.treeMono E X))
  exact (h x).symm.trans (h y)

end OMA.P268684

open OMA.P268684

theorem OMA.solution : type_of% @OMA.S_mo_268684.main := by
  refine ⟨fun E => ⟨conn E, K0comm, Phi E, Phi_gen E⟩, ?_, ?_, part3, part4⟩
  · intro E₁ E₂ F hz Φ₁ Φ₂ h1 h2 x
    exact nat F hz Φ₁ Φ₂ h1 h2 x
  · intro A B L
    refine ⟨pi_one L, exactA L, surj L, ?_⟩
    intro F E Q i p eF eE eQ _ hi _ h
    obtain ⟨d, hd⟩ := fib F E Q i p eF eE hi h
    exact ⟨d, hd, exactA L, surj L⟩
