import OMAStatements.S_mo_106299
import Mathlib

-- Problem: mo-106299
-- Upstream: https://mathoverflow.net/questions/106299
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux
open OMA.S_mo_106299

theorem cancel (A : AbGroup) (x : A.carrier) (h : x = A.add x x) : x = A.zero := by
  have h1 := congrArg (A.add (A.neg x)) h
  rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h1
  exact h1.symm

theorem map_zero {A B : AbGroup} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  apply cancel
  rw [← f.map_add, A.zero_add]

theorem isZero_of_iso {A B : AbGroup} (e : AbIso A B) (h : IsZeroAb B) : IsZeroAb A := by
  intro x
  rw [← e.left_inv x, h (e.toHom.toFun x), map_zero]

def isoTrans {A B C : AbGroup} (e : AbIso A B) (f : AbIso B C) : AbIso A C where
  toHom := ⟨fun x => f.toHom.toFun (e.toHom.toFun x), fun x y => by
    rw [e.toHom.map_add, f.toHom.map_add]⟩
  invHom := ⟨fun x => e.invHom.toFun (f.invHom.toFun x), fun x y => by
    rw [f.invHom.map_add, e.invHom.map_add]⟩
  left_inv x := by
    show e.invHom.toFun (f.invHom.toFun (f.toHom.toFun (e.toHom.toFun x))) = x
    rw [f.left_inv, e.left_inv]
  right_inv x := by
    show f.toHom.toFun (e.toHom.toFun (e.invHom.toFun (f.invHom.toFun x))) = x
    rw [e.right_inv, f.right_inv]

def isoSymm {A B : AbGroup} (e : AbIso A B) : AbIso B A := ⟨e.invHom, e.toHom, e.right_inv, e.left_inv⟩

def reduction {S : ClosedSpace} (P : PerverseSupportSystem S) (Y₁ Y₂ : S.Closed)
    (h₁ : SubClosed S Y₁ S.top) (h₂ : SubClosed S Y₂ S.top)
    (k₁ : SubClosed S (S.inter Y₁ Y₂) Y₁) (k₂ : SubClosed S (S.inter Y₁ Y₂) Y₂)
    (F₁ : (P.cat Y₁).Obj) (F₂ : (P.cat Y₂).Obj) (k : Int) :
    AbIso (Ext (P.cat S.top) k (P.push h₁ F₁) (P.push h₂ F₂))
      (Ext (P.cat (S.inter Y₁ Y₂)) k (P.pullStar k₁ F₁) (P.pullShriek k₂ F₂)) :=
  isoTrans (P.pushShiftIso h₂ k (P.push h₁ F₁) F₂) <|
  isoTrans (P.adjPushShriek h₁ F₁ _) <|
  isoTrans (P.baseChangeIso Y₁ Y₂ h₁ h₂ k₁ k₂ F₁ _) <|
  isoTrans (P.adjStarPush k₁ F₁ _) <|
  isoSymm (P.pullShriekShiftIso k₂ k _ F₂)

theorem ge_down (C : TStructureCat) (B : C.Obj) (h : C.ge0 (C.shift 1 B)) (n : Nat) :
    C.ge0 (C.shift (1 - (n : Int)) B) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    apply C.ge0_mono
    rw [C.ge0_shift_add]
    have e : (1 - ((n + 1 : Nat) : Int)) + 1 = 1 - (n : Int) := by omega
    rw [e]
    exact ih

theorem ext_zero (C : TStructureCat) (A B : C.Obj) (hA : InLe C (-1) A) (hB : InGe C 1 B)
    (k : Int) (hk : k ≤ 1) : IsZeroAb (Ext C k A B) := by
  apply isZero_of_iso (C.shiftHomIso (-1) A (C.shift k B))
  apply C.ortho _ _ hA
  rw [C.ge0_shift_add, C.ge0_shift_add]
  have h := ge_down C B hB (1 - k).toNat
  have e : 1 - (((1 - k).toNat : Nat) : Int) = k + (-1 + 1) := by omega
  rw [e] at h
  exact h

theorem vanish {S : ClosedSpace} (P : PerverseSupportSystem S) (Y₁ Y₂ : S.Closed)
    (h₁ : SubClosed S Y₁ S.top) (h₂ : SubClosed S Y₂ S.top)
    (k₁ : SubClosed S (S.inter Y₁ Y₂) Y₁) (k₂ : SubClosed S (S.inter Y₁ Y₂) Y₂)
    (F₁ : (P.cat Y₁).Obj) (F₂ : (P.cat Y₂).Obj)
    (i₁ : IsIntermediateExtension P Y₁ F₁) (i₂ : IsIntermediateExtension P Y₂ F₂)
    (n₁ : ¬ SubClosed S Y₁ Y₂) (n₂ : ¬ SubClosed S Y₂ Y₁) (k : Int) (hk : k ≤ 1) :
    IsZeroAb (Ext (P.cat S.top) k (P.push h₁ F₁) (P.push h₂ F₂)) := by
  apply isZero_of_iso (reduction P Y₁ Y₂ h₁ h₂ k₁ k₂ F₁ F₂ k)
  apply ext_zero _ _ _ _ _ k hk
  · exact (i₁.2.2 _ k₁ ⟨k₁, fun h => n₁ fun x hx => ((S.mem_inter _ _ _).1 (h x hx)).2⟩).1
  · exact (i₂.2.2 _ k₂ ⟨k₂, fun h => n₂ fun x hx => ((S.mem_inter _ _ _).1 (h x hx)).1⟩).2

theorem coinv_zero (H : FrobModule) (h : IsZeroAb H.base) : IsZeroAb (FrobCoinvariants H) := by
  intro x
  refine Quotient.inductionOn x (fun a => ?_)
  rw [h a]
  rfl

theorem mixed_zero (H E1 : FrobModule) (M : AbGroup) (hH : IsZeroAb H.base)
    (hE : IsZeroAb E1.base) (s : MixedExtSequence H E1 M) : IsZeroAb M := by
  intro y
  obtain ⟨x, hx⟩ := (s.exact_mid y).1 (Subtype.ext (hE _))
  rw [← hx, coinv_zero H hH x, map_zero]

def idHom (A : AbGroup) : AbHom A A := ⟨fun x => x, fun _ _ => rfl⟩
def zeroHom (A B : AbGroup) : AbHom A B := ⟨fun _ => B.zero, fun _ _ => (B.zero_add _).symm⟩

def seqInv (H E1 : FrobModule) (h : IsZeroAb H.base) : MixedExtSequence H E1 (FrobInvariants E1) where
  iota := zeroHom _ _
  pi := idHom _
  exact_mid y := ⟨fun hy => ⟨(FrobCoinvariants H).zero, Eq.symm hy⟩, fun ⟨_, hx⟩ => Eq.symm hx⟩
  iota_inj x _ := coinv_zero H h x
  pi_surj z := ⟨z, rfl⟩

def seqCoinv (H E1 : FrobModule) (h : IsZeroAb E1.base) :
    MixedExtSequence H E1 (FrobCoinvariants H) where
  iota := idHom _
  pi := zeroHom _ _
  exact_mid y := ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩
  iota_inj _ hx := hx
  pi_surj z := ⟨(FrobCoinvariants H).zero, Subtype.ext (h z.1).symm⟩

theorem inv_ne (A : AbGroup) (h : ¬ IsZeroAb A) : ¬ IsZeroAb (FrobInvariants ⟨A, idHom A⟩) :=
  fun hz => h fun x => congrArg Subtype.val (hz ⟨x, rfl⟩)

theorem coinv_ne (A : AbGroup) (h : ¬ IsZeroAb A) : ¬ IsZeroAb (FrobCoinvariants ⟨A, idHom A⟩) := by
  intro hz
  apply h
  intro x
  obtain ⟨w, hw⟩ : FrobCoinvRel ⟨A, idHom A⟩ x A.zero :=
    Quotient.exact (hz (Quotient.mk (FrobCoinvSetoid ⟨A, idHom A⟩) x))
  change A.add x (A.neg A.zero) = A.add w (A.neg w) at hw
  rw [A.add_comm w, A.add_left_neg] at hw
  have h2 := congrArg (fun t => A.add t A.zero) hw
  simp only [A.add_assoc, A.add_left_neg] at h2
  rw [A.add_comm, A.zero_add, A.zero_add] at h2
  exact h2

/-- Boolean functions supported on `Q`. -/
def Grp {T : Type} (Q : T → Int → Prop) : AbGroup where
  carrier := {f : T → Int → Bool // ∀ s n, f s n = true → Q s n}
  zero := ⟨fun _ _ => false, fun _ _ h => by cases h⟩
  add f g := ⟨fun s n => Bool.xor (f.1 s n) (g.1 s n), fun s n h => by
    cases hf : f.1 s n with
    | true => exact f.2 s n hf
    | false =>
      cases hg : g.1 s n with
      | true => exact g.2 s n hg
      | false => simp [hf, hg] at h⟩
  neg f := f
  add_assoc a b c := Subtype.ext (by funext s n; simp)
  add_comm a b := Subtype.ext (by funext s n; exact Bool.xor_comm _ _)
  zero_add a := Subtype.ext (by funext s n; simp)
  add_left_neg a := Subtype.ext (by funext s n; simp)

def grpIso {T : Type} {Q R : T → Int → Prop} (h : ∀ s n, Q s n ↔ R s n) : AbIso (Grp Q) (Grp R) where
  toHom := ⟨fun f => ⟨f.1, fun s n hs => (h s n).1 (f.2 s n hs)⟩, fun _ _ => rfl⟩
  invHom := ⟨fun f => ⟨f.1, fun s n hs => (h s n).2 (f.2 s n hs)⟩, fun _ _ => rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

def grpShift {T : Type} {Q R : T → Int → Prop} (k : Int) (h : ∀ s n, Q s (n + k) ↔ R s n) :
    AbIso (Grp Q) (Grp R) where
  toHom := ⟨fun f => ⟨fun s n => f.1 s (n + k), fun s n hs => (h s n).1 (f.2 s _ hs)⟩,
    fun _ _ => rfl⟩
  invHom := ⟨fun f => ⟨fun s n => f.1 s (n - k), fun s n hs => by
    have := (h s (n - k)).2 (f.2 s _ hs)
    rwa [Int.sub_add_cancel] at this⟩, fun _ _ => rfl⟩
  left_inv f := Subtype.ext (by
    funext s n
    show f.1 s (n - k + k) = f.1 s n
    rw [Int.sub_add_cancel])
  right_inv f := Subtype.ext (by
    funext s n
    show f.1 s (n + k - k) = f.1 s n
    rw [Int.add_sub_cancel])

theorem grp_zero {T : Type} {Q : T → Int → Prop} (h : ∀ s n, ¬ Q s n) : IsZeroAb (Grp Q) := by
  intro f
  apply Subtype.ext
  funext s n
  cases hf : f.1 s n with
  | true => exact absurd (f.2 s n hf) (h s n)
  | false => rfl

theorem grp_ne {T : Type} [DecidableEq T] {Q : T → Int → Prop} (s : T) (n : Int) (h : Q s n) :
    ¬ IsZeroAb (Grp Q) := by
  intro hz
  have h1 := hz ⟨fun t m => decide (t = s ∧ m = n), fun t m hh => by
    obtain ⟨rfl, rfl⟩ := of_decide_eq_true hh
    exact h⟩
  have h2 := congrFun (congrFun (congrArg Subtype.val h1) s) n
  change decide (s = s ∧ n = n) = false at h2
  simp at h2

/-- Star-stalk and shriek-stalk degrees. -/
structure Ob (T : Type) where
  st : T → Int → Prop
  sh : T → Int → Prop

def sft {T : Type} (k : Int) (A : Ob T) : Ob T := ⟨fun s n => A.st s (n + k), fun s n => A.sh s (n + k)⟩

theorem sft_add {T : Type} (a b : Int) (A : Ob T) : sft b (sft a A) = sft (a + b) A := by
  have e : ∀ n : Int, n + b + a = n + (a + b) := fun n => by omega
  simp only [sft, e]

theorem sft_zero {T : Type} (A : Ob T) : sft 0 A = A := by
  simp only [sft, Int.add_zero]

def mcat {T : Type} (M : T → Prop) : TStructureCat where
  Obj := Ob T
  Hom A B := Grp fun s n => M s ∧ A.st s n ∧ B.sh s n
  shift := sft
  shiftHomIso k A B := grpShift k fun _ _ => Iff.rfl
  shiftAddIso a b A B := grpIso fun s n => by rw [sft_add]
  shiftZeroRight A B := grpIso fun s n => by rw [sft_zero]
  le0 A := ∀ s n, M s → A.st s n → n ≤ 0
  ge0 A := ∀ s n, M s → A.sh s n → 0 ≤ n
  le0_shift_add a b A := by rw [sft_add]
  ge0_shift_add a b A := by rw [sft_add]
  ortho A B hA hB := grp_zero fun s n ⟨hm, ha, hb⟩ => by
    have h1 := hA s n hm ha
    have h2 := hB s (n - 1) hm (by
      show B.sh s (n - 1 + 1)
      rwa [Int.sub_add_cancel])
    omega
  le0_mono A hA s n hm ha := by
    have := hA s (n + 1) hm ha
    omega
  ge0_mono A hA s n hm ha := by
    have := hA s (n - 1) hm (by
      show A.sh s (n - 1 + 1)
      rwa [Int.sub_add_cancel])
    omega

def ext0 {T : Type} (M : T → Prop) (A : Ob T) : Ob T :=
  ⟨fun s n => M s ∧ A.st s n, fun s n => M s ∧ A.sh s n⟩

def sys (S : ClosedSpace) : PerverseSupportSystem S where
  cat Y := mcat (S.mem Y)
  push {Z _} _ A := ext0 (S.mem Z) A
  pullStar _ A := A
  pullShriek _ A := A
  adjStarPush h A B := grpIso fun s n =>
    ⟨fun ⟨_, a, z, b⟩ => ⟨z, a, b⟩, fun ⟨z, a, b⟩ => ⟨h s z, a, z, b⟩⟩
  adjPushShriek h A B := grpIso fun s n =>
    ⟨fun ⟨_, ⟨z, a⟩, b⟩ => ⟨z, a, b⟩, fun ⟨z, a, b⟩ => ⟨h s z, ⟨z, a⟩, b⟩⟩
  pushShiftIso h k A B := grpIso fun _ _ => Iff.rfl
  pullShriekShiftIso h k A B := grpIso fun _ _ => Iff.rfl
  baseChangeIso Y₁ Y₂ h₁ h₂ k₁ k₂ A F := grpIso fun s n =>
    ⟨fun ⟨y, a, z, b⟩ => ⟨y, a, (S.mem_inter _ _ _).2 ⟨y, z⟩, b⟩,
     fun ⟨y, a, z, b⟩ => ⟨y, a, ((S.mem_inter _ _ _).1 z).2, b⟩⟩

def IC (u : CrossPt) : Ob CrossPt :=
  ⟨fun s n => (s = .p ∧ n = -1) ∨ (s = u ∧ n = 0), fun s n => (s = .p ∧ n = 1) ∨ (s = u ∧ n = 0)⟩

def sky : Ob CrossPt := ⟨fun _ n => n = 0, fun _ n => n = 0⟩

theorem ic_ie (Y : CrossClosed) (u : CrossPt)
    (hu : ∀ Z, ProperSubClosed CrossSpace Z Y → ¬ crossMem Z u) :
    IsIntermediateExtension (sys CrossSpace) Y (IC u) := by
  refine ⟨?_, ?_, fun Z _ hZ => ⟨?_, ?_⟩⟩
  · intro s n hm h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  · intro s n hm h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  · intro s n hm h
    rcases h with ⟨_, h⟩ | ⟨rfl, h⟩
    · omega
    · exact absurd hm (hu Z hZ)
  · intro s n hm h
    rcases h with ⟨_, h⟩ | ⟨rfl, h⟩
    · omega
    · exact absurd hm (hu Z hZ)

theorem ic1 : IsIntermediateExtension (sys CrossSpace) .curve1 (IC .u1) := by
  apply ic_ie
  intro Z hZ hm
  cases Z with
  | empty => exact hm
  | pt => exact hm
  | curve1 => exact hZ.2 hZ.1
  | curve2 => exact hm
  | all => exact hZ.1 .u2 trivial

theorem ic2 : IsIntermediateExtension (sys CrossSpace) .curve2 (IC .u2) := by
  apply ic_ie
  intro Z hZ hm
  cases Z with
  | empty => exact hm
  | pt => exact hm
  | curve1 => exact hm
  | curve2 => exact hZ.2 hZ.1
  | all => exact hZ.1 .u1 trivial

theorem ic0 : IsIntermediateExtension (sys CrossSpace) .pt sky := by
  refine ⟨?_, ?_, fun Z _ hZ => ?_⟩
  · intro s n _ h
    change n + 0 = 0 at h
    omega
  · intro s n _ h
    change n + 0 = 0 at h
    omega
  · have hno : ∀ s, ¬ crossMem Z s := by
      intro s hs
      have hp := hZ.1 s hs
      cases s with
      | p => exact hZ.2 fun t ht => by
              cases t with
              | p => exact hs
              | u1 => exact ht.elim
              | u2 => exact ht.elim
      | u1 => exact hp
      | u2 => exact hp
    exact ⟨fun s n hm _ => absurd hm (hno s), fun s n hm _ => absurd hm (hno s)⟩

end OMA.Aux

open OMA.S_mo_106299 OMA.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_106299.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro S P Y₁ Y₂ h₁ h₂ k₁ k₂ F₁ F₂
    have V := vanish P Y₁ Y₂ h₁ h₂ k₁ k₂ F₁ F₂
    have H0 : IsIntermediateExtension P Y₁ F₁ → IsIntermediateExtension P Y₂ F₂ →
        ¬ SubClosed S Y₁ Y₂ → ¬ SubClosed S Y₂ Y₁ →
        IsZeroAb ((P.cat S.top).Hom (P.push h₁ F₁) (P.push h₂ F₂)) := fun a b c d =>
      isZero_of_iso (isoSymm ((P.cat S.top).shiftZeroRight _ _)) (V a b c d 0 (by omega))
    have M : IsIntermediateExtension P Y₁ F₁ → IsIntermediateExtension P Y₂ F₂ →
        ¬ SubClosed S Y₁ Y₂ → ¬ SubClosed S Y₂ Y₁ →
        ∀ (H E1 : FrobModule) (E1_mixed : AbGroup),
          H.base = (P.cat S.top).Hom (P.push h₁ F₁) (P.push h₂ F₂) →
          E1.base = Ext (P.cat S.top) 1 (P.push h₁ F₁) (P.push h₂ F₂) →
          MixedExtSequence H E1 E1_mixed → IsZeroAb E1_mixed := fun a b c d H E1 E hH hE s =>
      mixed_zero H E1 E (by rw [hH]; exact H0 a b c d)
        (by rw [hE]; exact V a b c d 1 (by omega)) s
    refine ⟨fun k => ⟨reduction P Y₁ Y₂ h₁ h₂ k₁ k₂ F₁ F₂ k⟩, fun a b c d =>
      ⟨V a b c d, H0 a b c d, V a b c d 1 (by omega), M a b c d⟩, ?_⟩
    intro a b c d H E1 E hH hE s hne
    rcases c with c | c
    · exact Or.inl c
    · rcases d with d | d
      · exact Or.inr d
      · exact absurd (M a b c d H E1 E hH hE s) hne
  · have h1 : SubClosed CrossSpace .curve1 .all := fun _ _ => trivial
    have h2 : SubClosed CrossSpace .curve2 .all := fun _ _ => trivial
    have h0 : SubClosed CrossSpace .pt .all := fun _ _ => trivial
    have n1 : ¬ SubClosed CrossSpace .curve1 .curve2 := fun h => h .u1 trivial
    have n2 : ¬ SubClosed CrossSpace .curve2 .curve1 := fun h => h .u2 trivial
    let P := sys CrossSpace
    have V := vanish P .curve1 .curve2 h1 h2
      (fun x hx => ((CrossSpace.mem_inter _ _ _).1 hx).1)
      (fun x hx => ((CrossSpace.mem_inter _ _ _).1 hx).2) (IC .u1) (IC .u2) ic1 ic2 n1 n2
    have Z0 : IsZeroAb ((P.cat .all).Hom (P.push h1 (IC .u1)) (P.push h2 (IC .u2))) :=
      isZero_of_iso (isoSymm ((P.cat .all).shiftZeroRight _ _)) (V 0 (by omega))
    have Z1 : IsZeroAb (Ext (P.cat .all) 1 (P.push h1 (IC .u1)) (P.push h2 (IC .u2))) :=
      V 1 (by omega)
    have W0 : IsZeroAb ((P.cat .all).Hom (P.push h0 sky) (P.push h2 (IC .u2))) := by
      apply grp_zero
      rintro s n ⟨_, ⟨hs, hn⟩, _, hb⟩
      change n = 0 at hn
      rcases hb with ⟨_, hb⟩ | ⟨rfl, _⟩
      · omega
      · exact hs
    have W1 : ¬ IsZeroAb (Ext (P.cat .all) 1 (P.push h0 sky) (P.push h2 (IC .u2))) :=
      grp_ne (T := CrossPt) .p 0 ⟨trivial, ⟨trivial, rfl⟩, trivial, Or.inl ⟨rfl, rfl⟩⟩
    have Z2 : ¬ IsZeroAb (Ext (P.cat .all) 2 (P.push h1 (IC .u1)) (P.push h2 (IC .u2))) :=
      grp_ne (T := CrossPt) .p (-1)
        ⟨trivial, ⟨trivial, Or.inl ⟨rfl, rfl⟩⟩, trivial, Or.inl ⟨rfl, rfl⟩⟩
    let H12 : FrobModule := ⟨_, idHom ((P.cat .all).Hom (P.push h1 (IC .u1)) (P.push h2 (IC .u2)))⟩
    let E12 : FrobModule := ⟨_, idHom (Ext (P.cat .all) 1 (P.push h1 (IC .u1)) (P.push h2 (IC .u2)))⟩
    let H02 : FrobModule := ⟨_, idHom ((P.cat .all).Hom (P.push h0 sky) (P.push h2 (IC .u2)))⟩
    let E02 : FrobModule := ⟨_, idHom (Ext (P.cat .all) 1 (P.push h0 sky) (P.push h2 (IC .u2)))⟩
    exact ⟨P, h1, h2, h0, IC .u1, IC .u2, sky, H12, E12, FrobInvariants E12, H02, E02,
      FrobInvariants E02, ic1, ic2, ic0, n1, n2, rfl, rfl, ⟨seqInv H12 E12 Z0⟩, Z0, Z1,
      mixed_zero H12 E12 _ Z0 Z1 (seqInv H12 E12 Z0), Z2, rfl, rfl, ⟨seqInv H02 E02 W0⟩, W1,
      inv_ne _ W1⟩
  · let A : AbGroup := Grp fun (_ : Bool) _ => True
    let B : AbGroup := Grp fun (_ : Bool) _ => False
    have hA : ¬ IsZeroAb A := grp_ne true 0 trivial
    have hB : IsZeroAb B := grp_zero fun _ _ h => h
    exact ⟨⟨A, idHom A⟩, ⟨B, idHom B⟩, _, ⟨seqCoinv _ _ hB⟩, hB, hA, coinv_ne A hA⟩
