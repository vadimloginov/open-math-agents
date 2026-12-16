import OMAStatements.S_mo_395011
import Mathlib

-- Problem: mo-395011
-- Upstream: https://mathoverflow.net/questions/395011
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_395011
open OMA.S_mo_395011
noncomputable section
structure O where
  I : Type
  d : I → ℤ

abbrev sh (n : ℤ) (X : O) : O := ⟨X.I, fun i => X.d i + 3*n⟩
abbrev sum (I : Type) (F : I → O) : O := ⟨Σ i, (F i).I, fun p => (F p.1).d p.2⟩

structure H (X Y : O) where
  a : X.I → Option Y.I
  ok : ∀ i j, a i = some j → X.d i ≤ Y.d j ∧ Y.d j ≤ X.d i + 1

variable {W X Y Z : O}
theorem ext {f g : H X Y} (h : ∀ i, f.a i = g.a i) : f = g := by
  cases f; cases g; congr; exact funext h

def z (X Y : O) : H X Y := ⟨fun _ => none, by simp⟩
def c (g : H Y Z) (f : H X Y) : H X Z where
  a i := (f.a i).bind fun j => (g.a j).filter fun k => decide (Z.d k ≤ X.d i + 1)
  ok := by
    intro i k h
    simp only [Option.bind_eq_some_iff, Option.filter_eq_some_iff, decide_eq_true_eq] at h
    obtain ⟨j,hj,hk,hl⟩ := h
    exact ⟨(f.ok i j hj).1.trans (g.ok j k hk).1, hl⟩

theorem hit (g : H Y Z) (f : H X Y) (i : X.I) (k : Z.I) :
    (c g f).a i = some k ↔ ∃ j, f.a i = some j ∧ g.a j = some k ∧ Z.d k ≤ X.d i + 1 := by
  simp [c, Option.bind_eq_some_iff, Option.filter_eq_some_iff]

theorem hext {f g : H X Y} (h : ∀ i j, f.a i = some j ↔ g.a i = some j) : f = g := by
  apply ext
  intro i
  cases hf : f.a i with
  | some j => exact ((h i j).mp hf).symm
  | none =>
    cases hg : g.a i with
    | none => rfl
    | some j => rw [(h i j).mpr hg] at hf; contradiction

def inc (p : X.I → Y.I) (hp : ∀ i, Y.d (p i) = X.d i) : H X Y :=
  ⟨fun i => some (p i), by intros i j h; cases h; rw [hp]; omega⟩
def one (X : O) : H X X := inc id (fun _ => rfl)
def sm (n : ℤ) (f : H X Y) : H (sh n X) (sh n Y) :=
  ⟨f.a, by intro i j h; have := f.ok i j h; simp only; omega⟩

theorem assoc (h : H Y Z) (g : H X Y) (f : H W X) :
    c (c h g) f = c h (c g f) := by
  apply hext
  intro i l
  simp only [hit]
  constructor
  · rintro ⟨j,a,⟨k,b,d,_⟩,e⟩
    exact ⟨k,⟨j,a,b,(h.ok k l d).1.trans e⟩,d,e⟩
  · rintro ⟨k,⟨j,a,b,_⟩,d,e⟩
    exact ⟨j,a,⟨k,b,d,by have := f.ok i j a; omega⟩,e⟩

theorem left (f : H X Y) : c (one Y) f = f := by
  apply hext
  intro i j
  simp [hit, one, inc]
  exact fun h => (f.ok i j h).2

theorem right (f : H X Y) : c f (one X) = f := by
  apply hext
  intro i j
  simp [hit, one, inc]
  exact fun h => (f.ok i j h).2

theorem smc (n : ℤ) (g : H Y Z) (f : H X Y) :
    sm n (c g f) = c (sm n g) (sm n f) := by
  apply hext
  intro i j
  change (c g f).a i = some j ↔ _
  rw [hit, hit]
  simp only [sm, sh]
  exact exists_congr fun k => and_congr_right fun _ => and_congr_right fun _ => by omega

def E (u : H X Y) (v : H Y Z) : Prop :=
  ∀ (j : Y.I) (n : ℤ), n ≤ Y.d j → Y.d j ≤ n+1 →
    (∃ k, v.a j = some k ∧ Z.d k ≤ n+1) ∨
    (∃ i, u.a i = some j ∧ n ≤ X.d i)

theorem es (u : H X Y) (v : H Y Z) (h : E u v) : E (sm 1 u) (sm 1 v) := by
  intro j n a b
  simp only at a b
  rcases h j (n-3) (by omega) (by omega) with ⟨k,e,d⟩|⟨i,e,d⟩
  · exact Or.inl ⟨k,e,by simp only; omega⟩
  · exact Or.inr ⟨i,e,by simp only; omega⟩

theorem liftE (u : H X Y) (v : H Y Z) (h : E u v) (g : H W Y)
    (hg : c v g = z W Z) : ∃ f, c u f = g := by
  classical
  have aux (i : W.I) : ∃ o : Option X.I,
      (∀ j, o = some j → W.d i ≤ X.d j ∧ X.d j ≤ W.d i+1) ∧
      (o.bind fun j => (u.a j).filter fun k => decide (Y.d k ≤ W.d i+1)) = g.a i := by
    cases e : g.a i with
    | none => exact ⟨none,by simp,rfl⟩
    | some j =>
      obtain ⟨a,b⟩ := g.ok i j e
      rcases h j _ a b with ⟨k,hk,d⟩|⟨k,hk,d⟩
      · have bad := (hit v g i k).mpr ⟨j,e,hk,d⟩
        rw [hg] at bad
        contradiction
      · refine ⟨some k, ?_, ?_⟩
        · intro l hl
          cases hl
          exact ⟨d,(u.ok k j hk).1.trans b⟩
        · simp [hk,b]
  choose p hp hq using aux
  exact ⟨⟨p,hp⟩,ext hq⟩

def T (u : H X Y) (v : H Y Z) (w : H Z (sh 1 X)) : Prop :=
  E u v ∧ E v w ∧ E w (sm 1 u)

theorem cone (u : H X Y) : ∃ (Z : O) (v : H Y Z) (w : H Z (sh 1 X)), T u v w := by
  let Z : O := ⟨Y.I ⊕ X.I, Sum.elim Y.d (sh 1 X).d⟩
  let v : H Y Z := inc Sum.inl (fun _ => rfl)
  let w : H Z (sh 1 X) := ⟨Sum.elim (fun _ => none) some, by
    rintro (j|i) k h
    · contradiction
    · change some i = some k at h
      cases h
      exact ⟨le_rfl, le_add_of_nonneg_right (by decide)⟩⟩
  refine ⟨Z,v,w,?_,?_,?_⟩
  · intro j n _ b; exact Or.inl ⟨Sum.inl j,rfl,b⟩
  · rintro (j|i) n a b
    · exact Or.inr ⟨j,rfl,a⟩
    · exact Or.inl ⟨i,rfl,b⟩
  · intro i n a _; exact Or.inr ⟨Sum.inr i,rfl,a⟩

variable {I : Type} {F : I → O}
def inj (i : I) : H (F i) (sum I F) := inc (fun j => ⟨i,j⟩) (fun _ => rfl)
def desc (f : ∀ i, H (F i) Y) : H (sum I F) Y :=
  ⟨fun p => (f p.1).a p.2, fun p => (f p.1).ok p.2⟩

theorem preinc (p : X.I → Y.I) (hp : ∀ i, Y.d (p i) = X.d i) (g : H Y Z)
    (i : X.I) : (c g (inc p hp)).a i = g.a (p i) := by
  simp only [c, inc, Option.bind_some]
  cases e : g.a (p i) with
  | none => rfl
  | some j =>
    have h := (g.ok _ _ e).2
    rw [hp] at h
    simp [h]

theorem postinc (p : Y.I → Z.I) (hp : ∀ i, Z.d (p i) = Y.d i) (f : H X Y)
    (i : X.I) : (c (inc p hp) f).a i = (f.a i).map p := by
  simp only [c, inc]
  cases e : f.a i with
  | none => rfl
  | some j => simp [hp,(f.ok _ _ e).2]

def proj [DecidableEq I] (F : I → O) (k : I) : H (sum I F) (F k) where
  a p := if h : p.1 = k then some (h ▸ p.2) else none
  ok := by
    rintro ⟨i,j⟩ l h
    by_cases e : i = k
    · subst i; simp at h; subst l; exact ⟨le_rfl,le_add_of_nonneg_right (by decide)⟩
    · simp [e] at h

def D : TriangCat where
  Obj := O
  Hom := H
  id := one
  comp := c
  id_comp := left
  comp_id := right
  comp_assoc := assoc
  zero := z
  comp_zero := fun _ => ext fun _ => rfl
  zero_comp := by
    intro X Y Z f
    apply ext; intro i; simp [c,z]
  shift := sh
  shiftMap := fun n _ _ => sm n
  shiftMap_id := fun _ _ => rfl
  shiftMap_comp := fun n _ _ _ => smc n
  shiftMap_zero := fun _ _ _ => rfl
  shiftZeroFwd := fun X => inc (fun i => i) (by simp)
  shiftZeroInv := fun X => inc (fun i => i) (by simp)
  shiftZero_left := by intro X; apply ext; intro i; rw [preinc]; rfl
  shiftZero_right := by intro X; apply ext; intro i; rw [preinc]; rfl
  shiftZero_nat := by intro X Y f; apply ext; intro i; rw [preinc,postinc]; simp [sm]
  shiftAddFwd := fun m n X => inc (fun i => i) (by intro; simp only; omega)
  shiftAddInv := fun m n X => inc (fun i => i) (by intro; simp only; omega)
  shiftAdd_left := by intro m n X; apply ext; intro i; rw [preinc]; rfl
  shiftAdd_right := by intro m n X; apply ext; intro i; rw [preinc]; rfl
  shiftAdd_nat := by intro m n X Y f; apply ext; intro i; rw [preinc,postinc]; simp [sm]
  coprod := sum
  inl := inj
  desc := desc
  desc_inl := by intro I F Y f i; apply ext; intro j; unfold inj; rw [preinc]; rfl
  desc_unique := by
    intro I F Y f g h
    apply ext; rintro ⟨i,j⟩
    have e := congrArg (fun t : H (F i) Y => t.a j) (h i)
    unfold inj at e
    rw [preinc] at e
    exact e
  finCoprod_ext := by
    intro n F
    refine ⟨proj F,?_⟩
    intro W f h
    apply ext; intro i
    cases e : f.a i with
    | none => rfl
    | some p =>
      obtain ⟨k,j⟩ := p
      have bad := (hit (proj F k) f i j).mpr ⟨⟨k,j⟩,e,by simp [proj],(f.ok _ _ e).2⟩
      rw [h] at bad
      contradiction
  DistTriangle := fun _ _ _ => T
  tr1_cone := cone
  tr2_rot := fun h => ⟨h.2.1,h.2.2,es _ _ h.1⟩
  tr_exact_hom := fun h => liftE _ _ h.1

abbrev S (t : ℤ) : O := ⟨Bool,fun b => if b then t else 0⟩
def U (t n : ℤ) := 0 ≤ n ∧ (t = 1 ∨ 3 ≤ n ∨ n = 0)
def V (t n : ℤ) := n < 0 ∨ (t = 4 ∧ n = 2)
def R (t n : ℤ) := (0 ≤ n ∧ n ≤ 1) ∨ (t ≤ n ∧ n ≤ t+1)

theorem perp (t : ℤ) (P : ℤ → Prop) (X : O) :
    Perp D (S t) P X ↔ ∀ j : X.I, ∀ n, P n → ¬ R t (X.d j + 3*n) := by
  change (∀ n, P n → ∀ f : H (S t) (sh n X), f = z _ _) ↔ _
  constructor
  · intro h j n hn r
    obtain ⟨b,hb⟩ : ∃ b : Bool, (S t).d b ≤ X.d j + 3*n ∧ X.d j + 3*n ≤ (S t).d b + 1 := by
      rcases r with r|r
      · exact ⟨false,r⟩
      · exact ⟨true,r⟩
    let f : H (S t) (sh n X) := ⟨fun i => if i = b then some j else none, by
      intro i k e
      split at e
      · subst i; cases e; exact hb
      · contradiction⟩
    have e : f.a b = some j := by simp [f]
    rw [h n hn f] at e
    contradiction
  · intro h n hn f
    apply ext; intro i
    cases e : f.a i with
    | none => rfl
    | some j =>
      have a := f.ok _ _ e
      apply False.elim
      apply h j n hn
      cases i
      · exact Or.inl a
      · exact Or.inr a

theorem pu (t : ℤ) (ht : t = 1 ∨ t = 4) (X : O) :
    Perp D (S t) (fun i => i > 0) X ↔ ∀ j, U t (X.d j) := by
  rw [perp]
  apply forall_congr'
  intro j
  unfold U R
  constructor
  · intro h
    have a := h (-(X.d j / 3))
    have b := h (1 - X.d j / 3)
    omega
  · intros; omega

theorem pv (t : ℤ) (ht : t = 1 ∨ t = 4) (X : O) :
    Perp D (S t) (fun i => i ≤ 0) X ↔ ∀ j, V t (X.d j) := by
  rw [perp]
  apply forall_congr'
  intro j
  unfold V R
  constructor
  · intro h
    have a := h (-(X.d j / 3))
    have b := h (1 - X.d j / 3)
    omega
  · intros; omega

theorem sil (t : ℤ) (ht : t = 1 ∨ t = 4) : IsSilting D (S t) := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · intro X h
    apply (pu t ht (sh 1 X)).mpr
    intro i
    have := (pu t ht X).mp h i
    unfold U at *
    simp only
    omega
  · intro X h
    apply (pv t ht (sh (-1) X)).mpr
    intro i
    have := (pv t ht X).mp h i
    unfold V at *
    simp only
    omega
  · intro X Y a b f
    change H X Y at f
    change f = z _ _
    apply ext; intro i
    cases e : f.a i with
    | none => rfl
    | some j =>
      have l := (pu t ht X).mp a i
      have r := (pv t ht Y).mp b j
      have := f.ok _ _ e
      unfold U at l
      unfold V at r
      omega
  · intro X
    change O at X
    let G (i : X.I) := t = 4 ∧ X.d i = 1
    let A : O := ⟨{i // U t (X.d i) ∨ G i},fun i => if G i then 0 else X.d i⟩
    let B : O := ⟨{i // V t (X.d i) ∨ G i},fun i => if G i then 2 else X.d i⟩
    refine ⟨A,B,(pu t ht A).mpr ?_,(pv t ht B).mpr ?_,?_⟩
    · rintro ⟨i,h⟩
      simp only [A]
      split
      · exact ⟨le_rfl,Or.inr (Or.inr rfl)⟩
      · exact h.resolve_right (by assumption)
    · rintro ⟨i,h⟩
      simp only [B]
      split
      · rename_i e; exact Or.inr ⟨e.1,rfl⟩
      · exact h.resolve_right (by assumption)
    let u : H A X := ⟨fun i => some i.val,by
      rintro ⟨i,h⟩ j e
      cases e
      simp only [A,G]; split <;> omega⟩
    let v : H X B := ⟨fun i => if h : V t (X.d i) ∨ G i then some ⟨i,h⟩ else none,by
      intro i j e
      split at e
      · cases e; simp only [B,G]; split <;> omega
      · contradiction⟩
    let w : H B (sh 1 A) := ⟨fun j => if h : G j.val then some ⟨j.val,Or.inr h⟩ else none,by
      rintro ⟨j,h⟩ i e
      split at e
      · rename_i g; cases e; simp [A,B,g]
      · contradiction⟩
    refine ⟨u,v,w,?_,?_,?_⟩
    · intro i n a b
      by_cases g : G i
      · have d := g.2
        by_cases hn : n = 1
        · exact Or.inl ⟨⟨i,Or.inr g⟩,by simp [v,g],by simp [B,g,hn]⟩
        · exact Or.inr ⟨⟨i,Or.inr g⟩,rfl,by simp only [A,if_pos g]; omega⟩
      by_cases l : U t (X.d i)
      · exact Or.inr ⟨⟨i,Or.inl l⟩,rfl,by simpa [A,g] using a⟩
      have r : V t (X.d i) := by unfold G at g; unfold U at l; unfold V; omega
      exact Or.inl ⟨⟨i,Or.inl r⟩,by simp [v,r],by simpa [B,g] using b⟩
    · rintro ⟨i,h⟩ n a b
      by_cases g : G i
      · simp [B,g] at a b
        by_cases hn : n = 2
        · exact Or.inl ⟨⟨i,Or.inr g⟩,by simp [w,g],by simp [A,g,hn]⟩
        · exact Or.inr ⟨i,by simp [v,h],by have := g.2; omega⟩
      · exact Or.inr ⟨i,by simp [v,h],by simpa [B,g] using a⟩
    · rintro ⟨i,h⟩ n a b
      by_cases g : G i
      · simp [A,g] at a b
        by_cases hn : n = 3
        · exact Or.inl ⟨i,rfl,by simp [hn,g.2]⟩
        · exact Or.inr ⟨⟨i,Or.inr g⟩,by simp [w,g],by simp only [B,if_pos g]; omega⟩
      · exact Or.inl ⟨i,rfl,by simpa [A,g] using b⟩

theorem compact (t : ℤ) : IsCompactObj D (S t) := by
  classical
  intro I F f
  change I → O at F
  change H (S t) (sum I F) at f
  let L (b : Bool) := ((f.a b).map Sigma.fst).toList
  let l := L false ++ L true
  let Y := sum (Fin l.length) (fun k => F (l.get k))
  let p : Y.I → (sum I F).I := fun q => ⟨l.get q.1,q.2⟩
  have hp (q : Y.I) : (sum I F).d (p q) = Y.d q := rfl
  have aux (b : Bool) : ∃ o : Option Y.I, o.map p = f.a b := by
    cases e : f.a b with
    | none => exact ⟨none,rfl⟩
    | some q =>
      obtain ⟨i,j⟩ := q
      have m : i ∈ L b := by simp [L,e]
      have m' : i ∈ l := by
        apply List.mem_append.mpr
        cases b
        · exact Or.inl m
        · exact Or.inr m
      obtain ⟨k,rfl⟩ := List.mem_iff_get.mp m'
      exact ⟨some ⟨k,j⟩,rfl⟩
  choose a ha using aux
  let g : H (S t) Y := ⟨a,by
    intro b q e
    have h := ha b
    rw [e] at h
    exact f.ok b (p q) h.symm⟩
  refine ⟨l,g,?_⟩
  change c (inc p hp) g = f
  apply ext; intro b
  rw [postinc]
  exact ha b

section
variable (C : TriangCat) (s : C.Obj)

theorem selfAdd : InAdd C s s := by
  exact ⟨Unit,C.inl (F := fun _ : Unit => s) (),C.desc (fun _ => C.id s),C.desc_inl (F := fun _ : Unit => s) (fun _ => C.id s) ()⟩

theorem cancel {x y w : C.Obj} (a : C.Hom x y) (b : C.Hom y x)
    (e : C.comp b a = C.id x) (f : C.Hom w x) (h : C.comp a f = C.zero _ _) :
    f = C.zero _ _ := by
  have r := congrArg (fun g => C.comp b g) h
  simp only [← C.comp_assoc,e,C.id_comp,C.comp_zero] at r
  exact r

theorem retract {x y : C.Obj} (a : C.Hom x y) (b : C.Hom y x)
    (e : C.comp b a = C.id x) (n : ℤ)
    (h : ∀ f : C.Hom s (C.shift n y), f = C.zero _ _) :
    ∀ f : C.Hom s (C.shift n x), f = C.zero _ _ := by
  intro f
  exact cancel C (C.shiftMap n a) (C.shiftMap n b)
    (by rw [← C.shiftMap_comp,e,C.shiftMap_id]) f (h _)

theorem positive (h : IsSilting C s) : Perp C s (fun i => i > 0) s := by
  obtain ⟨x,y,hx,hy,u,v,w,tr⟩ := h.2.2.2 s
  have hv := cancel C (C.shiftZeroInv y) (C.shiftZeroFwd y) (C.shiftZero_right y)
    v (hy 0 le_rfl _)
  obtain ⟨a,ha⟩ := C.tr_exact_hom tr (C.id s) (by rw [C.comp_id,hv])
  intro n hn
  exact retract C s a u ha n (hx n hn)

theorem finiteVan (hc : IsCompactObj C s) (y : C.Obj)
    (h : ∀ f : C.Hom s y, f = C.zero _ _) (I : Type)
    (f : C.Hom s (C.coprod I (fun _ => y))) : f = C.zero _ _ := by
  obtain ⟨l,g,hg⟩ := hc I (fun _ => y) f
  obtain ⟨p,hp⟩ := C.finCoprod_ext l.length (fun _ => y)
  rw [← hg,hp s g (fun _ => h _),C.comp_zero]

theorem iso (m n : ℤ) (e : m+n = 0) :
    ∃ (a : ∀ x, C.Hom (C.shift m (C.shift n x)) x)
      (b : ∀ x, C.Hom x (C.shift m (C.shift n x))),
      (∀ x, C.comp (a x) (b x) = C.id x) ∧
      (∀ x, C.comp (b x) (a x) = C.id _) ∧
      ∀ x y (f : C.Hom x y), C.comp (a y) (C.shiftMap m (C.shiftMap n f)) =
        C.comp f (a x) := by
  have base (k : ℤ) (hk : k = 0) :
      ∃ (u : ∀ x, C.Hom (C.shift k x) x) (v : ∀ x, C.Hom x (C.shift k x)),
        (∀ x, C.comp (u x) (v x) = C.id x) ∧
        (∀ x, C.comp (v x) (u x) = C.id _) ∧
        ∀ x y (f : C.Hom x y), C.comp (u y) (C.shiftMap k f) = C.comp f (u x) := by
    subst k
    exact ⟨C.shiftZeroFwd,C.shiftZeroInv,C.shiftZero_right,C.shiftZero_left,
      fun _ _ f => C.shiftZero_nat f⟩
  obtain ⟨u,v,r,l,h⟩ := base _ e
  refine ⟨fun x => C.comp (u x) (C.shiftAddFwd m n x),
    fun x => C.comp (C.shiftAddInv m n x) (v x),?_,?_,?_⟩
  · intro x
    rw [C.comp_assoc,← C.comp_assoc (C.shiftAddFwd m n x),C.shiftAdd_right,C.id_comp,r]
  · intro x
    rw [C.comp_assoc,← C.comp_assoc (v x),l,C.id_comp,C.shiftAdd_left]
  · intro x y f
    rw [C.comp_assoc,C.shiftAdd_nat,← C.comp_assoc,h,C.comp_assoc]

theorem vanish (hc : IsCompactObj C s) (n : ℤ)
    (h : ∀ f : C.Hom s (C.shift n s), f = C.zero _ _) (I : Type)
    (f : C.Hom s (C.shift n (C.coprod I (fun _ => s)))) : f = C.zero _ _ := by
  let X := C.coprod I (fun _ => s)
  let Y := C.coprod I (fun _ => C.shift n s)
  let j (i : I) := C.inl (F := fun _ : I => s) i
  let k (i : I) := C.inl (F := fun _ : I => C.shift n s) i
  let d : C.Hom Y (C.shift n X) :=
    C.desc (F := fun _ : I => C.shift n s) (fun i => C.shiftMap n (j i))
  have dk (i : I) : C.comp d (k i) = C.shiftMap n (j i) :=
    C.desc_inl (F := fun _ : I => C.shift n s) _ i
  obtain ⟨a,b,r,l,nat⟩ := iso C (-n) n (neg_add_cancel n)
  let p : C.Hom X (C.shift (-n) Y) :=
    C.desc (F := fun _ : I => s) (fun i => C.comp (C.shiftMap (-n) (k i)) (b s))
  have pj (i : I) : C.comp p (j i) = C.comp (C.shiftMap (-n) (k i)) (b s) :=
    C.desc_inl (F := fun _ : I => s) _ i
  have ep : C.comp (a X) (C.comp (C.shiftMap (-n) d) p) = C.id X := by
    have ed : C.id X = C.desc (F := fun _ : I => s) j :=
      C.desc_unique _ _ (fun i => C.id_comp (j i))
    rw [ed]
    apply C.desc_unique
    intro i
    change C.comp _ (j i) = j i
    rw [C.comp_assoc,C.comp_assoc,pj,← C.comp_assoc (C.shiftMap (-n) d),
      ← C.shiftMap_comp,dk,← C.comp_assoc,nat,C.comp_assoc,r,C.comp_id]
  let q := C.comp p (a X)
  have eq : C.comp (C.shiftMap (-n) d) q = C.id _ := by
    unfold q
    rw [← C.comp_assoc]
    have e := congrArg (fun g => C.comp (b X) g) ep
    simp only [← C.comp_assoc,l,C.id_comp,C.comp_id] at e
    rw [e,l]
  obtain ⟨u,v,uv,_,hn⟩ := iso C n (-n) (add_neg_cancel n)
  let g := C.comp (u Y) (C.comp (C.shiftMap n q) (C.comp (v (C.shift n X)) f))
  have eg : C.comp d g = f := by
    unfold g
    rw [← C.comp_assoc,← hn,C.comp_assoc,← C.comp_assoc (C.shiftMap n _),
      ← C.shiftMap_comp,eq,C.shiftMap_id,C.id_comp,← C.comp_assoc,uv,C.id_comp]
  rw [← eg,finiteVan C s hc _ h I g,C.comp_zero]

theorem criterion (hc : IsCompactObj C s) (hs : IsSilting C s) :
    IsTilting C s ↔ ∀ i : ℤ, i < 0 → ∀ f : C.Hom s (C.shift i s), f = C.zero _ _ := by
  constructor
  · intro h i hi
    exact h.2 s (selfAdd C s) i (ne_of_lt hi)
  · intro h
    refine ⟨hs,?_⟩
    rintro x ⟨I,a,b,e⟩ n hn
    apply retract C s a b e n
    apply vanish C s hc n _ I
    rcases lt_or_gt_of_ne hn with l|r
    · exact h n l
    · exact positive C s hs n r

theorem heart (x : C.Obj) :
    (Perp C s (fun i => i > 0) x ∧ Perp C s (fun i => i ≤ 0) (C.shift (-1) x)) ↔
      Perp C s (fun i => i ≠ 0) x := by
  constructor
  · rintro ⟨h,k⟩ i hi
    rcases lt_or_gt_of_ne hi with l|r
    · have a : ∀ f : C.Hom s (C.shift (i+1 + -1) x), f = C.zero _ _ := by
        intro f
        exact cancel C (C.shiftAddInv _ _ _) (C.shiftAddFwd _ _ _) (C.shiftAdd_right _ _ _)
          f (k (i+1) (by omega) _)
      rw [show i+1 + -1 = i by omega] at a
      exact a
    · exact h i r
  · intro h
    refine ⟨fun i hi => h i (by omega),?_⟩
    intro i hi f
    exact cancel C (C.shiftAddFwd _ _ _) (C.shiftAddInv _ _ _) (C.shiftAdd_left _ _ _)
      f (h (i + -1) (by omega) _)

end
end
end OMA.Aux_mo_395011

open OMA.Aux_mo_395011 OMA.S_mo_395011

theorem OMA.solution : type_of% @OMA.S_mo_395011.main := by
  refine ⟨positive,criterion,fun C s _ x => heart C s x,?_,?_⟩
  · refine ⟨D,S 4,compact 4,sil 4 (by decide),?_⟩
    intro h
    have e := (perp 4 (fun i => i ≠ 0) (S 4)).mp (h.2 _ (selfAdd D (S 4)))
    exact e true (-1) (by decide) (by unfold R; decide)
  · have hs := sil 1 (by decide)
    refine ⟨D,S 1,compact 1,hs,(criterion D (S 1) (compact 1) hs).mpr ?_,one (S 1),?_⟩
    · apply (perp 1 (fun i => i < 0) (S 1)).mpr
      intro b n hn
      cases b <;> simp [R] <;> omega
    · intro h
      have e := congrArg (fun f : H (S 1) (S 1) => f.a false) h
      contradiction
