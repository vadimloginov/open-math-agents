import OMAStatements.S_mo_308508
import Mathlib

-- Problem: mo-308508
-- Upstream: https://mathoverflow.net/questions/308508
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open CategoryTheory MonoidalCategory
namespace OMA.Aux_mo_308508
variable {G : Type} [Groupoid.{0} G] [MonoidalCategory G]
abbrev R (A B : G) (p q : Σ X : G, X ⊗ A ⟶ B) :=
  ∃ g : p.1 ⟶ q.1, (g ▷ A) ≫ q.2 = p.2
abbrev U (A B : G) := Quot (R A B)
variable {A B C : G}
def mk {X : G} (f : X ⊗ A ⟶ B) : U A B := Quot.mk _ ⟨X,f⟩
def comp : U A B → U B C → U A C :=
  Quot.lift₂ (fun p q => mk ((α_ q.1 p.1 A).hom ≫ (q.1 ◁ p.2) ≫ q.2))
    (by
      rintro ⟨X,f⟩ ⟨Y,h⟩ ⟨Z,k⟩ ⟨g,e⟩
      refine Quot.sound ⟨g ▷ X, ?_⟩
      dsimp at *
      rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, e])
    (by
      rintro ⟨X,f⟩ ⟨Z,k⟩ ⟨Y,h⟩ ⟨g,e⟩
      refine Quot.sound ⟨Y ◁ g, ?_⟩
      dsimp at *
      rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, e])
def whisk (m : U A B) (T : G) : U (A ⊗ T) (B ⊗ T) :=
  Quot.lift (fun p => mk ((α_ p.1 A T).inv ≫ (p.2 ▷ T))) (by
    rintro ⟨X,f⟩ ⟨Y,h⟩ ⟨g,e⟩
    refine Quot.sound ⟨g, ?_⟩
    dsimp at *
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, e]) m
def eta (f : A ⟶ B) : U A B := mk ((λ_ A).hom ≫ f)
lemma post {X : G} (f : X ⊗ A ⟶ B) (g : B ⟶ C) :
    comp (mk f) (eta g) = mk (f ≫ g) := by
  refine Quot.sound ⟨(λ_ X).hom, ?_⟩
  dsimp
  rw [leftUnitor_naturality_assoc]
  monoidal
lemma assoc {D : G} (a : U A B) (b : U B C) (c : U C D) :
    comp (comp a b) c = comp a (comp b c) := by
  induction a using Quot.ind with | _ p =>
  induction b using Quot.ind with | _ q =>
  induction c using Quot.ind with | _ r =>
  symm
  refine Quot.sound ⟨(α_ r.1 q.1 p.1).hom, ?_⟩
  dsimp
  simp only [whiskerLeft_comp, Category.assoc, pentagon_assoc, associator_naturality_right_assoc]
lemma factor {X : G} (f : X ⊗ A ⟶ B) :
    comp (whisk (mk (ρ_ X).hom) A) (eta f) =
    comp (eta (λ_ A).hom) (mk f) := by
  change comp (mk ((α_ X (𝟙_ G) A).inv ≫ (ρ_ X).hom ▷ A)) _ = _
  rw [post]
  symm
  refine Quot.sound ⟨(ρ_ X).hom, ?_⟩
  dsimp
  monoidal

variable {D : Type} [Category.{0} D] [MonoidalCategory D]
variable (i : ∀ Y : D, Unique (𝟙_ D ⟶ Y))
def ins (X A : D) : A ⟶ X ⊗ A := (λ_ A).inv ≫ (i X).default ▷ A
lemma ini {X : D} (f : 𝟙_ D ⟶ X) : f = (i X).default := (i X).uniq f
lemma insL {X Y : D} (f : X ⟶ Y) (A : D) :
    ins i X A ≫ f ▷ A = ins i Y A := by
  rw [ins, ins, Category.assoc, ← comp_whiskerRight, ini i ((i X).default ≫ f)]
lemma insR (X : D) {Y Z : D} (f : Y ⟶ Z) :
    ins i X Y ≫ X ◁ f = f ≫ ins i X Z := by
  rw [ins, ins, Category.assoc, ← whisker_exchange, ← Category.assoc,
      ← leftUnitor_inv_naturality, Category.assoc]
lemma insW (X Y Z : D) :
    (ins i X Y ▷ Z) ≫ (α_ X Y Z).hom = ins i X (Y ⊗ Z) := by
  rw [ins, ins, comp_whiskerRight, Category.assoc, associator_naturality_left]
  monoidal
lemma insC (X Y Z : D) :
    ins i (X ⊗ Y) Z ≫ (α_ X Y Z).hom = ins i Y Z ≫ ins i X (Y ⊗ Z) := by
  rw [← insW, ← Category.assoc, insL]
variable (F : G ⥤ D) (μ : ∀ X Y : G, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y))
def valU {X : G} (f : X ⊗ A ⟶ B) :=
  ins i (F.obj X) (F.obj A) ≫ (μ X A).hom ≫ F.map f
include i in
lemma extendU (ε : 𝟙_ D ≅ F.obj (𝟙_ G))
    (nat : ∀ {X Y Z T : G} (f : X ⟶ Y) (g : Z ⟶ T),
      (F.map f ⊗ₘ F.map g) ≫ (μ Y T).hom = (μ X Z).hom ≫ F.map (f ⊗ₘ g))
    (coh : ∀ X Y Z : G,
      ((μ X Y).hom ▷ F.obj Z) ≫ (μ (X ⊗ Y) Z).hom ≫ F.map (α_ X Y Z).hom =
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
      (F.obj X ◁ (μ Y Z).hom) ≫ (μ X (Y ⊗ Z)).hom)
    (unit : ∀ X : G, (λ_ (F.obj X)).hom =
      (ε.hom ▷ F.obj X) ≫ (μ (𝟙_ G) X).hom ≫ F.map (λ_ X).hom) :
    ∃ H : ∀ {A B : G}, U A B → (F.obj A ⟶ F.obj B),
      (∀ {A B C : G} (m : U A B) (n : U B C), H (comp m n) = H m ≫ H n) ∧
      (∀ {A B : G} (f : A ⟶ B), H (eta f) = F.map f) ∧
      (∀ {A B : G} (m : U A B) (T : G),
        (μ A T).hom ≫ H (whisk m T) = H m ▷ F.obj T ≫ (μ B T).hom) := by
  have L {X Y : G} (f : X ⟶ Y) (T : G) :
      F.map f ▷ F.obj T ≫ (μ Y T).hom = (μ X T).hom ≫ F.map (f ▷ T) := by
    simpa using nat f (𝟙 T)
  have P (T : G) {X Y : G} (f : X ⟶ Y) :
      F.obj T ◁ F.map f ≫ (μ T Y).hom = (μ T X).hom ≫ F.map (T ◁ f) := by
    simpa using nat (𝟙 T) f
  let H : ∀ {A B : G}, U A B → (F.obj A ⟶ F.obj B) :=
    fun {A B} => Quot.lift (fun p => valU i F μ p.2) (by
      rintro ⟨X,f⟩ ⟨Y,h⟩ ⟨g,e⟩
      dsimp at *
      rw [← e, valU, valU, F.map_comp, ← Category.assoc (μ X A).hom,
        ← L, Category.assoc, ← Category.assoc, insL])
  refine ⟨@H, ?_, ?_, ?_⟩
  · intro A B C m n
    induction m using Quot.ind with | _ p =>
    induction n using Quot.ind with | _ q =>
    change valU i F μ ((α_ q.1 p.1 A).hom ≫ q.1 ◁ p.2 ≫ q.2) =
      valU i F μ p.2 ≫ valU i F μ q.2
    simp only [valU, F.map_comp, Category.assoc]
    rw [← insL i (μ q.1 p.1).hom, Category.assoc,
      ← Category.assoc (μ _ _).hom (F.map (α_ _ _ _).hom),
      ← Category.assoc (_ ▷ _) , coh]
    simp only [Category.assoc]
    rw [← Category.assoc, insC, ← Category.assoc (μ _ _).hom, ← P]
    simp only [Category.assoc]
    rw [← Category.assoc (ins i (F.obj q.1) _), insR, Category.assoc,
        ← Category.assoc (ins i (F.obj q.1) _), insR, Category.assoc]
  · intro A B f
    change valU i F μ ((λ_ A).hom ≫ f) = _
    rw [valU, ins, ← ini i ε.hom, F.map_comp, Category.assoc,
      ← Category.assoc (μ _ _).hom, ← Category.assoc (ε.hom ▷ _), ← unit,
      Iso.inv_hom_id_assoc]
  · intro A B m T
    induction m using Quot.ind with | _ p =>
    change (μ A T).hom ≫ valU i F μ ((α_ p.1 A T).inv ≫ p.2 ▷ T) =
      valU i F μ p.2 ▷ F.obj T ≫ _
    simp only [valU, F.map_comp, comp_whiskerRight, Category.assoc, L]
    rw [← Category.assoc, ← insR, Category.assoc, ← insW, Category.assoc,
      ← Category.assoc (μ _ _).hom (F.map (α_ _ _ _).inv),
      ← Category.assoc (_ ◁ _), ← Category.assoc (α_ _ _ _).hom]
    rw [← Category.assoc (F.obj _ ◁ _) (μ _ _).hom, ← Category.assoc (α_ _ _ _).hom,
      ← Category.assoc (α_ _ _ _).hom, Category.assoc (α_ _ _ _).hom (_ ◁ _), ← coh]
    simp

lemma uniqueU (H K : ∀ {A B : G}, U A B → (F.obj A ⟶ F.obj B))
    (hc : ∀ {A B C : G} (m : U A B) (n : U B C), H (comp m n) = H m ≫ H n)
    (he : ∀ {A B : G} (f : A ⟶ B), H (eta f) = F.map f)
    (hw : ∀ {A B : G} (m : U A B) (T : G),
        (μ A T).hom ≫ H (whisk m T) = H m ▷ F.obj T ≫ (μ B T).hom)
    (kc : ∀ {A B C : G} (m : U A B) (n : U B C), K (comp m n) = K m ≫ K n)
    (ke : ∀ {A B : G} (f : A ⟶ B), K (eta f) = F.map f)
    (kw : ∀ {A B : G} (m : U A B) (T : G),
        (μ A T).hom ≫ K (whisk m T) = K m ▷ F.obj T ≫ (μ B T).hom)
    (j : ∀ Y : D, Unique (𝟙_ D ⟶ Y)) (ε : 𝟙_ D ≅ F.obj (𝟙_ G))
    (m : U A B) : H m = K m := by
  induction m using Quot.ind with | _ p =>
  let t := mk (ρ_ p.1).hom
  have e : H t = K t := by
    apply (cancel_epi ε.hom).mp
    rw [ini j (ε.hom ≫ H t), ini j (ε.hom ≫ K t)]
  have w : H (whisk t A) = K (whisk t A) := by
    apply (cancel_epi (μ _ _).hom).mp
    rw [hw, kw, e]
  change H (mk p.2) = K (mk p.2)
  apply (cancel_epi (F.map (λ_ A).hom)).mp
  rw [← he, ← hc, ← factor, hc, he, w, he, ← ke (λ_ A).hom, ← kc, ← factor, kc, ke]

lemma extendFin {a b : ℕ} (f : Fin a ↪ Fin b) :
    ∃ (x : ℕ) (e : Fin (x + a) ≃ Fin b), ∀ i, e (Fin.natAdd x i) = f i := by
  classical
  have h := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_fin] at h
  let d := finCongr (Nat.sub_add_cancel h)
  let g := (Fin.natAddEmb (b-a) (m := a)).trans d.toEmbedding
  let e := (Equiv.ofInjective g g.injective).symm.trans (Equiv.ofInjective f f.injective)
  refine ⟨b-a, d.trans e.extendSubtype, fun j => ?_⟩
  change e.extendSubtype (g j) = f j
  rw [Equiv.extendSubtype_apply_of_mem e _ ⟨j,rfl⟩]
  change ((Equiv.ofInjective f f.injective)
    ((Equiv.ofInjective g g.injective).symm ((Equiv.ofInjective g g.injective) j))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

lemma restrictFin {x y a b : ℕ} (p : Fin (x+a) ≃ Fin b) (q : Fin (y+a) ≃ Fin b)
    (h : ∀ i, p (Fin.natAdd x i) = q (Fin.natAdd y i)) :
    ∃ g : Fin x ≃ Fin y, ∀ i, q (Fin.castAdd a (g i)) = p (Fin.castAdd a i) := by
  have e := Fintype.card_congr (p.trans q.symm)
  simp only [Fintype.card_fin] at e
  obtain rfl : x = y := by omega
  have lt (i : Fin x) : (q.symm (p (Fin.castAdd a i))).val < x := by
    by_contra! hh
    let j : Fin a := ⟨(q.symm (p (Fin.castAdd a i))).val - x, by omega⟩
    have eq : q.symm (p (Fin.castAdd a i)) = Fin.natAdd x j := by
      ext
      simp only [Fin.val_natAdd, j]
      omega
    have bad := p.injective ((q.symm_apply_eq.mp eq).trans (h j).symm)
    have := congrArg Fin.val bad
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  let g : Fin x → Fin x := fun i => ⟨_,lt i⟩
  have hg (i : Fin x) : q (Fin.castAdd a (g i)) = p (Fin.castAdd a i) :=
    q.apply_symm_apply _
  have inj : Function.Injective g := by
    intro i j hij
    have eq := p.injective ((hg i).symm.trans (by rw [hij,hg]))
    exact Fin.ext (congrArg (fun z : Fin (x+a) => z.val) eq)
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj),hg⟩
end OMA.Aux_mo_308508
open OMA.Aux_mo_308508

theorem OMA.solution : type_of% @OMA.S_mo_308508.main := by
  constructor
  · intro G _ _ Rel HomU idU et
    refine ⟨@comp G _ _, @whisk G _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intros
      rfl
    · intros
      rfl
    · intro A B m
      induction m using Quot.ind with | _ p =>
      refine Quot.sound ⟨(ρ_ p.1).hom, ?_⟩
      dsimp
      rw [triangle_assoc]
    · intro A B m
      induction m using Quot.ind with | _ p =>
      have h := post p.2 (𝟙 B)
      simpa only [eta, Category.comp_id] using! h
    · exact fun m n k => assoc m n k
    · intro A
      simp only [et, idU, Category.comp_id]
    · intro A B C f g
      change eta (f ≫ g) = comp (mk ((λ_ A).hom ≫ f)) (eta g)
      rw [post, Category.assoc]
      rfl
    · intro B m
      induction m using Quot.ind with | _ p =>
      refine Quot.sound ⟨(ρ_ p.1).inv ≫ p.2, ?_⟩
      dsimp
      rw [rightUnitor_naturality, Iso.hom_inv_id_assoc]
    · intro D _ _ j F ε μ nat coh unit
      obtain ⟨H,hc,he,hw⟩ := extendU j F μ ε nat coh unit
      refine ⟨@H, ?_, @hc, @he, @hw, ?_⟩
      · intro A
        simpa only [eta, Category.comp_id, F.map_id] using! he (𝟙 A)
      · intro K kc ke kw A B m
        exact uniqueU F μ (@K) (@H) kc ke kw hc he hw j ε m
  · intro block RelFin HomFin idFin
    have left {x y a : ℕ} (g : Fin x ≃ Fin y) (i : Fin x) :
        block (a := a) g (Fin.castAdd a i) = Fin.castAdd a (g i) := by
      simp [block]
    have right {x y a : ℕ} (g : Fin x ≃ Fin y) (i : Fin a) :
        block g (Fin.natAdd x i) = Fin.natAdd y i := by
      simp [block]
      rfl
    let r (a b : ℕ) : HomFin a b → (Fin a ↪ Fin b) :=
      Quot.lift (fun p => (Fin.natAddEmb p.1).trans p.2.toEmbedding) (by
        intro p q h
        obtain ⟨g,e⟩ := h
        ext i
        exact congrArg Fin.val (by simpa only [right] using! (e (Fin.natAdd p.1 i)).symm))
    have bij (a b : ℕ) : Function.Bijective (r a b) := by
      constructor
      · intro m n
        induction m using Quot.ind with | _ p =>
        induction n using Quot.ind with | _ q =>
        intro h
        have eq (i : Fin a) : p.2 (Fin.natAdd p.1 i) = q.2 (Fin.natAdd q.1 i) :=
          DFunLike.congr_fun h i
        obtain ⟨g,hg⟩ := restrictFin p.2 q.2 eq
        refine Quot.sound ⟨g, ?_⟩
        intro i
        induction i using Fin.addCases with
        | left i => rw [left,hg]
        | right i => rw [right,eq]
      · intro f
        obtain ⟨x,e,h⟩ := extendFin f
        exact ⟨Quot.mk _ ⟨x,e⟩, Function.Embedding.ext h⟩
    let E (a b : ℕ) := Equiv.ofBijective (r a b) (bij a b)
    let c : ∀ {a b d : ℕ}, HomFin a b → HomFin b d → HomFin a d :=
      fun {a b d} m n => (E a d).symm (((E a b) m).trans ((E b d) n))
    have ident (a : ℕ) : E a a (idFin a) = Function.Embedding.refl (Fin a) := by
      ext i
      change 0 + i.val = i.val
      omega
    have mul {a b d : ℕ} (m : HomFin a b) (n : HomFin b d) :
        E a d (c m n) = ((E a b) m).trans ((E b d) n) :=
      (E a d).apply_symm_apply _
    refine ⟨@c, E, ?_, ident, @mul, ?_, ?_⟩
    · intros
      rfl
    · intro a b m
      constructor
      · rintro ⟨n,_,_⟩
        have h := Fintype.card_le_of_injective _ ((E a b) m).injective
        have k := Fintype.card_le_of_injective _ ((E b a) n).injective
        simpa using Nat.le_antisymm h k
      · rintro rfl
        let e := Equiv.ofBijective ((E a a) m)
          (Finite.injective_iff_bijective.mp ((E a a) m).injective)
        refine ⟨(E a a).symm e.symm.toEmbedding, ?_, ?_⟩
        · apply (E a a).injective
          rw [mul, ident, Equiv.apply_symm_apply]
          exact Function.Embedding.ext e.symm_apply_apply
        · apply (E a a).injective
          rw [mul, ident, Equiv.apply_symm_apply]
          exact Function.Embedding.ext e.apply_symm_apply
    · intro a m
      induction m using Quot.ind with | _ p =>
      obtain ⟨x,f⟩ := p
      have h := Fintype.card_congr f
      simp only [Fintype.card_fin] at h
      obtain rfl : x = 0 := by omega
      refine ⟨f,rfl,?_⟩
      intro g eq
      have he := congrArg (E a a) eq
      apply Equiv.ext
      intro i
      induction i using Fin.addCases with
      | left j => exact Fin.elim0 j
      | right j => exact (DFunLike.congr_fun he j).symm
