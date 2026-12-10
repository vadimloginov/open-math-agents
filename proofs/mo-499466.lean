import OMAStatements.S_mo_499466
import Mathlib

-- Problem: mo-499466
-- Upstream: https://mathoverflow.net/questions/499466
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_499466

open CategoryTheory Opposite OMA.S_mo_499466

abbrev D := SimplexCategory.Truncated 1
abbrev P := Dᵒᵖ ⥤ Type

theorem sp : s ≫ ε = 𝟙 pt := by
  apply ObjectProperty.hom_ext
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
    Subsingleton.elim (α := Fin 1) _ _))

theorem tp : t ≫ ε = 𝟙 pt := by
  apply ObjectProperty.hom_ext
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
    Subsingleton.elim (α := Fin 1) _ _))

theorem ps : ε ≫ s ≠ 𝟙 seg := by
  intro h
  have hh := congrArg (fun f : seg ⟶ seg => f.hom.toOrderHom 1) h
  exact (by decide : (0 : Fin 2) ≠ 1) hh

theorem pt' : ε ≫ t ≠ 𝟙 seg := by
  intro h
  have hh := congrArg (fun f : seg ⟶ seg => f.hom.toOrderHom 0) h
  exact (by decide : (1 : Fin 2) ≠ 0) hh

def objRec {M : D → Sort*} (a : M pt) (b : M seg) : (x : D) → M x
  | ⟨⟨0⟩, _⟩ => a
  | ⟨⟨1⟩, _⟩ => b
  | ⟨⟨n+2⟩, h⟩ => False.elim (by change n+2 ≤ 1 at h; omega)

theorem obj_cases (x : D) : x = pt ∨ x = seg :=
  objRec (M := fun x => x = pt ∨ x = seg) (Or.inl rfl) (Or.inr rfl) x

theorem op_cases (x : Dᵒᵖ) : x = op pt ∨ x = op seg := by
  rcases obj_cases x.unop with h | h
  · left; exact unop_injective h
  · right; exact unop_injective h

theorem hom_pp (f : pt ⟶ pt) : f = 𝟙 pt := by
  apply ObjectProperty.hom_ext
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
    Subsingleton.elim (α := Fin 1) _ _))

theorem hom_ep (f : seg ⟶ pt) : f = ε := by
  apply ObjectProperty.hom_ext
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
    Subsingleton.elim (α := Fin 1) _ _))

theorem hom_pe (f : pt ⟶ seg) : f = s ∨ f = t := by
  have h : f.hom.toOrderHom 0 = 0 ∨ f.hom.toOrderHom 0 = 1 := by
    generalize f.hom.toOrderHom 0 = a
    fin_cases a <;> decide
  rcases h with h | h
  · left; apply ObjectProperty.hom_ext
    exact SimplexCategory.Hom.ext_zero_left _ _ h
  · right; apply ObjectProperty.hom_ext
    exact SimplexCategory.Hom.ext_zero_left _ _ h

theorem hom_ee (f : seg ⟶ seg) : f = 𝟙 seg ∨ f = ε ≫ s ∨ f = ε ≫ t := by
  rcases SimplexCategory.eq_of_one_to_one f.hom with ⟨a, ha⟩ | ha
  · fin_cases a
    · right; left; apply ObjectProperty.hom_ext; rw [ha]; apply SimplexCategory.Hom.ext_one_left <;> rfl
    · right; right; apply ObjectProperty.hom_ext; rw [ha]; apply SimplexCategory.Hom.ext_one_left <;> rfl
  · left; exact ObjectProperty.hom_ext _ ha

def F : P ⥤ RGraph where
  obj := toRGraph
  map η := ⟨η.app (op pt), η.app (op seg),
    fun e => (η.naturality_apply s.op e).symm,
    fun e => (η.naturality_apply t.op e).symm,
    fun v => η.naturality_apply ε.op v⟩
  map_id _X := rfl
  map_comp _f _g := rfl


def opRec {M : Dᵒᵖ → Sort*} (a : M (op pt)) (b : M (op seg)) : (x : Dᵒᵖ) → M x :=
  fun x => objRec (M := fun y => M (op y)) a b x.unop

theorem rhom_ext {X Y : RGraph} {f g : X ⟶ Y}
    (hv : RGraph.Hom.fV f = RGraph.Hom.fV g)
    (he : RGraph.Hom.fE f = RGraph.Hom.fE g) : f = g := by
  change RGraph.Hom X Y at f g
  cases f; cases g; cases hv; cases he; rfl

theorem F_faithful : F.Faithful where
  map_injective := by
    intro X Y f g h
    apply NatTrans.ext
    funext x
    rcases op_cases x with rfl | rfl
    · apply TypeCat.Hom.ext
      exact congrArg (fun k : F.obj X ⟶ F.obj Y => TypeCat.Fun.mk k.fV) h
    · apply TypeCat.Hom.ext
      exact congrArg (fun k : F.obj X ⟶ F.obj Y => TypeCat.Fun.mk k.fE) h

theorem gen_naturality {X Y : P} (α : ∀ a, X.obj a ⟶ Y.obj a)
    (hs : X.map s.op ≫ α (op pt) = α (op seg) ≫ Y.map s.op)
    (ht : X.map t.op ≫ α (op pt) = α (op seg) ≫ Y.map t.op)
    (he : X.map ε.op ≫ α (op seg) = α (op pt) ≫ Y.map ε.op)
    {a b : Dᵒᵖ} (f : a ⟶ b) : X.map f ≫ α b = α a ≫ Y.map f := by
  rcases op_cases a with rfl | rfl <;> rcases op_cases b with rfl | rfl
  · rw [← Quiver.Hom.op_unop f, hom_pp f.unop, op_id]
    simp
  · rw [← Quiver.Hom.op_unop f, hom_ep f.unop]
    exact he
  · rcases hom_pe f.unop with h | h
    · rw [← Quiver.Hom.op_unop f, h]; exact hs
    · rw [← Quiver.Hom.op_unop f, h]; exact ht
  · rcases hom_ee f.unop with h | h | h
    · rw [← Quiver.Hom.op_unop f, h, op_id]; simp
    · rw [← Quiver.Hom.op_unop f, h, op_comp, X.map_comp, Y.map_comp, Category.assoc, he,
        ← Category.assoc, hs, Category.assoc]
    · rw [← Quiver.Hom.op_unop f, h, op_comp, X.map_comp, Y.map_comp, Category.assoc, he,
        ← Category.assoc, ht, Category.assoc]

theorem F_full : F.Full where
  map_surjective := by
    intro X Y f
    let α : ∀ a, X.obj a ⟶ Y.obj a :=
      opRec (TypeCat.ofHom f.fV) (TypeCat.ofHom f.fE)
    have hs : X.map s.op ≫ α (op pt) = α (op seg) ≫ Y.map s.op := by
      ext e
      exact (f.src_comm e).symm
    have ht : X.map t.op ≫ α (op pt) = α (op seg) ≫ Y.map t.op := by
      ext e
      exact (f.tgt_comm e).symm
    have he : X.map ε.op ≫ α (op seg) = α (op pt) ≫ Y.map ε.op := by
      ext v
      exact f.refl_comm v
    refine ⟨{ app := α, naturality := fun _ _ g => gen_naturality α hs ht he g }, ?_⟩
    exact rhom_ext rfl rfl


def GObj (G : RGraph) : D → Type := objRec G.V G.E

def GMap (G : RGraph) {a b : D} : (a ⟶ b) → (GObj G b ⟶ GObj G a) :=
  objRec (M := fun a => (a ⟶ b) → (GObj G b ⟶ GObj G a))
    (objRec (M := fun b => (pt ⟶ b) → (GObj G b ⟶ GObj G pt))
      (fun _ => 𝟙 _)
      (fun f => TypeCat.ofHom (if f.hom.toOrderHom 0 = 0 then G.src else G.tgt)) b)
    (objRec (M := fun b => (seg ⟶ b) → (GObj G b ⟶ GObj G seg))
      (fun _ => TypeCat.ofHom G.refl)
      (fun f => TypeCat.ofHom (if f.hom.toOrderHom 0 = 0 then
        if f.hom.toOrderHom 1 = 1 then id else G.refl ∘ G.src
        else G.refl ∘ G.tgt)) b) a

theorem GMap_pp (G : RGraph) : GMap G (𝟙 pt) = 𝟙 _ := rfl
theorem GMap_ee (G : RGraph) : GMap G (𝟙 seg) = 𝟙 _ := rfl
theorem GMap_s (G : RGraph) : GMap G s = TypeCat.ofHom G.src := rfl
theorem GMap_t (G : RGraph) : GMap G t = TypeCat.ofHom G.tgt := rfl
theorem GMap_e (G : RGraph) : GMap G ε = TypeCat.ofHom G.refl := rfl
theorem GMap_es (G : RGraph) : GMap G (ε ≫ s) = TypeCat.ofHom (G.refl ∘ G.src) := rfl
theorem GMap_et (G : RGraph) : GMap G (ε ≫ t) = TypeCat.ofHom (G.refl ∘ G.tgt) := rfl

theorem GMap_id (G : RGraph) (a : D) : GMap G (𝟙 a) = 𝟙 _ := by
  rcases obj_cases a with rfl | rfl <;> rfl

theorem sp_assoc {x : D} (f : pt ⟶ x) : s ≫ ε ≫ f = f := by
  rw [← Category.assoc, sp, Category.id_comp]

theorem tp_assoc {x : D} (f : pt ⟶ x) : t ≫ ε ≫ f = f := by
  rw [← Category.assoc, tp, Category.id_comp]

theorem GMap_comp (G : RGraph) {a b c : D} (f : a ⟶ b) (g : b ⟶ c) :
    GMap G (f ≫ g) = GMap G g ≫ GMap G f := by
  rcases obj_cases a with rfl | rfl <;>
    rcases obj_cases b with rfl | rfl <;>
    rcases obj_cases c with rfl | rfl
  all_goals
    first
    | rw [hom_pp f]
    | rw [hom_ep f]
    | (rcases hom_pe f with rfl | rfl)
    | (rcases hom_ee f with rfl | rfl | rfl)
  all_goals
    first
    | rw [hom_pp g]
    | rw [hom_ep g]
    | (rcases hom_pe g with rfl | rfl)
    | (rcases hom_ee g with rfl | rfl | rfl)
  all_goals
    simp only [Category.assoc, sp, tp, sp_assoc, tp_assoc, Category.id_comp, Category.comp_id,
      GMap_pp, GMap_ee, GMap_s, GMap_t, GMap_e, GMap_es, GMap_et]
  all_goals
    ext x
    first
    | rfl
    | exact (G.src_refl x).symm
    | exact (G.tgt_refl x).symm
    | (change _ = G.src (G.refl _); rw [G.src_refl])
    | (change _ = G.tgt (G.refl _); rw [G.tgt_refl])
    | (change _ = G.refl (G.src (G.refl _)); rw [G.src_refl])
    | (change _ = G.refl (G.tgt (G.refl _)); rw [G.tgt_refl])
  all_goals rfl

def fromGraph (G : RGraph) : P where
  obj a := GObj G a.unop
  map f := GMap G f.unop
  map_id a := GMap_id G a.unop
  map_comp f g := GMap_comp G g.unop f.unop

theorem F_essSurj : F.EssSurj := by
  apply Functor.essSurj_of_surj
  intro G
  refine ⟨fromGraph G, ?_⟩
  cases G
  rfl

end OMA.Aux_mo_499466

open OMA.Aux_mo_499466 in
theorem OMA.solution : type_of% @OMA.S_mo_499466.main := by
  exact ⟨sp, tp, ps, pt', F, ⟨F_faithful, F_full, F_essSurj⟩, fun _ => rfl⟩
