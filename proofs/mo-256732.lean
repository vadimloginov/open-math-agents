import OMAStatements.S_mo_256732
import Mathlib

-- Problem: mo-256732
-- Upstream: https://mathoverflow.net/questions/256732
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_256732
namespace OMA.Aux_mo_256732

variable {α β γ : Type}

theorem reflE (α : Type) : HasEquiv α α := ⟨id,id,fun _ => rfl,fun _ => rfl⟩

theorem revE (h : HasEquiv α β) : HasEquiv β α := by
  obtain ⟨f,g,a,b⟩ := h
  exact ⟨g,f,b,a⟩

theorem chain (h : HasEquiv α β) (k : HasEquiv β γ) : HasEquiv α γ := by
  obtain ⟨f,g,a,b⟩ := h
  obtain ⟨u,v,c,d⟩ := k
  exact ⟨u ∘ f,g ∘ v,by simp [Function.comp,a,c],by simp [Function.comp,b,d]⟩

theorem single (h : HasEquiv α Unit) (x y : α) : x = y := by
  obtain ⟨f,g,a,_⟩ := h
  exact (a x).symm.trans (a y)

variable {H : HomotopySpaceCat} (A : GammaSpace H)

def pointed (x : H.Map H.pt (A.obj 0)) : PtGammaSpace H where
  obj n := ⟨A.obj n,H.comp x (A.map (zeroTo n))⟩
  map {m n} f := ⟨A.map f,by
    change H.comp (H.comp x _) _ = H.comp x _
    have e : gammaComp (zeroTo m) f = zeroTo n := by
      unfold gammaComp zeroTo
      simp only [f.map_base]
    rw [H.comp_assoc, ← A.map_comp, e]⟩
  map_id n := by simp only [ptId,A.map_id]
  map_comp f g := by simp only [ptComp,A.map_comp]

theorem connected (h : IsSpecial A) : HasEquiv (H.pi0 (A.obj 0)) Unit :=
  chain (β := H.pi0 H.pt) ⟨_, H.pi0_we (h 0)⟩ H.pi0_pt

theorem bad (h : IsSpecial A) (k : IsSpecial (adjoinDisjointPt A)) : False := by
  obtain ⟨_,g,_,_⟩ := connected A h
  have e := chain (revE (H.pi0_disjoint (A.obj 0))) (connected _ k)
  cases single e none (some (g ()))

variable {L : LoopSystem} (E : PosOmegaSpectrum L)

def gp : OmegaSpectrum L where
  level
    | 0 => L.loop (E.level 1)
    | n+1 => E.level (n+1)
  structMap
    | 0 => ptId _
    | n+1 => E.structMap (n+1)
  isOmega
    | 0 => L.H.we_id _
    | n+1 => E.isPosOmega _ (by omega)

def alt (X : PtSpace L.H) : Nat → PtSpace L.H
  | 0 => X
  | 1 => L.loop X
  | n+2 => alt X n

variable {E} (B : BottPeriodicityData L E)

def step : ∀ n, PtMap (alt (L.loop (E.level 1)) n)
    (L.loop (alt (L.loop (E.level 1)) (n+1)))
  | 0 => B.bottMap
  | 1 => ptId _
  | n+2 => step n

theorem stepWE : ∀ n, L.H.IsWE (step B n).map
  | 0 => B.bott_we
  | 1 => L.H.we_id _
  | n+2 => stepWE n

def ku : OmegaSpectrum L := ⟨alt (L.loop (E.level 1)), step B, stepWE B⟩

theorem loops {X Y : PtSpace L.H} (f : PtMap X Y) (h : L.H.IsWE f.map) :
    ∀ k, L.H.IsWE (iterLoopMap L k f).map
  | 0 => h
  | k+1 => L.loop_preserves_we _ (loops f h k)

theorem shift (X : PtSpace L.H) (k : Nat) :
    iterLoop L k (iterLoop L 2 X) = iterLoop L (k+2) X := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg L.loop ih

theorem period (m : Int) : HasEquiv (stablePi L (ku B) m) (stablePi L (ku B) (m+2)) := by
  match m with
  | .ofNat k =>
    change HasEquiv (homotopySet L k (L.loop (E.level 1)))
      (homotopySet L (k+2) (L.loop (E.level 1)))
    unfold homotopySet
    rw [← shift]
    exact ⟨_,L.H.pi0_we (loops _ B.bott_we k)⟩
  | .negSucc 0 => exact reflE _
  | .negSucc 1 => exact reflE _
  | .negSucc (k+2) =>
    rw [show Int.negSucc (k+2) + 2 = Int.negSucc k by omega]
    exact reflE _

theorem parity (X : PtSpace L.H) (j r : Nat) :
    alt X (2*j+r) = alt X r := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2*(j+1)+r = 2*j+r+2 by omega]
    exact ih

theorem uniqueP (F : OmegaSpectrum L)
    (p : ∀ m, HasEquiv (stablePi L F m) (stablePi L F (m+2)))
    (a : HasEquiv (stablePi L F 0) (stablePi L (ku B) 0))
    (b : HasEquiv (stablePi L F 1) (stablePi L (ku B) 1)) (m : Int) :
    HasEquiv (stablePi L F m) (stablePi L (ku B) m) := by
  by_cases h : m < 0
  · have t := uniqueP F p a b (m+2)
    exact chain (p m) (chain t (revE (period B m)))
  by_cases k : m ≥ 2
  · have t := uniqueP F p a b (m-2)
    have u := chain (revE (p (m-2))) (chain t (period B (m-2)))
    simpa using u
  rcases show m = 0 ∨ m = 1 by omega with rfl|rfl
  · exact a
  · exact b
termination_by (2*m-1).natAbs
decreasing_by all_goals omega

inductive Code where
  | one
  | pair (x y : Code)
  | plus (x : Code)

def val : Code → Type
  | .one => Unit
  | .pair x y => val x × val y
  | .plus x => Option (val x)

def cat : HomotopySpaceCat where
  Space := Code
  Map x y := val x → val y
  id _ := id
  comp f g := g ∘ f
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  IsWE f := Function.Bijective f
  we_id _ := Function.bijective_id
  we_comp a b := b.comp a
  we_two_of_three_left {X Y Z f g} a b := by
    refine ⟨fun _ _ h => b.1 (congrArg g h),fun y => ?_⟩
    obtain ⟨x,h⟩ := b.2 (g y)
    exact ⟨x,a.1 h⟩
  we_two_of_three_right {X Y Z f g} a b := by
    refine ⟨?_,fun z => ?_⟩
    · intro x y h
      obtain ⟨u,rfl⟩ := a.2 x
      obtain ⟨v,rfl⟩ := a.2 y
      exact congrArg f (b.1 h)
    · obtain ⟨x,h⟩ := b.2 z
      exact ⟨f x,h⟩
  pt := .one
  toPt _ _ := ()
  toPt_unique _ _ := funext fun _ => Subsingleton.elim (α := Unit) _ _
  prod := Code.pair
  fst _ _ := Prod.fst
  snd _ _ := Prod.snd
  pair f g z := (f z,g z)
  pair_fst _ _ := rfl
  pair_snd _ _ := rfl
  pair_unique _ _ a b := funext fun x => Prod.ext (congrFun a x) (congrFun b x)
  addDisjointPt := Code.plus
  disjointMap f := Option.map f
  disjointMap_id _ := by funext x; cases x <;> rfl
  disjointMap_comp _ _ := by funext x; cases x <;> rfl
  disjointInl _ := some
  disjointBase _ _ := none
  disjointRec f p := fun x => Option.elim x (p ()) f
  disjointRec_inl _ _ := rfl
  disjointRec_base _ _ := rfl
  disjointRec_unique _ _ a b := by
    funext x
    cases x with
    | none => exact congrFun b ()
    | some y => exact congrFun a y
  pi0 := val
  pi0_map f := f
  pi0_map_id _ _ := rfl
  pi0_map_comp _ _ _ := rfl
  pi0_we {X Y f} h := by
    let e := Equiv.ofBijective f h
    exact ⟨e.symm,e.left_inv,e.right_inv⟩
  pi0_pt := reflE _
  pi0_disjoint _ := reflE _

def model : LoopSystem := ⟨cat,id,fun f => f,fun _ => rfl,fun _ _ => rfl,fun _ h => h⟩

def trivialG : GammaSpace cat where
  obj _ := cat.pt
  map _ := cat.id _
  map_id _ := rfl
  map_comp _ _ := rfl

theorem specialG : IsSpecial trivialG := by
  have t (n : Nat) (x y : val (iterProd cat cat.pt n)) : x = y := by
    induction n with
    | zero => exact Subsingleton.elim (α := Unit) _ _
    | succ n ih =>
      change Unit × val (iterProd cat cat.pt n) at x y
      exact Prod.ext (Subsingleton.elim _ _) (ih _ _)
  intro n
  exact ⟨fun _ _ _ => Subsingleton.elim (α := Unit) _ _,fun _ => ⟨(),t n _ _⟩⟩

def constE (X : PtSpace model.H) : PosOmegaSpectrum model :=
  ⟨fun _ => X,fun _ => ptId X,fun _ _ => cat.we_id _⟩

def constB (X : PtSpace model.H) : BottPeriodicityData model (constE X) :=
  ⟨ptId X,cat.we_id _⟩

def onePt : PtSpace model.H := ⟨cat.pt,cat.id _⟩
def twoPt : PtSpace model.H := ⟨cat.addDisjointPt cat.pt,cat.disjointBase _⟩

end OMA.Aux_mo_256732
open OMA.Aux_mo_256732

theorem OMA.solution : type_of% @OMA.S_mo_256732.main := by
  refine ⟨?_,?_,?_⟩
  · intro H A
    refine ⟨?_,?_,bad A⟩
    · intro h
      have x : H.Map H.pt (A.obj 0) := by rw [show A.obj 0 = H.pt from h]; exact H.id _
      exact ⟨pointed A x,fun _ => rfl,fun _ => HEq.rfl⟩
    · intro h x y
      refine ⟨⟨pointed A x,fun _ => rfl,fun _ => HEq.rfl⟩,?_⟩
      intro n u
      rw [H.pi0_map_comp,H.pi0_map_comp,single (connected A h) (H.pi0_map x u) (H.pi0_map y u)]
  · intro L E B
    refine ⟨gp E,ku B,fun _ => reflE _,period B,?_,?_,fun h k => h (k+1) (by omega),
      fun F p a b => uniqueP B F p a b,fun f h k => L.H.pi0_we (loops _ h k)⟩
    · intro j
      change HasEquiv (L.H.pi0 (alt (L.loop (E.level 1)) (2*j+2)).space) _
      rw [parity]
      exact reflE _
    · intro j
      change HasEquiv (L.H.pi0 (alt (L.loop (E.level 1)) (2*j+1)).space) _
      rw [parity]
      exact reflE _
  · refine ⟨model,trivialG,constE onePt,constB onePt,ku (constB twoPt),rfl,
      specialG,bad _ specialG,fun _ _ => reflE Unit,period _,?_,?_⟩
    all_goals
      change ∃ a b : Option Unit, a ≠ b
      exact ⟨none,some (),by simp⟩
