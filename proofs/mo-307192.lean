import OMAStatements.S_mo_307192
import Mathlib

-- Problem: mo-307192
-- Upstream: https://mathoverflow.net/questions/307192
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P307192
open OMA.S_mo_307192

def pull {C : SmallCat} {n k : Nat} (σ : CatChain C n) (φ : Fin (k+1) → Fin (n+1))
    (hφ : ∀ i j : Fin (k+1), i.val ≤ j.val → (φ i).val ≤ (φ j).val) : CatChain C k where
  obj := fun i => σ.obj (φ i)
  mor := fun i j h => σ.mor (φ i) (φ j) (hφ i j h)
  mor_id := fun i => σ.mor_id (φ i)
  mor_comp := fun i j l _ _ => σ.mor_comp (φ i) (φ j) (φ l) _ _

theorem pull_congr {C : SmallCat} {n k : Nat} (σ : CatChain C n) {φ ψ : Fin (k+1) → Fin (n+1)}
    (h : φ = ψ) (hφ) (hψ) : pull σ φ hφ = pull σ ψ hψ := by
  subst h; rfl

theorem chain_ext {C : SmallCat} {n : Nat} {σ τ : CatChain C n}
    (ho : ∀ i, σ.obj i = τ.obj i)
    (hm : ∀ i j h, HEq (σ.mor i j h) (τ.mor i j h)) : σ = τ := by
  cases σ with
  | mk o m a b =>
    cases τ with
    | mk o' m' a' b' =>
      have : o = o' := funext ho
      subst this
      have : m = m' := by
        funext i j h
        exact eq_of_heq (hm i j h)
      subst this
      rfl

theorem obj_eq {C : SmallCat} {n : Nat} {σ τ : CatChain C n} (h : σ = τ) (i) :
    σ.obj i = τ.obj i := by rw [h]

theorem mor_heq {C : SmallCat} {n : Nat} {σ τ : CatChain C n} (h : σ = τ) (i j l) :
    HEq (σ.mor i j l) (τ.mor i j l) := by subst h; rfl

theorem mor_idx {C : SmallCat} {n : Nat} (σ : CatChain C n) {i i' j j' : Fin (n+1)}
    (hi : i = i') (hj : j = j') (l l') : HEq (σ.mor i j l) (σ.mor i' j' l') := by
  subst hi; subst hj; rfl

theorem mor_heq_id {C : SmallCat} {n : Nat} (σ : CatChain C n) {i j : Fin (n+1)}
    (h : i = j) (l) : HEq (σ.mor i j l) (C.id (σ.obj i)) := by
  subst h; exact heq_of_eq (σ.mor_id i)

theorem id_heq {C : SmallCat} {X Y : C.Obj} (h : X = Y) : HEq (C.id X) (C.id Y) := by
  subst h; rfl

theorem comp_heq {C : SmallCat} {W X Y : C.Obj} (q : C.Hom X Y) (e : X = Y)
    (h : HEq q (C.id X)) (f : C.Hom W X) : HEq f (C.comp q f) := by
  subst e
  have := eq_of_heq h
  subst this
  rw [C.id_comp]

theorem chain0_ext {C : SmallCat} {σ τ : CatChain C 0}
    (h : σ.obj ⟨0, by omega⟩ = τ.obj ⟨0, by omega⟩) : σ = τ := by
  have key : ∀ i : Fin 1, i = ⟨0, by omega⟩ := fun i => Fin.ext (by omega)
  apply chain_ext
  · intro i; rw [key i]; exact h
  · intro i j l
    have hi := key i
    have hj := key j
    subst hi; subst hj
    exact (mor_heq_id σ rfl _).trans ((id_heq h).trans (mor_heq_id τ rfl _).symm)

def o1 {T : Type} (X Y : T) : Fin 2 → T
  | ⟨0, _⟩ => X
  | ⟨1, _⟩ => Y

def chain1 (C : SmallCat) (X Y : C.Obj) (m : C.Hom X Y) : CatChain C 1 where
  obj := o1 X Y
  mor := fun i j h => match i, j, h with
    | ⟨0, _⟩, ⟨0, _⟩, _ => C.id X
    | ⟨0, _⟩, ⟨1, _⟩, _ => m
    | ⟨1, _⟩, ⟨0, _⟩, h => absurd h (by simp)
    | ⟨1, _⟩, ⟨1, _⟩, _ => C.id Y
  mor_id := fun i => match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  mor_comp := fun i j k hij hjk => match i, j, k, hij, hjk with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, _, _ => C.id_comp _
    | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, _, _ => C.comp_id _
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, _, _ => C.id_comp _
    | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, _, _ => C.id_comp _
    | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, h, _ => absurd h (by simp)
    | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, h, _ => absurd h (by simp)
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, _, h => absurd h (by simp)
    | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, _, h => absurd h (by simp)

theorem eq_chain1{C : SmallCat} (τ : CatChain C 1) :
    τ = chain1 C (τ.obj ⟨0, by omega⟩) (τ.obj ⟨1, by omega⟩)
      (τ.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) := by
  apply chain_ext
  · intro i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  · intro i j h
    match i, j, h with
    | ⟨0, _⟩, ⟨0, _⟩, _ => exact heq_of_eq (τ.mor_id _)
    | ⟨0, _⟩, ⟨1, _⟩, _ => exact HEq.rfl
    | ⟨1, _⟩, ⟨0, _⟩, h => exact absurd h (by simp)
    | ⟨1, _⟩, ⟨1, _⟩, _ => exact heq_of_eq (τ.mor_id _)

theorem eq_chain1' {C : SmallCat} (τ : CatChain C 1) {X Y : C.Obj} (m : C.Hom X Y)
    (h0 : τ.obj ⟨0, by omega⟩ = X) (h1 : τ.obj ⟨1, by omega⟩ = Y)
    (hm : HEq (τ.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) m) : τ = chain1 C X Y m := by
  subst h0; subst h1
  have := eq_of_heq hm
  subst this
  exact eq_chain1 τ

theorem ex_chain1 {C : SmallCat} (τ : CatChain C 1) {X Y : C.Obj}
    (h0 : τ.obj ⟨0, by omega⟩ = X) (h1 : τ.obj ⟨1, by omega⟩ = Y) :
    ∃ m, τ = chain1 C X Y m := by
  subst h0; subst h1
  exact ⟨_, eq_chain1 τ⟩

theorem chain1_inj {C : SmallCat} {X Y : C.Obj} {m m' : C.Hom X Y}
    (h : chain1 C X Y m = chain1 C X Y m') : m = m' :=
  eq_of_heq (mor_heq h ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))

def pt (C : SmallCat) (p : Nat) (X : C.Obj) : CatChain C p where
  obj := fun _ => X
  mor := fun _ _ _ => C.id X
  mor_id := fun _ => rfl
  mor_comp := fun _ _ _ _ _ => C.id_comp _

/-! minimality -/

theorem skel_of_min (G : SmallGrpd) (h : IsMinimalKan (nerve G)) : IsSkeletal G := by
  intro X Y f
  have := h 0 _ _ ⟨chain1 G.toCat X Y f, rfl, rfl⟩
  exact obj_eq this ⟨0, by omega⟩

theorem min_of_skel (G : SmallGrpd) (hG : IsSkeletal G) : IsMinimalKan (nerve G) := by
  intro n
  cases n with
  | zero =>
    rintro x y ⟨e, hx, hy⟩
    subst hx; subst hy
    apply chain0_ext
    exact hG _ _ (CatChain.mor e ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))
  | succ m =>
    rintro x y ⟨_, h, hx, hy, hf⟩
    have h0 := hf ⟨0, by omega⟩
    clear hf
    change CatChain G.toCat (m+1) at x y
    change CatChain G.toCat (m+2) at h
    have ho1 := obj_eq h0 ⟨m, by omega⟩
    have ho2 := obj_eq h0 ⟨m+1, by omega⟩
    have hm := mor_heq h0 ⟨m, by omega⟩ ⟨m+1, by omega⟩ (Nat.le_succ m)
    have c1 : codegen (⟨m, by omega⟩ : Fin (m+1)) ⟨m, by omega⟩ = ⟨m, by omega⟩ := by
      apply Fin.ext; simp [codegen]
    have c2 : codegen (⟨m, by omega⟩ : Fin (m+1)) ⟨m+1, by omega⟩ = ⟨m, by omega⟩ := by
      apply Fin.ext
      simp only [codegen]
      split <;> dsimp only <;> omega
    let F0 : CatChain G.toCat m := (nerve G).face ⟨0, by omega⟩ x
    have hobj : h.obj ⟨m+1, by omega⟩ = h.obj ⟨m+2, by omega⟩ := by
      have e1 : h.obj ⟨m+1, by omega⟩ = F0.obj (codegen ⟨m, by omega⟩ ⟨m, by omega⟩) := ho1
      have e2 : h.obj ⟨m+2, by omega⟩ = F0.obj (codegen ⟨m, by omega⟩ ⟨m+1, by omega⟩) := ho2
      rw [e1, e2, c1, c2]
    have hid : HEq (h.mor ⟨m+1, by omega⟩ ⟨m+2, by omega⟩ (Nat.le_succ _))
        (G.toCat.id (h.obj ⟨m+1, by omega⟩)) := by
      have e1 : h.obj ⟨m+1, by omega⟩ = F0.obj (codegen ⟨m, by omega⟩ ⟨m, by omega⟩) := ho1
      have hm' : HEq (h.mor ⟨m+1, by omega⟩ ⟨m+2, by omega⟩ (Nat.le_succ _))
        (F0.mor (codegen ⟨m, by omega⟩ ⟨m, by omega⟩) (codegen ⟨m, by omega⟩ ⟨m+1, by omega⟩)
          (Nat.le_of_eq (by rw [c1, c2]))) := hm
      exact hm'.trans ((mor_heq_id F0 (c1.trans c2.symm) _).trans (id_heq e1.symm))
    have key : ∀ (i : Fin (m+3)) (hi : i.val ≤ m+1),
        HEq (h.mor i ⟨m+1, by omega⟩ hi) (h.mor i ⟨m+2, by omega⟩ (Nat.le_succ_of_le hi)) := by
      intro i hi
      rw [← h.mor_comp i ⟨m+1, by omega⟩ ⟨m+2, by omega⟩ hi (Nat.le_succ _)]
      exact comp_heq _ hobj hid _
    have a1 : ∀ i : Fin (m+2), i.val ≤ m →
        coface (⟨m+1, by omega⟩ : Fin (m+3)) i = coface (⟨m+2, by omega⟩ : Fin (m+3)) i := by
      intro i hi
      apply Fin.ext
      simp only [coface]
      split <;> split <;> dsimp only <;> omega
    have a2 : coface (⟨m+1, by omega⟩ : Fin (m+3)) ⟨m+1, by omega⟩ = ⟨m+2, by omega⟩ := by
      apply Fin.ext; simp [coface]
    have a3 : coface (⟨m+2, by omega⟩ : Fin (m+3)) ⟨m+1, by omega⟩ = ⟨m+1, by omega⟩ := by
      apply Fin.ext; simp [coface]
    have mono : ∀ (k : Fin (m+3)) (i j : Fin (m+2)), i.val ≤ j.val →
        (coface k i).val ≤ (coface k j).val := by
      intro k i j h
      simp only [coface]
      split <;> split <;> dsimp only <;> omega
    have hx' : pull h (coface ⟨m+1, by omega⟩) (mono _) = x := hx
    have hy' : pull h (coface ⟨m+2, by omega⟩) (mono _) = y := hy
    rw [← hx', ← hy']
    apply chain_ext
    · intro i
      show h.obj _ = h.obj _
      by_cases hi : i.val ≤ m
      · rw [a1 i hi]
      · have : i = ⟨m+1, Nat.lt_succ_self (m+1)⟩ := Fin.ext (by dsimp only; omega)
        subst this
        rw [a2, a3]; exact hobj.symm
    · intro i j l
      show HEq (h.mor _ _ _) (h.mor _ _ _)
      by_cases hj : j.val ≤ m
      · exact mor_idx h (a1 i (by omega)) (a1 j hj) _ _
      · have : j = ⟨m+1, Nat.lt_succ_self (m+1)⟩ := Fin.ext (by dsimp only; omega)
        subst this
        by_cases hi : i.val ≤ m
        · have hc : (coface (⟨m+2, by omega⟩ : Fin (m+3)) i).val ≤ m+1 := by
            have := mono ⟨m+2, by omega⟩ i ⟨m+1, by omega⟩ l
            rw [a3] at this; exact this
          exact (mor_idx h (a1 i hi) a2 _ (Nat.le_succ_of_le hc)).trans
            ((key _ hc).symm.trans (mor_idx h rfl a3.symm _ _))
        · have : i = ⟨m+1, Nat.lt_succ_self (m+1)⟩ := Fin.ext (by dsimp only; omega)
          subst this
          refine (mor_heq_id h rfl _).trans ((id_heq ?_).trans (mor_heq_id h rfl _).symm)
          rw [a2, a3]; exact hobj.symm

/-! rigidity -/

def e2 {n : Nat} (i j : Fin (n+1)) : Fin 2 → Fin (n+1) := o1 i j

theorem e2_mono {n : Nat} (i j : Fin (n+1)) (h : i.val ≤ j.val) :
    ∀ a b : Fin 2, a.val ≤ b.val → (e2 i j a).val ≤ (e2 i j b).val := by
  intro a b hab
  match a, b, hab with
  | ⟨0, _⟩, ⟨0, _⟩, _ => exact Nat.le_refl _
  | ⟨0, _⟩, ⟨1, _⟩, _ => exact h
  | ⟨1, _⟩, ⟨0, _⟩, h => exact absurd h (by simp)
  | ⟨1, _⟩, ⟨1, _⟩, _ => exact Nat.le_refl _

def edge {C : SmallCat} {n : Nat} (σ : CatChain C n) (i j : Fin (n+1)) (h : i.val ≤ j.val) :
    CatChain C 1 := pull σ (e2 i j) (e2_mono i j h)

theorem edge_eq {C : SmallCat} {n : Nat} (σ : CatChain C n) (i j : Fin (n+1)) (h : i.val ≤ j.val) :
    edge σ i j h = chain1 C (σ.obj i) (σ.obj j) (σ.mor i j h) := eq_chain1 (edge σ i j h)

theorem edges_ext {C : SmallCat} {n : Nat} {σ τ : CatChain C n}
    (h : ∀ i j l, edge σ i j l = edge τ i j l) : σ = τ := by
  apply chain_ext
  · intro i
    exact obj_eq (h i i (Nat.le_refl _)) ⟨0, by omega⟩
  · intro i j l
    exact mor_heq (h i j l) ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)

theorem coface_mono {n : Nat} (k : Fin (n+2)) (i j : Fin (n+1)) (h : i.val ≤ j.val) :
    (coface k i).val ≤ (coface k j).val := by
  simp only [coface]
  split <;> split <;> dsimp only <;> omega

theorem coface_surj {n : Nat} (k i : Fin (n+2)) (h : k ≠ i) : ∃ i', coface k i' = i := by
  have h' : k.val ≠ i.val := fun e => h (Fin.ext e)
  by_cases hl : i.val < k.val
  · refine ⟨⟨i.val, by omega⟩, Fin.ext ?_⟩
    simp [coface, hl]
  · refine ⟨⟨i.val - 1, by omega⟩, Fin.ext ?_⟩
    simp only [coface]
    split <;> dsimp only at * <;> omega

theorem edge_nat {G H : SmallGrpd} (f : SSetMap (nerve G) (nerve H)) :
    ∀ (n : Nat) (σ : CatChain G.toCat n) (i j : Fin (n+1)) (h : i.val ≤ j.val),
      f.map 1 (edge σ i j h) = edge (C := H.toCat) (f.map n σ) i j h := by
  intro n
  induction n with
  | zero =>
    intro σ i j h
    have e : e2 i j = codegen (⟨0, by omega⟩ : Fin 1) := by
      funext a; apply Fin.ext; omega
    have cm : ∀ a b : Fin 2, a.val ≤ b.val →
        (codegen (⟨0, by omega⟩ : Fin 1) a).val ≤ (codegen (⟨0, by omega⟩ : Fin 1) b).val := by
      intro a b _; omega
    have h1 : edge σ i j h = (nerve G).degen ⟨0, by omega⟩ σ := pull_congr σ e _ cm
    have h2 : edge (C := H.toCat) (f.map 0 σ) i j h = (nerve H).degen ⟨0, by omega⟩ (f.map 0 σ) :=
      pull_congr (C := H.toCat) (f.map 0 σ) e _ cm
    rw [h1, h2]; exact f.map_degen _ _
  | succ n ih =>
    intro σ i j h
    by_cases hk : ∃ k : Fin (n+2), k ≠ i ∧ k ≠ j
    · obtain ⟨k, hi, hj⟩ := hk
      obtain ⟨i', hi'⟩ := coface_surj k i hi
      obtain ⟨j', hj'⟩ := coface_surj k j hj
      subst hi'; subst hj'
      have hij : i'.val ≤ j'.val := by
        by_cases q : i'.val ≤ j'.val
        · exact q
        · exfalso
          revert h
          simp only [coface]
          split <;> split <;> dsimp only <;> omega
      have e : e2 (coface k i') (coface k j') = fun a => coface k (e2 i' j' a) := by
        funext a
        match a with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
      have mm := fun a b hab => coface_mono k _ _ (e2_mono i' j' hij a b hab)
      have h1 : edge σ _ _ h = edge (C := G.toCat) ((nerve G).face k σ) i' j' hij :=
        pull_congr σ e _ mm
      have h2 : edge (C := H.toCat) (f.map (n+1) σ) _ _ h =
          edge (C := H.toCat) ((nerve H).face k (f.map (n+1) σ)) i' j' hij :=
        pull_congr (C := H.toCat) (f.map (n+1) σ) e _ mm
      exact (congrArg (f.map 1) h1).trans ((ih _ _ _ _).trans
        ((congrArg (fun t => edge (C := H.toCat) t i' j' hij) (f.map_face k σ)).trans h2.symm))
    · have hk' : ∀ k : Nat, k < n+2 → k = i.val ∨ k = j.val := by
        intro k hkn
        by_cases a : k = i.val
        · exact Or.inl a
        · by_cases b : k = j.val
          · exact Or.inr b
          · exact absurd ⟨⟨k, hkn⟩, fun e => a (congrArg Fin.val e), fun e => b (congrArg Fin.val e)⟩ hk
      have k0 := hk' 0 (by omega)
      have k1 := hk' 1 (by omega)
      have hn : n = 0 := by
        by_cases q : n = 0
        · exact q
        · have := hk' 2 (by omega); omega
      subst hn
      have e : e2 i j = fun a => a := by
        funext a
        match a with
        | ⟨0, _⟩ => apply Fin.ext; show i.val = 0; omega
        | ⟨1, _⟩ => apply Fin.ext; show j.val = 1; omega
      have h1 : edge σ i j h = σ := pull_congr σ e _ (fun _ _ h => h)
      have h2 : edge (C := H.toCat) (f.map 1 σ) i j h = f.map 1 σ :=
        pull_congr (C := H.toCat) (f.map 1 σ) e _ (fun _ _ h => h)
      exact (congrArg (f.map 1) h1).trans h2.symm

def o3 {T : Type} (X Y Z : T) : Fin 3 → T
  | ⟨0, _⟩ => X
  | ⟨1, _⟩ => Y
  | ⟨2, _⟩ => Z

def chain2 (C : SmallCat) {X Y Z : C.Obj} (m : C.Hom X Y) (m' : C.Hom Y Z) : CatChain C 2 where
  obj := o3 X Y Z
  mor := fun i j h => match i, j, h with
    | ⟨0, _⟩, ⟨0, _⟩, _ => C.id X
    | ⟨0, _⟩, ⟨1, _⟩, _ => m
    | ⟨0, _⟩, ⟨2, _⟩, _ => C.comp m' m
    | ⟨1, _⟩, ⟨0, _⟩, h => absurd h (by simp)
    | ⟨1, _⟩, ⟨1, _⟩, _ => C.id Y
    | ⟨1, _⟩, ⟨2, _⟩, _ => m'
    | ⟨2, _⟩, ⟨0, _⟩, h => absurd h (by simp)
    | ⟨2, _⟩, ⟨1, _⟩, h => absurd h (by simp)
    | ⟨2, _⟩, ⟨2, _⟩, _ => C.id Z
  mor_id := fun i => match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
  mor_comp := fun i j k hij hjk => match i, j, k, hij, hjk with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, _, _ => C.comp_id _
    | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, _, _ => C.comp_id _
    | ⟨0, _⟩, ⟨0, _⟩, ⟨2, _⟩, _, _ => C.comp_id _
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, _, _ => C.id_comp _
    | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩, _, _ => rfl
    | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩, _, _ => C.id_comp _
    | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, _, _ => C.comp_id _
    | ⟨1, _⟩, ⟨1, _⟩, ⟨2, _⟩, _, _ => C.comp_id _
    | ⟨1, _⟩, ⟨2, _⟩, ⟨2, _⟩, _, _ => C.id_comp _
    | ⟨2, _⟩, ⟨2, _⟩, ⟨2, _⟩, _, _ => C.id_comp _
    | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, h, _ => absurd h (by simp)
    | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, h, _ => absurd h (by simp)
    | ⟨1, _⟩, ⟨0, _⟩, ⟨2, _⟩, h, _ => absurd h (by simp)
    | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩, h, _ => absurd h (by simp)
    | ⟨2, _⟩, ⟨0, _⟩, ⟨1, _⟩, h, _ => absurd h (by simp)
    | ⟨2, _⟩, ⟨0, _⟩, ⟨2, _⟩, h, _ => absurd h (by simp)
    | ⟨2, _⟩, ⟨1, _⟩, ⟨0, _⟩, h, _ => absurd h (by simp)
    | ⟨2, _⟩, ⟨1, _⟩, ⟨1, _⟩, h, _ => absurd h (by simp)
    | ⟨2, _⟩, ⟨1, _⟩, ⟨2, _⟩, h, _ => absurd h (by simp)
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, _, h => absurd h (by simp)
    | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, _, h => absurd h (by simp)
    | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩, _, h => absurd h (by simp)
    | ⟨1, _⟩, ⟨2, _⟩, ⟨0, _⟩, _, h => absurd h (by simp)
    | ⟨2, _⟩, ⟨2, _⟩, ⟨0, _⟩, _, h => absurd h (by simp)
    | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩, _, h => absurd h (by simp)
    | ⟨1, _⟩, ⟨2, _⟩, ⟨1, _⟩, _, h => absurd h (by simp)
    | ⟨2, _⟩, ⟨2, _⟩, ⟨1, _⟩, _, h => absurd h (by simp)

theorem comp_edges {C : SmallCat} (U : CatChain C 2) {X Y Z : C.Obj} (g : C.Hom X Y)
    (g' : C.Hom Y Z)
    (h1 : edge U ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) = chain1 C X Y g)
    (h2 : edge U ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) = chain1 C Y Z g') :
    edge U ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp) = chain1 C X Z (C.comp g' g) := by
  have x0 : U.obj ⟨0, by omega⟩ = X := obj_eq h1 ⟨0, by omega⟩
  have x1 : U.obj ⟨1, by omega⟩ = Y := obj_eq h1 ⟨1, by omega⟩
  have x2 : U.obj ⟨2, by omega⟩ = Z := obj_eq h2 ⟨1, by omega⟩
  subst x0; subst x1; subst x2
  rw [edge_eq] at h1 h2 ⊢
  have a := chain1_inj h1
  have b := chain1_inj h2
  subst a; subst b
  rw [U.mor_comp]

theorem map_comp {G H : SmallGrpd} (f : SSetMap (nerve G) (nerve H))
    {X Y Z : G.Obj} {X' Y' Z' : H.Obj} (m : G.Hom X Y) (m' : G.Hom Y Z)
    (g : H.Hom X' Y') (g' : H.Hom Y' Z')
    (h1 : f.map 1 (chain1 G.toCat X Y m) = chain1 H.toCat X' Y' g)
    (h2 : f.map 1 (chain1 G.toCat Y Z m') = chain1 H.toCat Y' Z' g') :
    f.map 1 (chain1 G.toCat X Z (G.comp m' m)) = chain1 H.toCat X' Z' (H.comp g' g) := by
  have n1 := edge_nat f 2 (chain2 G.toCat m m') ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
  have n2 := edge_nat f 2 (chain2 G.toCat m m') ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp)
  have n3 := edge_nat f 2 (chain2 G.toCat m m') ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp)
  rw [edge_eq (chain2 G.toCat m m')] at n1 n2 n3
  have r := comp_edges (C := H.toCat) (f.map 2 (chain2 G.toCat m m')) g g'
    (n1.symm.trans h1) (n2.symm.trans h2)
  exact n3.trans r

theorem degen_pt {G : SmallGrpd} (X : G.Obj) :
    (nerve G).degen ⟨0, by omega⟩ (pt G.toCat 0 X) = chain1 G.toCat X X (G.id X) :=
  eq_chain1 (C := G.toCat) _

theorem rigid (G₁ G₂ : SmallGrpd) (f : SSetMap (nerve G₁) (nerve G₂))
    (hG₂ : IsSkeletal G₂)
    (hs : ∀ y : (nerve G₂).S 0, ∃ x : (nerve G₁).S 0, f.map 0 x = y)
    (hi : ∀ x₁ x₂ : (nerve G₁).S 0, f.map 0 x₁ = f.map 0 x₂ → x₁ = x₂)
    (hl : ∀ (x : (nerve G₁).S 0) (e₂ : (nerve G₂).S 1),
          (nerve G₂).face ⟨1, by omega⟩ e₂ = f.map 0 x →
          (nerve G₂).face ⟨0, by omega⟩ e₂ = f.map 0 x →
          ∃ e₁ : (nerve G₁).S 1,
            (nerve G₁).face ⟨1, by omega⟩ e₁ = x ∧
            (nerve G₁).face ⟨0, by omega⟩ e₁ = x ∧
            f.map 1 e₁ = e₂)
    (hj : ∀ (e₁ e₁' : (nerve G₁).S 1), f.map 1 e₁ = f.map 1 e₁' → e₁ = e₁') :
    IsSSetIso f := by
  have S1 : ∀ (X Y : G₁.Obj) (X' Y' : G₂.Obj) (g : G₂.Hom X' Y'),
      f.map 0 (pt G₁.toCat 0 X) = pt G₂.toCat 0 X' →
      f.map 0 (pt G₁.toCat 0 Y) = pt G₂.toCat 0 Y' →
      ∃ m : G₁.Hom X Y, f.map 1 (chain1 G₁.toCat X Y m) = chain1 G₂.toCat X' Y' g := by
    intro X Y X' Y' g hX hY
    have e := hG₂ _ _ g
    subst e
    have e' : X = Y := obj_eq (hi _ _ (hX.trans hY.symm)) ⟨0, by omega⟩
    subst e'
    obtain ⟨e, h1, h0, he⟩ := hl (pt G₁.toCat 0 X) (chain1 G₂.toCat X' X' g)
      (by rw [hX]; exact chain0_ext rfl) (by rw [hX]; exact chain0_ext rfl)
    obtain ⟨m, hm⟩ := ex_chain1 (C := G₁.toCat) e (X := X) (Y := X)
      (obj_eq h1 ⟨0, by omega⟩) (obj_eq h0 ⟨0, by omega⟩)
    exact ⟨m, by rw [← hm]; exact he⟩
  have inj : ∀ n (σ τ : (nerve G₁).S n), f.map n σ = f.map n τ → σ = τ := by
    intro n σ τ h
    apply edges_ext (C := G₁.toCat)
    intro i j l
    apply hj
    exact (edge_nat f n σ i j l).trans
      ((congrArg (fun t => edge (C := G₂.toCat) t i j l) h).trans (edge_nat f n τ i j l).symm)
  have surj : ∀ n (τ : (nerve G₂).S n), ∃ σ, f.map n σ = τ := by
    intro n τ
    change CatChain G₂.toCat n at τ
    have ha : ∀ i, ∃ X : G₁.Obj, f.map 0 (pt G₁.toCat 0 X) = pt G₂.toCat 0 (τ.obj i) := by
      intro i
      obtain ⟨x, hx⟩ := hs (pt G₂.toCat 0 (τ.obj i))
      refine ⟨CatChain.obj x ⟨0, by omega⟩, ?_⟩
      rw [← hx]
      exact congrArg _ (chain0_ext rfl)
    obtain ⟨a, ha⟩ := Classical.skolem.mp ha
    have hb := fun (i j : Fin (n+1)) (h : i.val ≤ j.val) =>
      S1 (a i) (a j) _ _ (τ.mor i j h) (ha i) (ha j)
    let b := fun i j h => Classical.choose (hb i j h)
    have hb' : ∀ i j h, f.map 1 (chain1 G₁.toCat _ _ (b i j h)) = chain1 G₂.toCat _ _ (τ.mor i j h) :=
      fun i j h => Classical.choose_spec (hb i j h)
    let σ : CatChain G₁.toCat n :=
      { obj := a
        mor := b
        mor_id := by
          intro i
          refine chain1_inj (C := G₁.toCat) (X := a i) (Y := a i) (hj _ _ ?_)
          have k1 := hb' i i (Nat.le_refl _)
          have k2 := congrArg (chain1 G₂.toCat (τ.obj i) (τ.obj i)) (τ.mor_id i)
          have k3 := f.map_degen ⟨0, by omega⟩ (pt G₁.toCat 0 (a i))
          have k4 := congrArg ((nerve G₂).degen ⟨0, by omega⟩) (ha i)
          have k5 := congrArg (f.map 1) (degen_pt (G := G₁) (a i))
          exact k1.trans (k2.trans ((degen_pt (G := G₂) (τ.obj i)).symm.trans
            (k4.symm.trans (k3.symm.trans k5))))
        mor_comp := by
          intro i j k hij hjk
          refine chain1_inj (C := G₁.toCat) (X := a i) (Y := a k) (hj _ _ ?_)
          have k1 := map_comp f _ _ _ _ (hb' i j hij) (hb' j k hjk)
          have k2 := congrArg (chain1 G₂.toCat (τ.obj i) (τ.obj k)) (τ.mor_comp i j k hij hjk)
          exact k1.trans (k2.trans (hb' i k (Nat.le_trans hij hjk)).symm) }
    refine ⟨σ, ?_⟩
    apply edges_ext (C := G₂.toCat)
    intro i j l
    rw [← edge_nat, edge_eq, edge_eq]
    exact hb' i j l
  have hg := fun n => Classical.skolem.mp (surj n)
  let g := fun n => Classical.choose (hg n)
  have hg' : ∀ n y, f.map n (g n y) = y := fun n => Classical.choose_spec (hg n)
  refine ⟨⟨g, ?_, ?_⟩, ?_, hg'⟩
  · intro n k x
    apply inj
    rw [hg', f.map_face, hg']
  · intro n k x
    apply inj
    rw [hg', f.map_degen, hg']
  · intro n x
    apply inj
    exact hg' _ _

/-! Rezk -/

theorem catIso_ext {C : SmallCat} {X Y : C.Obj} {a b : CatIso C X Y} (h : a.hom = b.hom) :
    a = b := by
  cases a with
  | mk f g p q =>
    cases b with
    | mk f' g' p' q' =>
      have h' : f = f' := h
      subst h'
      have : g = g' := by
        rw [← C.comp_id g, ← q', ← C.comp_assoc, p, C.id_comp]
      subst this
      rfl

theorem iso_heq {C : SmallCat} {p : Nat} {F G G' : CatChain C p} (h : G = G')
    (α : ChainIso C p F G) (β : ChainIso C p F G')
    (hc : ∀ i, HEq (α.comp i).hom (β.comp i).hom) : HEq α β := by
  subst h
  cases α with
  | mk a _ =>
    cases β with
    | mk b _ =>
      have : a = b := funext fun i => catIso_ext (eq_of_heq (hc i))
      subst this
      rfl

theorem lift (C : SmallCat) : HasPathLifting (matching1 (rezkNerve C)) := by
  intro e0 b hb
  obtain ⟨b1, b2⟩ := b
  change CatChain (ChainGrpd C 1).toCat 0 at e0
  change CatChain (ChainGrpd C 0).toCat 1 at b1 b2
  let F : CatChain C 1 := e0.obj ⟨0, by omega⟩
  have hb1 := congrArg Prod.fst hb
  have hb2 := congrArg Prod.snd hb
  obtain ⟨α, hα⟩ := ex_chain1 b1 (X := pull F (coface ⟨1, by omega⟩) (coface_mono _))
    (obj_eq hb1 ⟨0, by omega⟩) rfl
  obtain ⟨β, hβ⟩ := ex_chain1 b2 (X := pull F (coface ⟨0, by omega⟩) (coface_mono _))
    (obj_eq hb2 ⟨0, by omega⟩) rfl
  clear hb hb1 hb2
  generalize b1.obj ⟨1, by omega⟩ = A at α hα
  generalize b2.obj ⟨1, by omega⟩ = B at β hβ
  subst hα; subst hβ
  change CatChain C 0 at A B
  change ChainIso C 0 _ _ at α β
  let a : CatIso C (F.obj ⟨0, by omega⟩) (A.obj ⟨0, by omega⟩) := α.comp ⟨0, by omega⟩
  let c : CatIso C (F.obj ⟨1, by omega⟩) (B.obj ⟨0, by omega⟩) := β.comp ⟨0, by omega⟩
  let F' : CatChain C 1 := chain1 C (A.obj ⟨0, by omega⟩) (B.obj ⟨0, by omega⟩)
    (C.comp c.hom (C.comp (F.mor ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) a.inv))
  let θ : ChainIso C 1 F F' :=
    { comp := fun i => match i with
        | ⟨0, _⟩ => a
        | ⟨1, _⟩ => c
      nat := fun i j h => match i, j, h with
        | ⟨0, _⟩, ⟨0, _⟩, _ => by
          show C.comp a.hom (F.mor _ _ _) = C.comp (C.id _) a.hom
          rw [F.mor_id, C.comp_id, C.id_comp]
        | ⟨0, _⟩, ⟨1, _⟩, _ => by
          show C.comp c.hom (F.mor _ _ _) = C.comp (C.comp c.hom (C.comp _ a.inv)) a.hom
          rw [C.comp_assoc, C.comp_assoc, a.inv_hom, C.comp_id]
        | ⟨1, _⟩, ⟨0, _⟩, h => absurd h (by simp)
        | ⟨1, _⟩, ⟨1, _⟩, _ => by
          show C.comp c.hom (F.mor _ _ _) = C.comp (C.id _) c.hom
          rw [F.mor_id, C.comp_id, C.id_comp] }
  refine ⟨chain1 (ChainGrpd C 1).toCat F F' θ, chain0_ext rfl, ?_⟩
  have key : ∀ i : Fin 1, i = ⟨0, by omega⟩ := fun i => Fin.ext (by omega)
  apply Prod.ext
  · refine eq_chain1' (C := (ChainGrpd C 0).toCat) _ _ rfl (chain0_ext rfl) ?_
    refine iso_heq (C := C) (p := 0) (F := pull F (coface ⟨1, by omega⟩) (coface_mono _))
      (G := pull F' (coface ⟨1, by omega⟩) (coface_mono _)) (G' := A) (chain0_ext rfl)
      ⟨fun i => θ.comp (coface ⟨1, by omega⟩ i),
        fun i j h => θ.nat _ _ (coface_mono _ i j h)⟩ α ?_
    intro i
    have := key i
    subst this
    exact HEq.rfl
  · refine eq_chain1' (C := (ChainGrpd C 0).toCat) _ _ rfl (chain0_ext rfl) ?_
    refine iso_heq (C := C) (p := 0) (F := pull F (coface ⟨0, by omega⟩) (coface_mono _))
      (G := pull F' (coface ⟨0, by omega⟩) (coface_mono _)) (G' := B) (chain0_ext rfl)
      ⟨fun i => θ.comp (coface ⟨0, by omega⟩ i),
        fun i j h => θ.nat _ _ (coface_mono _ i j h)⟩ β ?_
    intro i
    have := key i
    subst this
    exact HEq.rfl

theorem contract {C : SmallCat} {p : Nat} (F : CatChain C p)
    (h : ∀ i : Fin (p+1), ∃ inv : C.Hom (F.obj i) (F.obj ⟨0, by omega⟩),
      C.comp inv (F.mor ⟨0, by omega⟩ i (Nat.zero_le _)) = C.id _ ∧
      C.comp (F.mor ⟨0, by omega⟩ i (Nat.zero_le _)) inv = C.id _) :
    Nonempty (ChainIso C p (pt C p (F.obj ⟨0, by omega⟩)) F) :=
  ⟨{ comp := fun i => ⟨F.mor ⟨0, by omega⟩ i (Nat.zero_le _), Classical.choose (h i),
        (Classical.choose_spec (h i)).1, (Classical.choose_spec (h i)).2⟩
     nat := fun i j l => by
        show C.comp _ (C.id _) = C.comp (F.mor i j l) _
        exact (C.comp_id _).trans (F.mor_comp _ _ _ _ _).symm }⟩

theorem obstr (M₀ M₁ : OMA.S_mo_307192.SSet) (d₀ d₁ : SSetMap M₁ M₀) (s₀ : SSetMap M₀ M₁)
    (h0 : ∀ n x, d₀.map n (s₀.map n x) = x)
    (h1 : ∀ n x, d₁.map n (s₀.map n x) = x)
    (hs : IsSSetIso s₀)
    (hl : ∃ (x : M₀.S 0) (γ : M₀.S 1),
          M₀.face ⟨1, by omega⟩ γ = x ∧
          M₀.face ⟨0, by omega⟩ γ = x ∧
          γ ≠ M₀.degen ⟨0, by omega⟩ x) :
    ¬ HasPathLifting (SSetMap.pair d₁ d₀) := by
  intro hp
  obtain ⟨x, γ, g1, _, hne⟩ := hl
  obtain ⟨t, _, ht⟩ := hs
  obtain ⟨e, _, he⟩ := hp (s₀.map 0 x) (γ, M₀.degen ⟨0, by omega⟩ x)
    (Prod.ext (g1.trans (h1 0 x).symm) ((M₀.face1_degen0 x).trans (h0 0 x).symm))
  have e1 : d₁.map 1 e = γ := congrArg Prod.fst he
  have e2 : d₀.map 1 e = M₀.degen ⟨0, by omega⟩ x := congrArg Prod.snd he
  rw [← ht 1 e] at e1 e2
  rw [h1] at e1
  rw [h0] at e2
  exact hne (e1.symm.trans e2)

theorem bz2_skel : IsSkeletal BZ2 := fun _ _ _ => rfl

theorem bz2_loop : ∃ (x : (nerve BZ2).S 0) (γ : (nerve BZ2).S 1),
          (nerve BZ2).face ⟨1, by omega⟩ γ = x ∧
          (nerve BZ2).face ⟨0, by omega⟩ γ = x ∧
          γ ≠ (nerve BZ2).degen ⟨0, by omega⟩ x := by
  refine ⟨pt BZ2.toCat 0 (), chain1 BZ2.toCat () () true, chain0_ext rfl, chain0_ext rfl, ?_⟩
  intro h
  have h' := h.trans (degen_pt (G := BZ2) ())
  have : (true : Bool) = false := chain1_inj h'
  exact absurd this (by decide)

theorem bz2_not : ¬ IsMinimalKan ((rezkNerve BZ2.toCat).level 1) := by
  intro h
  have hs := skel_of_min _ h
  obtain ⟨α⟩ := contract (chain1 BZ2.toCat () () true) (fun i =>
    ⟨BZ2.inv (X := ()) (Y := ())
        ((chain1 BZ2.toCat () () true).mor ⟨0, by omega⟩ i (Nat.zero_le _)),
      BZ2.inv_comp (X := ()) (Y := ()) _, BZ2.comp_inv (X := ()) (Y := ()) _⟩)
  have e := hs _ _ α
  have : (false : Bool) = true :=
    eq_of_heq (mor_heq e ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))
  exact absurd this (by decide)

def iota (G : SmallGrpd) (p : Nat) : SSetMap (nerve G) (nerve (ChainGrpd G.toCat p)) :=
  nerveMap (G := G) (H := ChainGrpd G.toCat p) (fun X => pt G.toCat p X)
    (fun f =>
      { comp := fun _ => ⟨f, G.inv f, G.inv_comp f, G.comp_inv f⟩
        nat := fun _ _ _ => (G.comp_id f).trans (G.id_comp f).symm })
    (fun _ => eq_of_heq (iso_heq rfl _ _ (fun _ => HEq.rfl)))
    (fun _ _ => eq_of_heq (iso_heq rfl _ _ (fun _ => HEq.rfl)))

def retr (G : SmallGrpd) (p : Nat) : SSetMap (nerve (ChainGrpd G.toCat p)) (nerve G) :=
  nerveMap (G := ChainGrpd G.toCat p) (H := G) (fun F => F.obj ⟨0, by omega⟩)
    (fun α => (α.comp ⟨0, by omega⟩).hom)
    (fun _ => rfl)
    (fun _ _ => rfl)

theorem disc_skel (C : SmallCat) (h : IsDiscreteGrpd (Core C)) (p : Nat) :
    IsSkeletal (ChainGrpd C p) := by
  intro F F' α
  change ChainIso C p F F' at α
  obtain ⟨hs, hd⟩ := h
  have ho : ∀ i, F.obj i = F'.obj i := fun i => hs _ _ (α.comp i)
  cases F with
  | mk o m a b =>
    cases F' with
    | mk o' m' a' b' =>
      have : o = o' := funext ho
      subst this
      apply chain_ext
      · intro i; rfl
      · intro i j l
        have n := α.nat i j l
        have hi : (α.comp i).hom = C.id (o i) := congrArg CatIso.hom (hd (o i) (α.comp i))
        have hj : (α.comp j).hom = C.id (o j) := congrArg CatIso.hom (hd (o j) (α.comp j))
        rw [hi, hj] at n
        exact heq_of_eq ((C.id_comp _).symm.trans (n.trans (C.comp_id _)))

theorem wa_disc : IsDiscreteGrpd (Core WalkingArrow) := by
  constructor
  · intro X Y f
    have h1 := f.hom.down
    have h2 := f.inv.down
    change Bool at X Y
    cases X <;> cases Y
    · rfl
    · cases h2 with
      | inl h => exact Bool.noConfusion h
      | inr h => exact Bool.noConfusion h
    · cases h1 with
      | inl h => exact Bool.noConfusion h
      | inr h => exact Bool.noConfusion h
    · rfl
  · intro X f
    exact catIso_ext rfl

end OMA.P307192

open OMA.S_mo_307192 OMA.P307192

theorem OMA.solution : type_of% @OMA.S_mo_307192.main := by
  refine ⟨⟨fun G => ⟨skel_of_min G, min_of_skel G⟩,
      fun G₁ G₂ f _ h2 a b c d => rigid G₁ G₂ f h2 a b c d⟩,
    fun C => ⟨lift C, ?_⟩,
    ⟨obstr, min_of_skel _ bz2_skel, bz2_not,
      fun M₁ d₀ d₁ s₀ a b c => obstr _ M₁ d₀ d₁ s₀ a b c bz2_loop⟩,
    fun G hG p => ⟨min_of_skel G hG, iota G p, retr G p, fun _ _ => rfl, ?_⟩,
    fun C hC => ⟨fun p => min_of_skel _ (disc_skel C hC p), lift C⟩,
    wa_disc, fun p => min_of_skel _ (disc_skel _ wa_disc p), lift _⟩
  · rintro σ ⟨inv, h1, h2⟩
    let F : CatChain C 1 := CatChain.obj σ ⟨0, by omega⟩
    obtain ⟨θ⟩ := contract F (fun i => match i with
      | ⟨0, _⟩ => ⟨C.id _, by rw [F.mor_id, C.id_comp], by rw [F.mor_id, C.id_comp]⟩
      | ⟨1, _⟩ => ⟨inv, h1, h2⟩)
    exact ⟨pt (ChainGrpd C 0).toCat 0 (pt C 0 (F.obj ⟨0, by omega⟩)),
      chain1 (ChainGrpd C 1).toCat _ _ θ, chain0_ext rfl, chain0_ext rfl⟩
  · intro x
    let F : CatChain G.toCat p := CatChain.obj x ⟨0, by omega⟩
    obtain ⟨θ⟩ := contract F (fun i => ⟨G.inv (F.mor _ i _), G.inv_comp _, G.comp_inv _⟩)
    exact ⟨chain1 (ChainGrpd G.toCat p).toCat _ _ θ, chain0_ext rfl, chain0_ext rfl⟩
