import OMAStatements.S_mo_279800
import Mathlib

-- Problem: mo-279800
-- Upstream: https://mathoverflow.net/questions/279800
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_279800
open OMA.S_mo_279800 OrderDual

variable {n : ℕ} {L : Type} [Lattice L]

lemma bounds (v : Fin n → L) (w : Fin n → Bool) (p c : L)
    (h : ∀ i, if w i then p ≤ v i else v i ≤ c) (t : LTerm n) :
    if t.eval w then p ≤ t.eval v else t.eval v ≤ c := by
  induction t with
  | var i => exact h i
  | sup s t hs ht =>
    cases a : s.eval w <;> cases b : t.eval w <;>
      simp [LTerm.eval, a, b] at hs ht ⊢ <;> first | constructor <;> order | order
  | inf s t hs ht =>
    cases a : s.eval w <;> cases b : t.eval w <;>
      simp [LTerm.eval, a, b] at hs ht ⊢ <;> first | constructor <;> order | order

lemma dualEval (v : Fin n → L) (t : LTerm n) :
    t.dual.eval v = ofDual (t.eval (toDual ∘ v)) := by
  induction t <;> simp [LTerm.eval, LTerm.dual, *]

lemma dualSat {e : LTerm n × LTerm n} (h : Satisfies Bool e) :
    Satisfies Bool (e.1.dual, e.2.dual) := by
  intro v
  have aux (t : LTerm n) : t.dual.eval v = !(t.eval (fun i => !(v i))) := by
    induction t <;> simp [LTerm.eval, LTerm.dual, *]
  simp only [aux, h (fun i => !(v i))]

variable [IsModularLattice L]

lemma joinMeet {p c x y : L} (hx : p ≤ x ∨ x ≤ c) (hy : p ≤ y ∨ y ≤ c)
    (lb : p ⊓ c ≤ y) :
    (x ⊔ p) ⊓ (y ⊔ p) = (x ⊓ y) ⊔ p := by
  rcases hx with hx | hx
  · rw [sup_eq_left.mpr hx, inf_comm, sup_comm y, sup_inf_assoc_of_le _ hx, sup_comm, inf_comm y]
  rcases hy with hy | hy
  · rw [sup_eq_left.mpr hy, sup_comm x, sup_inf_assoc_of_le _ hy, sup_comm]
  have h : (y ⊔ p) ⊓ c = y := by
    rw [sup_inf_assoc_of_le _ hy, sup_eq_left.mpr lb]
  rw [sup_comm x, sup_inf_assoc_of_le _ le_sup_right, sup_comm]
  congr 1
  calc
    x ⊓ (y ⊔ p) = x ⊓ ((y ⊔ p) ⊓ c) := by rw [← inf_assoc, inf_eq_left.mpr (inf_le_left.trans hx)]
    _ = _ := by rw [h]

lemma reduce {e : LTerm n × LTerm n} (he : Satisfies Bool e)
    (v : Fin n → L) (w : Fin n → Bool) (p c : L)
    (h : ∀ i, if w i then p ≤ v i else v i = c)
    (eq : e.1.eval (fun i => v i ⊔ p) = e.2.eval (fun i => v i ⊔ p)) :
    e.1.eval v = e.2.eval v := by
  have hb := bounds v w p c (by
    intro i
    specialize h i
    cases hi : w i <;> simp [hi] at h ⊢ <;> order)
  have lb (t : LTerm n) : p ⊓ c ≤ t.eval v := by
    induction t with
    | var i =>
      specialize h i
      simp only [LTerm.eval]
      split at h <;> order
    | sup s t hs ht => exact hs.trans le_sup_left
    | inf s t hs ht => exact le_inf hs ht
  have alt (t : LTerm n) : p ≤ t.eval v ∨ t.eval v ≤ c := by
    specialize hb t
    split at hb <;> tauto
  have proj (t : LTerm n) : t.eval (fun i => v i ⊔ p) = t.eval v ⊔ p := by
    induction t with
    | var i => rfl
    | sup s t hs ht => simp only [LTerm.eval, hs, ht]; order
    | inf s t hs ht =>
      simp only [LTerm.eval, hs, ht]
      exact joinMeet (alt s) (alt t) (lb t)
  rw [proj, proj] at eq
  have h₁ := hb e.1
  have h₂ := hb e.2
  rw [he w] at h₁
  split at h₁ <;> rename_i hw <;> simp only [hw, ↓reduceIte] at h₂
  · rwa [sup_eq_left.mpr h₁, sup_eq_left.mpr h₂] at eq
  · have recover (x : L) (a : x ≤ c) (b : p ⊓ c ≤ x) : (x ⊔ p) ⊓ c = x := by
      rw [sup_inf_assoc_of_le _ a, sup_eq_left.mpr b]
    exact (recover _ h₁ (lb _)).symm.trans ((congrArg (· ⊓ c) eq).trans (recover _ h₂ (lb _)))

def Holds (e : LTerm 3 × LTerm 3) (x y z : L) :=
  e.1.eval ![x,y,z] = e.2.eval ![x,y,z]

lemma normalize {e : LTerm 3 × LTerm 3} (he : Satisfies Bool e) (x y z : L)
    (k : ∀ a b c : L, a ⊓ b ≤ c → b ⊓ c ≤ a → a ⊓ c ≤ b →
      a ⊔ b = x ⊔ y → b ⊔ c = y ⊔ z → a ⊔ c = x ⊔ z → Holds e a b c) :
    Holds e x y z := by
  let a := x ⊔ (y ⊓ z)
  let b := y ⊔ (a ⊓ z)
  let c := z ⊔ (a ⊓ b)
  have step₁ : Holds e a y z → Holds e x y z := by
    intro h
    apply reduce he ![x,y,z] ![false,true,true] (y ⊓ z) x
    · intro i; fin_cases i <;> simp
    · have hv : (fun i => ![x,y,z] i ⊔ (y ⊓ z)) = ![a,y,z] := by
        funext i; fin_cases i <;> simp [a]
      rw [hv]; exact h
  have step₂ : Holds e a b z → Holds e a y z := by
    intro h
    apply reduce he ![a,y,z] ![true,false,true] (a ⊓ z) y
    · intro i; fin_cases i <;> simp
    · have hv : (fun i => ![a,y,z] i ⊔ (a ⊓ z)) = ![a,b,z] := by
        funext i; fin_cases i <;> simp [b]
      rw [hv]; exact h
  have step₃ : Holds e a b c → Holds e a b z := by
    intro h
    apply reduce he ![a,b,z] ![true,true,false] (a ⊓ b) z
    · intro i; fin_cases i <;> simp
    · have hv : (fun i => ![a,b,z] i ⊔ (a ⊓ b)) = ![a,b,c] := by
        funext i; fin_cases i <;> simp [c]
      rw [hv]; exact h
  have bz : b ⊓ z ≤ a := by
    unfold b
    rw [sup_comm, sup_inf_assoc_of_le _ inf_le_right]
    unfold a
    order
  apply step₁
  apply step₂
  apply step₃
  apply k a b c
  · exact le_sup_right
  · unfold c
    rw [inf_comm, sup_comm, sup_inf_assoc_of_le _ inf_le_right, inf_comm z]
    order
  · unfold c
    rw [inf_comm, sup_comm, sup_inf_assoc_of_le _ inf_le_left, inf_comm z]
    unfold b
    order
  all_goals simp only [c, b, a]; order

lemma mapEval {A B : Type} [Lattice A] [Lattice B] (f : A → B)
    (hs : ∀ a b, f (a ⊔ b) = f a ⊔ f b) (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (v : Fin n → A) (t : LTerm n) : f (t.eval v) = t.eval (f ∘ v) := by
  induction t <;> simp [LTerm.eval, *]

def diamondMap {A : Type} [Lattice A] (x y z : A) : DiamondM3 → A
  | .bot => x ⊓ y
  | .a => x
  | .b => y
  | .c => z
  | .top => x ⊔ y

lemma diamond {A : Type} [Lattice A] {e : LTerm 3 × LTerm 3} (he : Satisfies DiamondM3 e)
    (x y z : A) (m₁ : x ⊓ y = y ⊓ z) (m₂ : x ⊓ z = y ⊓ z)
    (u : z ≤ x ⊔ y) (v : x ≤ y ⊔ z) (w : y ≤ x ⊔ z) : Holds e x y z := by
  let f := diamondMap x y z
  have hs : ∀ aa bb, f (aa ⊔ bb) = f aa ⊔ f bb := by
    intro aa bb
    cases aa <;> cases bb
    · change (x ⊓ y) = (x ⊓ y) ⊔ (x ⊓ y); order
    · change x = (x ⊓ y) ⊔ x; order
    · change y = (x ⊓ y) ⊔ y; order
    · change z = (x ⊓ y) ⊔ z; order
    · change (x ⊔ y) = (x ⊓ y) ⊔ (x ⊔ y); order
    · change x = x ⊔ (x ⊓ y); order
    · change x = x ⊔ x; order
    · change (x ⊔ y) = x ⊔ y; order
    · change (x ⊔ y) = x ⊔ z; order
    · change (x ⊔ y) = x ⊔ (x ⊔ y); order
    · change y = y ⊔ (x ⊓ y); order
    · change (x ⊔ y) = y ⊔ x; order
    · change y = y ⊔ y; order
    · change (x ⊔ y) = y ⊔ z; order
    · change (x ⊔ y) = y ⊔ (x ⊔ y); order
    · change z = z ⊔ (x ⊓ y); order
    · change (x ⊔ y) = z ⊔ x; order
    · change (x ⊔ y) = z ⊔ y; order
    · change z = z ⊔ z; order
    · change (x ⊔ y) = z ⊔ (x ⊔ y); order
    · change (x ⊔ y) = (x ⊔ y) ⊔ (x ⊓ y); order
    · change (x ⊔ y) = (x ⊔ y) ⊔ x; order
    · change (x ⊔ y) = (x ⊔ y) ⊔ y; order
    · change (x ⊔ y) = (x ⊔ y) ⊔ z; order
    · change (x ⊔ y) = (x ⊔ y) ⊔ (x ⊔ y); order
  have hi : ∀ aa bb, f (aa ⊓ bb) = f aa ⊓ f bb := by
    intro aa bb
    cases aa <;> cases bb
    · change (x ⊓ y) = (x ⊓ y) ⊓ (x ⊓ y); order
    · change (x ⊓ y) = (x ⊓ y) ⊓ x; order
    · change (x ⊓ y) = (x ⊓ y) ⊓ y; order
    · change (x ⊓ y) = (x ⊓ y) ⊓ z; order
    · change (x ⊓ y) = (x ⊓ y) ⊓ (x ⊔ y); order
    · change (x ⊓ y) = x ⊓ (x ⊓ y); order
    · change x = x ⊓ x; order
    · change (x ⊓ y) = x ⊓ y; order
    · change (x ⊓ y) = x ⊓ z; order
    · change x = x ⊓ (x ⊔ y); order
    · change (x ⊓ y) = y ⊓ (x ⊓ y); order
    · change (x ⊓ y) = y ⊓ x; order
    · change y = y ⊓ y; order
    · change (x ⊓ y) = y ⊓ z; order
    · change y = y ⊓ (x ⊔ y); order
    · change (x ⊓ y) = z ⊓ (x ⊓ y); order
    · change (x ⊓ y) = z ⊓ x; order
    · change (x ⊓ y) = z ⊓ y; order
    · change z = z ⊓ z; order
    · change z = z ⊓ (x ⊔ y); order
    · change (x ⊓ y) = (x ⊔ y) ⊓ (x ⊓ y); order
    · change x = (x ⊔ y) ⊓ x; order
    · change y = (x ⊔ y) ⊓ y; order
    · change z = (x ⊔ y) ⊓ z; order
    · change (x ⊔ y) = (x ⊔ y) ⊓ (x ⊔ y); order
  let r : Fin 3 → DiamondM3 := ![.a,.b,.c]
  have h := congrArg f (he r)
  rw [mapEval f hs hi, mapEval f hs hi] at h
  have hv : f ∘ r = ![x,y,z] := by funext i; fin_cases i <;> rfl
  rw [hv] at h
  exact h

lemma three {e : LTerm 3 × LTerm 3} (hb : Satisfies Bool e) (hd : Satisfies DiamondM3 e) :
    ModEq e := by
  intro A _ _ r
  have hr : r = ![r 0,r 1,r 2] := by funext i; fin_cases i <;> rfl
  rw [hr]
  apply normalize hb
  intro x y z h₁ h₂ h₃ _ _ _
  let d := (e.1.dual, e.2.dual)
  have aux : Holds d (toDual x) (toDual y) (toDual z) := by
    apply normalize (dualSat hb)
    intro a b c u v w i j k
    have m₁ : a ⊔ b = b ⊔ c := by
      rw [i,j]
      change x ⊓ y = y ⊓ z
      order
    have m₂ : a ⊔ c = b ⊔ c := by
      rw [k,j]
      change x ⊓ z = y ⊓ z
      order
    unfold Holds
    simp only [dualEval]
    exact diamond hd (ofDual a) (ofDual b) (ofDual c) m₁ m₂ u v w
  unfold Holds d at aux
  simp only [dualEval] at aux
  exact aux

lemma separate {A : Type} [DistribLattice A] (r : Fin n → A) (s : Finset (Fin n))
    (x y : A) (h : ¬ x ≤ y) :
    ∃ a b, a ≤ x ∧ y ≤ b ∧ ¬ a ≤ b ∧ ∀ i ∈ s, a ≤ r i ∨ r i ≤ b := by
  induction s using Finset.induction_on generalizing x y with
  | empty => exact ⟨x,y,le_rfl,le_rfl,h,by simp⟩
  | @insert i s _ ih =>
    by_cases q : x ⊓ r i ≤ y
    · have h' : ¬ x ≤ y ⊔ r i := by
        intro hx
        apply h
        calc
          x = x ⊓ (y ⊔ r i) := (inf_eq_left.mpr hx).symm
          _ ≤ y := by rw [inf_sup_left]; order
      obtain ⟨a,b,ha,hb,hn,hc⟩ := ih x _ h'
      refine ⟨a,b,ha,le_sup_left.trans hb,hn,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Or.inr (le_sup_right.trans hb)
      exact hc j hj
    · obtain ⟨a,b,ha,hb,hn,hc⟩ := ih _ y q
      refine ⟨a,b,ha.trans inf_le_left,hb,hn,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Or.inl (ha.trans inf_le_right)
      exact hc j hj

lemma distLe {A : Type} [DistribLattice A] (r : Fin n → A) (s t : LTerm n)
    (h : ∀ w : Fin n → Bool, s.eval w = t.eval w) : s.eval r ≤ t.eval r := by
  classical
  by_contra hn
  obtain ⟨a,b,ha,hb,hab,hc⟩ := separate r Finset.univ _ _ hn
  let w := fun i => decide (a ≤ r i)
  have f := bounds r w a b (by
    intro i
    specialize hc i (Finset.mem_univ _)
    simp only [w, decide_eq_true_eq]
    split <;> tauto)
  have hs := f s
  have ht := f t
  rw [h w] at hs
  cases hw : t.eval w <;> simp [hw] at hs ht <;> order

lemma toDist {e : LTerm n × LTerm n} (h : FinModEq e) : DistEq e := by
  intro A _ r
  exact le_antisymm (distLe r _ _ (h Bool)) (distLe r _ _ fun w => (h Bool w).symm)

lemma two {A : Type} [Lattice A] (r : Fin 2 → A) (s t : LTerm 2)
    (h : ∀ w : Fin 2 → Bool, s.eval w = t.eval w) : s.eval r ≤ t.eval r := by
  have range' (u : LTerm 2) : r 0 ⊓ r 1 ≤ u.eval r ∧ u.eval r ≤ r 0 ⊔ r 1 := by
    induction u with
    | var i => fin_cases i <;> simp [LTerm.eval]
    | sup a b ha hb | inf a b ha hb =>
      simp only [LTerm.eval]
      constructor <;> order
  have f := bounds r ![true,false] (r 0) (r 1) (by intro i; fin_cases i <;> simp)
  have g := bounds r ![false,true] (r 1) (r 0) (by intro i; fin_cases i <;> simp)
  have fs := f s
  have gs := g s
  have ft := f t
  have gt := g t
  rw [h] at fs gs
  have hs := range' s
  have ht := range' t
  cases hf : t.eval ![true,false] <;> cases hg : t.eval ![false,true] <;>
    simp [hf,hg] at fs gs ft gt <;> order

lemma twoLat {e : LTerm 2 × LTerm 2} (h : Satisfies Bool e) : LatEq e := by
  intro A _ r
  exact le_antisymm (two r _ _ h) (two r _ _ fun w => (h w).symm)
inductive Pentagon : Type
  | bot
  | a
  | b
  | c
  | top
  deriving DecidableEq

instance : Lattice Pentagon where
  le x y := x = .bot ∨ y = .top ∨ x = y ∨ x = .a ∧ y = .b
  le_refl x := Or.inr (Or.inr (Or.inl rfl))
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp_all
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> simp_all
  sup x y :=
    match x, y with
    | .bot, y => y
    | x, .bot => x
    | .a, .a => .a
    | .a, .b | .b, .a => .b
    | .b, .b => .b
    | .c, .c => .c
    | _, _ => .top
  le_sup_left x y := by cases x <;> cases y <;> simp
  le_sup_right x y := by cases x <;> cases y <;> simp
  sup_le x y z hxz hyz := by cases x <;> cases y <;> cases z <;> simp_all
  inf x y :=
    match x, y with
    | .top, y => y
    | x, .top => x
    | .a, .a => .a
    | .a, .b | .b, .a => .a
    | .b, .b => .b
    | .c, .c => .c
    | _, _ => .bot
  inf_le_left x y := by cases x <;> cases y <;> simp
  inf_le_right x y := by cases x <;> cases y <;> simp
  le_inf x y z hxy hxz := by cases x <;> cases y <;> cases z <;> simp_all

omit [IsModularLattice L] in
lemma substEval {m : ℕ} (σ : Fin n → LTerm m) (r : Fin m → L) (t : LTerm n) :
    (t.subst σ).eval r = t.eval (fun i => (σ i).eval r) := by
  induction t <;> simp [LTerm.eval, LTerm.subst, *]

lemma homEval {A B : Type} [Lattice A] [Lattice B] (f : LatticeHom A B)
    (r : Fin n → A) (t : LTerm n) : f (t.eval r) = t.eval (f ∘ r) :=
  mapEval f (map_sup f) (map_inf f) r t

end OMA.Aux_mo_279800

open OMA.S_mo_279800 OMA.Aux_mo_279800 in
theorem OMA.solution : type_of% @OMA.S_mo_279800.main := by
  have lm {n : ℕ} {e : LTerm n × LTerm n} (h : LatEq e) : ModEq e :=
    fun A _ _ => h A
  have mf {n : ℕ} {e : LTerm n × LTerm n} (h : ModEq e) : FinModEq e :=
    fun A _ _ _ => h A
  refine ⟨⟨fun _ h => lm h, fun _ h => mf h, fun _ h => toDist h, ?_, ?_⟩,
    ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro n e h A _ _ _ r
    simp only [dualEval, h Aᵒᵈ (OrderDual.toDual ∘ r)]
  · intro n m e σ h A _ _ _ r
    simp only [substEval, h A (fun i => (σ i).eval r)]
  · intro n e h ι F _ _ _ Q _ f hf S _ g hg r
    choose v hv using fun i => hf (g (r i))
    have ev (i : ι) (t : LTerm n) : t.eval v i = t.eval (fun j => v j i) :=
      mapEval (fun x : ∀ j, F j => x i) (fun _ _ => rfl) (fun _ _ => rfl) v t
    have eq : e.1.eval v = e.2.eval v := by
      funext i
      rw [ev, ev]
      exact h (F i) _
    have hq := congrArg f eq
    have hr : f ∘ v = g ∘ r := funext hv
    rw [homEval, homEval, hr] at hq
    apply hg
    rwa [homEval, homEval]
  · intro A _ _ r
    exact IsModularLattice.inf_sup_inf_assoc
  · intro h
    have bad : Pentagon.a = Pentagon.b := h Pentagon ![.a,.c,.b]
    cases bad
  · intro A _ r
    exact inf_sup_left (r 0) (r 1) (r 2)
  · intro h
    have bad : DiamondM3.a = DiamondM3.bot := h DiamondM3 ![.a,.b,.c]
    cases bad
  · intro e
    exact ⟨⟨fun h => three (h Bool) (h DiamondM3), mf⟩,
      ⟨fun h => ⟨h Bool,h DiamondM3⟩, fun h => three h.1 h.2⟩⟩
  · intro e
    exact ⟨⟨lm, fun h => twoLat (h Bool)⟩, ⟨mf, fun h => lm (twoLat (h Bool))⟩,
      ⟨toDist, fun h => mf (lm (twoLat (h Bool)))⟩,
      ⟨fun h => h Bool, fun h => toDist (mf (lm (twoLat h)))⟩⟩
