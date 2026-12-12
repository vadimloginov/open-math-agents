import OMAStatements.S_mo_312870
import Mathlib

-- Problem: mo-312870
-- Upstream: https://mathoverflow.net/questions/312870
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.S_mo_312870.H

universe u v

theorem eq_zero_of_add_selfA {Obj : Type u} (C : AddCat.{u, v} Obj) {X Y : Obj}
    (f : C.Hom X Y) (h : C.add f f = f) : f = C.zero X Y := by
  have h2 := congrArg (C.add (C.neg f)) h
  rw [← C.add_assoc, C.add_left_neg, C.zero_add] at h2
  exact h2

theorem comp_zeroA {Obj : Type u} (C : AddCat.{u, v} Obj) {X Y Z : Obj} (g : C.Hom Y Z) :
    C.comp g (C.zero X Y) = C.zero X Z := by
  apply eq_zero_of_add_selfA
  rw [← C.comp_add, C.zero_add]

theorem zero_compA {Obj : Type u} (C : AddCat.{u, v} Obj) {X Y Z : Obj} (f : C.Hom X Y) :
    C.comp (C.zero Y Z) f = C.zero X Z := by
  apply eq_zero_of_add_selfA
  rw [← C.add_comp, C.zero_add]

theorem eq_zero_of_isZero {Obj : Type u} (C : AddCat.{u, v} Obj) {X Y : Obj}
    (hX : C.id X = C.zero X X) (f : C.Hom X Y) : f = C.zero X Y := by
  rw [← C.comp_id f, hX, comp_zeroA]

theorem add_zeroA {Obj : Type u} (C : AddCat.{u, v} Obj) {X Y : Obj} (f : C.Hom X Y) :
    C.add f (C.zero X Y) = f := by
  rw [C.add_comm, C.zero_add]

theorem add_negA {Obj : Type u} (C : AddCat.{u, v} Obj) {X Y : Obj} (f : C.Hom X Y) :
    C.add f (C.neg f) = C.zero X Y := by
  rw [C.add_comm, C.add_left_neg]

theorem neg_uniqueA {Obj : Type u} (C : AddCat.{u, v} Obj) {X Y : Obj} (a b : C.Hom X Y)
    (h : C.add a b = C.zero X Y) : a = C.neg b := by
  have h2 : C.add (C.add a b) (C.neg b) = C.add (C.zero X Y) (C.neg b) := by rw [h]
  rw [C.add_assoc, add_negA, add_zeroA, C.zero_add] at h2
  exact h2

theorem neg_addA {Obj : Type u} (C : AddCat.{u, v} Obj) {X Y : Obj} (x y : C.Hom X Y) :
    C.neg (C.add x y) = C.add (C.neg x) (C.neg y) := by
  symm
  apply neg_uniqueA
  rw [C.add_assoc, C.add_comm x y, ← C.add_assoc (C.neg y), C.add_left_neg, C.zero_add,
    C.add_left_neg]

theorem neg_subA {Obj : Type u} (C : AddCat.{u, v} Obj) {X Y : Obj} (f g : C.Hom X Y) :
    C.neg (C.add f (C.neg g)) = C.add g (C.neg f) := by
  symm
  apply neg_uniqueA
  rw [C.add_assoc, ← C.add_assoc (C.neg f), C.add_left_neg, C.zero_add, add_negA]

theorem comp_negA {Obj : Type u} (C : AddCat.{u, v} Obj) {X Y Z : Obj} (g : C.Hom Y Z)
    (f : C.Hom X Y) : C.comp g (C.neg f) = C.neg (C.comp g f) := by
  apply neg_uniqueA
  rw [← C.comp_add, C.add_left_neg, comp_zeroA]

theorem neg_compA {Obj : Type u} (C : AddCat.{u, v} Obj) {X Y Z : Obj} (g : C.Hom Y Z)
    (f : C.Hom X Y) : C.comp (C.neg g) f = C.neg (C.comp g f) := by
  apply neg_uniqueA
  rw [← C.add_comp, C.add_left_neg, zero_compA]

theorem add4A {Obj : Type u} (C : AddCat.{u, v} Obj) {X Y : Obj} (a b c d : C.Hom X Y) :
    C.add (C.add a b) (C.add c d) = C.add (C.add a c) (C.add b d) := by
  rw [C.add_assoc, C.add_assoc, ← C.add_assoc b, C.add_comm b c, C.add_assoc]

theorem htpy_refl {Obj : Type u} (C : AddCat.{u, v} Obj) {X Y : ChainCx C}
    (f : ChainMap C X Y) : ChainHtpy C f f := by
  refine ⟨fun n => C.zero _ _, fun n => ?_⟩
  show C.add (f.map (n + 1)) (C.neg (f.map (n + 1))) =
    C.add (C.comp (Y.d n) (C.zero _ _)) (C.comp (C.zero _ _) (X.d (n + 1)))
  rw [add_negA, comp_zeroA, zero_compA, C.zero_add]

theorem htpy_symm {Obj : Type u} (C : AddCat.{u, v} Obj) {X Y : ChainCx C}
    {f g : ChainMap C X Y} (H : ChainHtpy C f g) : ChainHtpy C g f := by
  obtain ⟨h, hh⟩ := H
  refine ⟨fun n => C.neg (h n), fun n => ?_⟩
  show C.add (g.map (n + 1)) (C.neg (f.map (n + 1))) =
    C.add (C.comp (Y.d n) (C.neg (h n))) (C.comp (C.neg (h (n + 1))) (X.d (n + 1)))
  rw [comp_negA, neg_compA, ← neg_addA, ← hh n, neg_subA]

theorem htpy_trans {Obj : Type u} (C : AddCat.{u, v} Obj) {X Y : ChainCx C}
    {f g k : ChainMap C X Y} (H1 : ChainHtpy C f g) (H2 : ChainHtpy C g k) :
    ChainHtpy C f k := by
  obtain ⟨h, hh⟩ := H1
  obtain ⟨h', hh'⟩ := H2
  refine ⟨fun n => C.add (h n) (h' n), fun n => ?_⟩
  show C.add (f.map (n + 1)) (C.neg (k.map (n + 1))) =
    C.add (C.comp (Y.d n) (C.add (h n) (h' n)))
      (C.comp (C.add (h (n + 1)) (h' (n + 1))) (X.d (n + 1)))
  have e : C.add (f.map (n + 1)) (C.neg (k.map (n + 1))) =
      C.add (C.add (f.map (n + 1)) (C.neg (g.map (n + 1))))
        (C.add (g.map (n + 1)) (C.neg (k.map (n + 1)))) := by
    rw [C.add_assoc, ← C.add_assoc (C.neg (g.map (n + 1))), C.add_left_neg, C.zero_add]
  rw [e, hh n, hh' n, C.comp_add, C.add_comp, add4A]

theorem htpy_of_eq {Obj : Type u} (C : AddCat.{u, v} Obj) {X Y : ChainCx C}
    (f g : ChainMap C X Y) (h : kHomMk C f = kHomMk C g) : ChainHtpy C f g := by
  have e : ChainHtpy C f f = ChainHtpy C f g :=
    congrArg (Quot.lift (fun g' => ChainHtpy C f g')
      (fun g1 g2 (h12 : ChainHtpy C g1 g2) => propext ⟨fun h1 => htpy_trans C h1 h12,
        fun h2 => htpy_trans C h2 (htpy_symm C h12)⟩)) h
  exact e.mp (htpy_refl C f)

theorem chainMap_ext {Obj : Type u} (C : AddCat.{u, v} Obj) {X Y : ChainCx C}
    (f g : ChainMap C X Y) (h : ∀ n, f.map n = g.map n) : f = g := by
  cases f
  cases g
  congr 1
  funext n
  exact h n

theorem fin_bound (I : DirPoset.{v}) (P : Int → I.Idx → Prop)
    (mono : ∀ n i j, I.le i j → P n i → P n j) (a b : Int) (i0 : I.Idx)
    (hout : ∀ n, (n < a ∨ b < n) → ∀ i, I.le i0 i → P n i)
    (hin : ∀ n, a ≤ n → n ≤ b → ∃ i, I.le i0 i ∧ P n i) :
    ∃ l, I.le i0 l ∧ ∀ n, P n l := by
  have key : ∀ k : Nat, ∃ l, I.le i0 l ∧ ∀ n, n < a + k → P n l := by
    intro k
    induction k with
    | zero => exact ⟨i0, I.refl i0, fun n hn => hout n (Or.inl (by omega)) i0 (I.refl i0)⟩
    | succ k ih =>
      obtain ⟨l, hl, hP⟩ := ih
      by_cases hk : a + k ≤ b
      · obtain ⟨i, hi, hPi⟩ := hin (a + k) (by omega) hk
        obtain ⟨m, hlm, him⟩ := I.directed l i
        refine ⟨m, I.trans hl hlm, fun n hn => ?_⟩
        by_cases hn' : n < a + k
        · exact mono n l m hlm (hP n hn')
        · have hnk : n = a + k := by omega
          subst hnk
          exact mono _ i m him hPi
      · refine ⟨l, hl, fun n hn => ?_⟩
        by_cases hn' : n < a + k
        · exact hP n hn'
        · exact hout n (Or.inr (by omega)) l hl
  obtain ⟨l, hl, hP⟩ := key (b - a + 1).toNat
  refine ⟨l, hl, fun n => ?_⟩
  by_cases h : n < a + (b - a + 1).toNat
  · exact hP n h
  · exact hout n (Or.inr (by omega)) l hl

theorem surj_core {Obj : Type u} (D : AddCat.{u, v} Obj) (I : DirPoset.{v}) (X : ChainCx D)
    (F : ChainDirSys D I) (c : ChainCocone D F)
    (hcomp : ∀ n m : Int, IsCompactAt D (X.obj n) (c.deg m)) (τ σ : Int → Int) (a b : Int)
    (hz : ∀ n, (n < a ∨ b < n) → D.id (X.obj (τ n)) = D.zero (X.obj (τ n)) (X.obj (τ n)))
    (i0 : I.Idx) (f : ∀ n, D.Hom (X.obj (τ n)) (c.pt.obj (σ n))) :
    ∃ l, I.le i0 l ∧ ∀ n, ∃ g : D.Hom (X.obj (τ n)) ((F.obj l).obj (σ n)),
      D.comp ((c.ι l).map (σ n)) g = f n := by
  exact fin_bound I (fun n l => ∃ g : D.Hom (X.obj (τ n)) ((F.obj l).obj (σ n)),
      D.comp ((c.ι l).map (σ n)) g = f n)
    (fun n i j hij ⟨g, hg⟩ => ⟨D.comp ((F.map hij).map (σ n)) g, by
      rw [← D.comp_assoc, c.comm hij (σ n), hg]⟩)
    a b i0
    (fun n hn i _ => ⟨D.zero _ _, by rw [comp_zeroA, eq_zero_of_isZero D (hz n hn) (f n)]⟩)
    (fun n _ _ => by
      obtain ⟨i, g0, hg0⟩ := (hcomp (τ n) (σ n)).1 (f n)
      obtain ⟨g, hg⟩ : ∃ g : D.Hom (X.obj (τ n)) ((F.obj i).obj (σ n)),
          D.comp ((c.ι i).map (σ n)) g = f n := ⟨g0, hg0⟩
      obtain ⟨m, h1, h2⟩ := I.directed i0 i
      refine ⟨m, h1, D.comp ((F.map h2).map (σ n)) g, ?_⟩
      rw [← D.comp_assoc, c.comm h2 (σ n)]
      exact hg)

theorem inj_core {Obj : Type u} (D : AddCat.{u, v} Obj) (I : DirPoset.{v}) (X : ChainCx D)
    (F : ChainDirSys D I) (c : ChainCocone D F)
    (hcomp : ∀ n m : Int, IsCompactAt D (X.obj n) (c.deg m)) (τ σ : Int → Int) (a b : Int)
    (hz : ∀ n, (n < a ∨ b < n) → D.id (X.obj (τ n)) = D.zero (X.obj (τ n)) (X.obj (τ n)))
    (i1 i2 : I.Idx) (u : ∀ n, D.Hom (X.obj (τ n)) ((F.obj i1).obj (σ n)))
    (w : ∀ n, D.Hom (X.obj (τ n)) ((F.obj i2).obj (σ n)))
    (huw : ∀ n, D.comp ((c.ι i1).map (σ n)) (u n) = D.comp ((c.ι i2).map (σ n)) (w n)) :
    ∃ (l : I.Idx) (h1 : I.le i1 l) (h2 : I.le i2 l),
      ∀ n, D.comp ((F.map h1).map (σ n)) (u n) = D.comp ((F.map h2).map (σ n)) (w n) := by
  obtain ⟨k0, hk1, hk2⟩ := I.directed i1 i2
  obtain ⟨l, hl, hP⟩ := fin_bound I
    (fun n l => ∃ h : I.le k0 l, D.comp ((F.map (I.trans hk1 h)).map (σ n)) (u n) =
      D.comp ((F.map (I.trans hk2 h)).map (σ n)) (w n))
    (fun n i j hij ⟨h, e⟩ => ⟨I.trans h hij, by
      rw [F.map_trans (I.trans hk1 h) hij, F.map_trans (I.trans hk2 h) hij, D.comp_assoc,
        D.comp_assoc, e]⟩)
    a b k0
    (fun n hn i hi => ⟨hi, by
      simp only [eq_zero_of_isZero D (hz n hn) (u n), eq_zero_of_isZero D (hz n hn) (w n),
        comp_zeroA]⟩)
    (fun n _ _ => by
      have e1 : D.comp ((c.ι k0).map (σ n)) (D.comp ((F.map hk1).map (σ n)) (u n)) =
          D.comp ((c.ι k0).map (σ n)) (D.comp ((F.map hk2).map (σ n)) (w n)) := by
        rw [← D.comp_assoc, ← D.comp_assoc, c.comm hk1 (σ n), c.comm hk2 (σ n)]
        exact huw n
      obtain ⟨j, hj, e2⟩ := (hcomp (τ n) (σ n)).2 k0 _ _ e1
      refine ⟨j, hj, hj, ?_⟩
      rw [F.map_trans hk1 hj, F.map_trans hk2 hj, D.comp_assoc, D.comp_assoc]
      exact e2)
  refine ⟨l, I.trans hk1 hl, I.trans hk2 hl, fun n => ?_⟩
  obtain ⟨h, e⟩ := hP n
  exact e

theorem chain_surj {Obj : Type u} (D : AddCat.{u, v} Obj) (I : DirPoset.{v}) (X : ChainCx D)
    (a b : Int) (hb : IsBounded D X a b) (F : ChainDirSys D I) (c : ChainCocone D F)
    (hcomp : ∀ n m : Int, IsCompactAt D (X.obj n) (c.deg m)) (f : ChainMap D X c.pt) :
    ∃ (j : I.Idx) (G : ChainMap D X (F.obj j)), chainMapComp D (c.ι j) G = f := by
  obtain ⟨i0⟩ := I.nonempty
  obtain ⟨l, -, hl⟩ := surj_core D I X F c hcomp (fun n => n) (fun n => n) a b hb i0 f.map
  obtain ⟨g, hg⟩ : ∃ g : ∀ n, D.Hom (X.obj n) ((F.obj l).obj n),
      ∀ n, D.comp ((c.ι l).map n) (g n) = f.map n :=
    ⟨fun n => Classical.choose (hl n), fun n => Classical.choose_spec (hl n)⟩
  have e : ∀ n, D.comp ((c.ι l).map (n + 1)) (D.comp ((F.obj l).d n) (g n)) =
      D.comp ((c.ι l).map (n + 1)) (D.comp (g (n + 1)) (X.d n)) := by
    intro n
    rw [← D.comp_assoc ((c.ι l).map (n + 1)) ((F.obj l).d n), ← (c.ι l).comm n, D.comp_assoc,
      hg n, f.comm n, ← D.comp_assoc, hg (n + 1)]
  obtain ⟨j, hlj, hP⟩ := fin_bound I
    (fun n j => ∃ h : I.le l j, D.comp ((F.map h).map (n + 1)) (D.comp ((F.obj l).d n) (g n)) =
      D.comp ((F.map h).map (n + 1)) (D.comp (g (n + 1)) (X.d n)))
    (fun n i j hij ⟨h, E⟩ => ⟨I.trans h hij, by
      rw [F.map_trans h hij, D.comp_assoc, D.comp_assoc, E]⟩)
    a b l
    (fun n hn i hi => ⟨hi, by
      simp only [eq_zero_of_isZero D (hb n hn) (g n), eq_zero_of_isZero D (hb n hn) (X.d n),
        comp_zeroA]⟩)
    (fun n _ _ => by
      obtain ⟨j, hj, E⟩ := (hcomp n (n + 1)).2 l _ _ (e n)
      exact ⟨j, hj, hj, E⟩)
  refine ⟨j, ⟨fun n => D.comp ((F.map hlj).map n) (g n), fun n => ?_⟩, ?_⟩
  · obtain ⟨h, E⟩ := hP n
    show D.comp ((F.obj j).d n) (D.comp ((F.map hlj).map n) (g n)) =
      D.comp (D.comp ((F.map hlj).map (n + 1)) (g (n + 1))) (X.d n)
    rw [← D.comp_assoc, (F.map hlj).comm n, D.comp_assoc, D.comp_assoc]
    exact E
  · apply chainMap_ext
    intro n
    show D.comp ((c.ι j).map n) (D.comp ((F.map hlj).map n) (g n)) = f.map n
    rw [← D.comp_assoc, c.comm hlj n, hg n]

theorem part1 {Obj : Type u} (D : AddCat.{u, v} Obj) (I : DirPoset.{v}) (X : ChainCx D)
    (a b : Int) (hb : IsBounded D X a b) (F : ChainDirSys D I) (c : ChainCocone D F)
    (hcomp : ∀ n m : Int, IsCompactAt D (X.obj n) (c.deg m)) :
    (∀ k : Int,
        (∀ f : DgHom D X c.pt k, ∃ α : ColimDgHom D X F k, colimDgComp D X c k α = f) ∧
        (∀ α β : ColimDgHom D X F k, colimDgComp D X c k α = colimDgComp D X c k β → α = β)) ∧
      ((∀ f : ChainMap D X c.pt, ∃ α : ColimChHom D X F, colimChComp D X c α = f) ∧
       (∀ α β : ColimChHom D X F, colimChComp D X c α = colimChComp D X c β → α = β)) ∧
      ((∀ φ : KHom D X c.pt, ∃ α : ColimKHom D X F, colimKComp D X c α = φ) ∧
       (∀ α β : ColimKHom D X F, colimKComp D X c α = colimKComp D X c β → α = β)) := by
  obtain ⟨i0⟩ := I.nonempty
  refine ⟨fun k => ⟨fun f => ?_, fun α β hαβ => ?_⟩, ⟨fun f => ?_, fun α β hαβ => ?_⟩,
    ⟨fun φ => ?_, fun α β hαβ => ?_⟩⟩
  · obtain ⟨l, -, hl⟩ := surj_core D I X F c hcomp (fun n => n) (fun n => n + k) a b hb i0 f
    exact ⟨Quot.mk _ ⟨l, fun n => Classical.choose (hl n)⟩,
      funext fun n => Classical.choose_spec (hl n)⟩
  · obtain ⟨p, rfl⟩ := Quot.exists_rep α
    obtain ⟨q, rfl⟩ := Quot.exists_rep β
    obtain ⟨l, h1, h2, e⟩ := inj_core D I X F c hcomp (fun n => n) (fun n => n + k) a b hb
      p.1 q.1 p.2 q.2 (fun n => congrFun hαβ n)
    exact Quot.sound ⟨l, h1, h2, e⟩
  · obtain ⟨j, G, hG⟩ := chain_surj D I X a b hb F c hcomp f
    exact ⟨Quot.mk _ ⟨j, G⟩, hG⟩
  · obtain ⟨p, rfl⟩ := Quot.exists_rep α
    obtain ⟨q, rfl⟩ := Quot.exists_rep β
    have huw : ∀ n, D.comp ((c.ι p.1).map n) (p.2.map n) = D.comp ((c.ι q.1).map n) (q.2.map n) :=
      fun n => congrArg (fun φ => ChainMap.map φ n) hαβ
    obtain ⟨l, h1, h2, e⟩ := inj_core D I X F c hcomp (fun n => n) (fun n => n) a b hb
      p.1 q.1 p.2.map q.2.map huw
    exact Quot.sound ⟨l, h1, h2, e⟩
  · obtain ⟨f, rfl⟩ := Quot.exists_rep φ
    obtain ⟨j, G, hG⟩ := chain_surj D I X a b hb F c hcomp f
    exact ⟨Quot.mk _ ⟨j, G⟩, congrArg (kHomMk D) hG⟩
  · obtain ⟨p, rfl⟩ := Quot.exists_rep α
    obtain ⟨q, rfl⟩ := Quot.exists_rep β
    obtain ⟨h, hh⟩ := htpy_of_eq D (chainMapComp D (c.ι p.1) p.2)
      (chainMapComp D (c.ι q.1) q.2) hαβ
    obtain ⟨k0, hk1, hk2⟩ := I.directed p.1 q.1
    obtain ⟨l, hk0l, hl⟩ := surj_core D I X F c hcomp (fun n => n + 1) (fun n => n)
      (a - 1) (b - 1) (fun n hn => hb (n + 1) (by omega)) k0 h
    obtain ⟨H, hH⟩ : ∃ H : ∀ n, D.Hom (X.obj (n + 1)) ((F.obj l).obj n),
        ∀ n, D.comp ((c.ι l).map n) (H n) = h n :=
      ⟨fun n => Classical.choose (hl n), fun n => Classical.choose_spec (hl n)⟩
    have hp : I.le p.1 l := I.trans hk1 hk0l
    have hq : I.le q.1 l := I.trans hk2 hk0l
    obtain ⟨l', h1, h2, E⟩ := inj_core D I X F c hcomp (fun n => n + 1) (fun n => n + 1)
      (a - 1) (b - 1) (fun n hn => hb (n + 1) (by omega)) l l
      (fun n => D.add (D.comp ((F.map hp).map (n + 1)) (p.2.map (n + 1)))
        (D.neg (D.comp ((F.map hq).map (n + 1)) (q.2.map (n + 1)))))
      (fun n => D.add (D.comp ((F.obj l).d n) (H n)) (D.comp (H (n + 1)) (X.d (n + 1))))
      (fun n => by
        show D.comp ((c.ι l).map (n + 1)) (D.add (D.comp ((F.map hp).map (n + 1)) (p.2.map (n + 1)))
            (D.neg (D.comp ((F.map hq).map (n + 1)) (q.2.map (n + 1))))) =
          D.comp ((c.ι l).map (n + 1))
            (D.add (D.comp ((F.obj l).d n) (H n)) (D.comp (H (n + 1)) (X.d (n + 1))))
        rw [D.comp_add, D.comp_add, comp_negA,
          ← D.comp_assoc ((c.ι l).map (n + 1)) ((F.map hp).map (n + 1)), c.comm hp (n + 1),
          ← D.comp_assoc ((c.ι l).map (n + 1)) ((F.map hq).map (n + 1)), c.comm hq (n + 1),
          ← D.comp_assoc ((c.ι l).map (n + 1)) ((F.obj l).d n), ← (c.ι l).comm n,
          D.comp_assoc (c.pt.d n), hH n, ← D.comp_assoc ((c.ι l).map (n + 1)) (H (n + 1)),
          hH (n + 1)]
        exact hh n)
    apply Quot.sound
    refine ⟨l', I.trans hp h1, I.trans hq h1, fun n => D.comp ((F.map h1).map n) (H n),
      fun n => ?_⟩
    show D.add (D.comp ((F.map (I.trans hp h1)).map (n + 1)) (p.2.map (n + 1)))
        (D.neg (D.comp ((F.map (I.trans hq h1)).map (n + 1)) (q.2.map (n + 1)))) =
      D.add (D.comp ((F.obj l').d n) (D.comp ((F.map h1).map n) (H n)))
        (D.comp (D.comp ((F.map h1).map (n + 1)) (H (n + 1))) (X.d (n + 1)))
    rw [F.map_trans hp h1, F.map_trans hq h1, D.comp_assoc _ ((F.map hp).map (n + 1)),
      D.comp_assoc _ ((F.map hq).map (n + 1)), ← comp_negA, ← D.comp_add,
      ← D.comp_assoc ((F.obj l').d n), (F.map h1).comm n, D.comp_assoc _ ((F.obj l).d n),
      D.comp_assoc _ (H (n + 1)), ← D.comp_add]
    exact E n

-- Vector spaces over F2

theorem lin_ext {V W : F2Vec.{v}} (f g : F2Lin V W) (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  cases f
  cases g
  congr 1
  funext x
  exact h x

theorem lin_zero {V W : F2Vec.{v}} (f : F2Lin V W) : f.toFun V.zero = W.zero := by
  have h := f.map_add V.zero V.zero
  rw [V.zero_add, W.add_self] at h
  exact h

theorem f2_eq_of_add (W : F2Vec.{v}) (a b : W.Carrier) (h : W.add a b = W.zero) : a = b := by
  rw [← W.zero_add b, ← h, W.add_assoc, W.add_self, W.add_comm, W.zero_add]

theorem sub_zero_fin {p : Nat} (x : (finVec2.{v} p).Carrier) (hp : p = 0) :
    x = (finVec2.{v} p).zero := by
  obtain ⟨x⟩ := x
  apply congrArg ULift.up
  funext k
  exact absurd k.isLt (by omega)

theorem finDim_fin (m : Nat) : IsFinDim2 (finVec2.{v} m) :=
  ⟨m, Vect2Cat.id _, Vect2Cat.id _, fun _ => rfl, fun _ => rfl⟩

theorem bound_funs (I : DirPoset.{v}) : ∀ (m : Nat) (P : (Fin m → Bool) → I.Idx → Prop),
    (∀ y i j, I.le i j → P y i → P y j) → ∀ i0 : I.Idx,
    (∀ y, ∃ i, I.le i0 i ∧ P y i) → ∃ i, I.le i0 i ∧ ∀ y, P y i := by
  intro m
  induction m with
  | zero =>
    intro P _ i0 h
    obtain ⟨i, hi, hP⟩ := h (fun _ => false)
    refine ⟨i, hi, fun y => ?_⟩
    have hy : y = fun _ => false := funext fun k => absurd k.isLt (Nat.not_lt_zero _)
    rw [hy]
    exact hP
  | succ m ih =>
    intro P mono i0 h
    have key : ∀ b : Bool, ∃ i, I.le i0 i ∧ ∀ z : Fin m → Bool,
        P (fun k => if hk : k.val < m then z ⟨k.val, hk⟩ else b) i := by
      intro b
      exact ih (fun z i => P (fun k => if hk : k.val < m then z ⟨k.val, hk⟩ else b) i)
        (fun z i j hij => mono _ i j hij) i0 (fun z => h _)
    obtain ⟨i1, h1, hP1⟩ := key true
    obtain ⟨i2, h2, hP2⟩ := key false
    obtain ⟨i, hi1, hi2⟩ := I.directed i1 i2
    refine ⟨i, I.trans h1 hi1, fun y => ?_⟩
    have hy : y = fun k => if hk : k.val < m then
        (fun k' : Fin m => y ⟨k'.val, Nat.lt_succ_of_lt k'.isLt⟩) ⟨k.val, hk⟩
        else y ⟨m, Nat.lt_succ_self m⟩ := by
      funext k
      by_cases hk : k.val < m
      · rw [dif_pos hk]
      · have hkm : k = ⟨m, Nat.lt_succ_self m⟩ :=
          Fin.eq_of_val_eq (by show k.val = m; have := k.isLt; omega)
        rw [dif_neg hk, hkm]
    rw [hy]
    cases y ⟨m, Nat.lt_succ_self m⟩
    · exact mono _ i2 i hi2 (hP2 (fun k' : Fin m => y ⟨k'.val, Nat.lt_succ_of_lt k'.isLt⟩))
    · exact mono _ i1 i hi1 (hP1 (fun k' : Fin m => y ⟨k'.val, Nat.lt_succ_of_lt k'.isLt⟩))

theorem fin_compact (V : F2Vec.{v}) (hV : IsFinDim2 V) (I : DirPoset.{v})
    (F : DirSys Vect2Cat.{v} I) (c : Cocone Vect2Cat.{v} F) (hc : IsF2Colim c) :
    IsCompactAt Vect2Cat.{v} V c := by
  obtain ⟨m, e, e', he1, he2⟩ := hV
  obtain ⟨hs, hi⟩ := hc
  obtain ⟨i0⟩ := I.nonempty
  have cc : ∀ {i j : I.Idx} (h : I.le i j) (x : (F.obj i).Carrier),
      (c.ι j).toFun ((F.map h).toFun x) = (c.ι i).toFun x :=
    fun h x => congrArg (fun φ => F2Lin.toFun φ x) (c.comm h)
  have mt : ∀ {i j k : I.Idx} (hij : I.le i j) (hjk : I.le j k) (x : (F.obj i).Carrier),
      (F.map (I.trans hij hjk)).toFun x = (F.map hjk).toFun ((F.map hij).toFun x) :=
    fun hij hjk x => congrArg (fun φ => F2Lin.toFun φ x) (F.map_trans hij hjk)
  constructor
  · intro f
    obtain ⟨i1, -, hP⟩ := bound_funs I m
      (fun y i => ∃ x : (F.obj i).Carrier, (c.ι i).toFun x = f.toFun (e'.toFun (ULift.up y)))
      (fun y i j hij ⟨x, hx⟩ => ⟨(F.map hij).toFun x, by rw [cc]; exact hx⟩) i0
      (fun y => by
        obtain ⟨i, x, hx⟩ := hs (f.toFun (e'.toFun (ULift.up y)))
        obtain ⟨k, h1, h2⟩ := I.directed i0 i
        exact ⟨k, h1, (F.map h2).toFun x, by rw [cc]; exact hx⟩)
    obtain ⟨g, hg⟩ : ∃ g : (Fin m → Bool) → (F.obj i1).Carrier,
        ∀ y, (c.ι i1).toFun (g y) = f.toFun (e'.toFun (ULift.up y)) :=
      ⟨fun y => Classical.choose (hP y), fun y => Classical.choose_spec (hP y)⟩
    have mono2 : ∀ (y1 y2 : Fin m → Bool) (i j : I.Idx), I.le i j →
        (∃ h : I.le i1 i, (F.map h).toFun (g (fun k => xor (y1 k) (y2 k))) =
          (F.map h).toFun ((F.obj i1).add (g y1) (g y2))) →
        (∃ h : I.le i1 j, (F.map h).toFun (g (fun k => xor (y1 k) (y2 k))) =
          (F.map h).toFun ((F.obj i1).add (g y1) (g y2))) := by
      intro y1 y2 i j hij ⟨h, hx⟩
      exact ⟨I.trans h hij, by rw [mt h hij, mt h hij, hx]⟩
    have hdef : ∀ y1 : Fin m → Bool, ∃ j, I.le i1 j ∧ ∀ y2 : Fin m → Bool,
        ∃ h : I.le i1 j, (F.map h).toFun (g (fun k => xor (y1 k) (y2 k))) =
          (F.map h).toFun ((F.obj i1).add (g y1) (g y2)) := by
      intro y1
      refine bound_funs I m (fun y2 j => ∃ h : I.le i1 j,
          (F.map h).toFun (g (fun k => xor (y1 k) (y2 k))) =
          (F.map h).toFun ((F.obj i1).add (g y1) (g y2)))
        (fun y2 i j hij H => mono2 y1 y2 i j hij H) i1 (fun y2 => ?_)
      have h0 : (c.ι i1).toFun (g (fun k => xor (y1 k) (y2 k))) =
          (c.ι i1).toFun ((F.obj i1).add (g y1) (g y2)) := by
        have s1 : e'.toFun (ULift.up (fun k => xor (y1 k) (y2 k))) =
            V.add (e'.toFun (ULift.up y1)) (e'.toFun (ULift.up y2)) :=
          e'.map_add (ULift.up y1) (ULift.up y2)
        rw [(c.ι i1).map_add, hg, hg, hg, s1, f.map_add]
      obtain ⟨j, hj, hx⟩ := hi i1 _ _ h0
      exact ⟨j, hj, hj, hx⟩
    obtain ⟨j, hj, hJ⟩ := bound_funs I m (fun y1 j => ∀ y2 : Fin m → Bool,
        ∃ h : I.le i1 j, (F.map h).toFun (g (fun k => xor (y1 k) (y2 k))) =
          (F.map h).toFun ((F.obj i1).add (g y1) (g y2)))
      (fun y1 i j hij H y2 => mono2 y1 y2 i j hij (H y2)) i1 hdef
    refine ⟨j, ⟨fun v => (F.map hj).toFun (g (e.toFun v).down), fun a b => ?_⟩, ?_⟩
    · obtain ⟨h, hx⟩ := hJ (e.toFun a).down (e.toFun b).down
      show (F.map hj).toFun (g (e.toFun (V.add a b)).down) =
        (F.obj j).add ((F.map hj).toFun (g (e.toFun a).down))
          ((F.map hj).toFun (g (e.toFun b).down))
      rw [e.map_add, ← (F.map hj).map_add]
      exact hx
    · apply lin_ext
      intro v
      show (c.ι j).toFun ((F.map hj).toFun (g (e.toFun v).down)) = f.toFun v
      rw [cc, hg]
      show f.toFun (e'.toFun (e.toFun v)) = f.toFun v
      rw [he1]
  · intro i f1 f2 heq
    obtain ⟨j, hij, hall⟩ := bound_funs I m
      (fun y j => ∃ h : I.le i j, (F.map h).toFun (f1.toFun (e'.toFun (ULift.up y))) =
        (F.map h).toFun (f2.toFun (e'.toFun (ULift.up y))))
      (fun y j k hjk ⟨h, hx⟩ => ⟨I.trans h hjk, by rw [mt h hjk, mt h hjk, hx]⟩) i
      (fun y => by
        have h0 : (c.ι i).toFun (f1.toFun (e'.toFun (ULift.up y))) =
            (c.ι i).toFun (f2.toFun (e'.toFun (ULift.up y))) :=
          congrArg (fun φ => F2Lin.toFun φ (e'.toFun (ULift.up y))) heq
        obtain ⟨j, hj, hx⟩ := hi i _ _ h0
        exact ⟨j, hj, hj, hx⟩)
    refine ⟨j, hij, lin_ext _ _ fun v => ?_⟩
    obtain ⟨h, hx⟩ := hall (e.toFun v).down
    have hx2 : (F.map h).toFun (f1.toFun (e'.toFun (e.toFun v))) =
        (F.map h).toFun (f2.toFun (e'.toFun (e.toFun v))) := hx
    rw [he1] at hx2
    exact hx2

theorem part4 (I : DirPoset.{v}) (F : ChainDirSys Vect2Cat.{v} I)
    (c : ChainCocone Vect2Cat.{v} F) (hc : ∀ n : Int, IsF2Colim (c.deg n)) (n : Int) :
    (∀ z : (c.pt.obj n).Carrier, (c.pt.d n).toFun z = (c.pt.obj (n + 1)).zero →
        ∃ (i : I.Idx) (x : ((F.obj i).obj n).Carrier),
          ((F.obj i).d n).toFun x = ((F.obj i).obj (n + 1)).zero ∧
          ((c.ι i).map n).toFun x = z) ∧
      (∀ (i : I.Idx) (x : ((F.obj i).obj (n + 1)).Carrier) (y : (c.pt.obj n).Carrier),
        (c.pt.d n).toFun y = ((c.ι i).map (n + 1)).toFun x →
        ∃ (j : I.Idx) (hij : I.le i j) (w : ((F.obj j).obj n).Carrier),
          ((F.obj j).d n).toFun w = ((F.map hij).map (n + 1)).toFun x) := by
  have ιc : ∀ (i : I.Idx) (x : ((F.obj i).obj n).Carrier),
      ((c.ι i).map (n + 1)).toFun (((F.obj i).d n).toFun x) =
        (c.pt.d n).toFun (((c.ι i).map n).toFun x) :=
    fun i x => (congrArg (fun φ => F2Lin.toFun φ x) ((c.ι i).comm n)).symm
  have Fc : ∀ {i j : I.Idx} (h : I.le i j) (x : ((F.obj i).obj n).Carrier),
      ((F.map h).map (n + 1)).toFun (((F.obj i).d n).toFun x) =
        ((F.obj j).d n).toFun (((F.map h).map n).toFun x) :=
    fun h x => (congrArg (fun φ => F2Lin.toFun φ x) ((F.map h).comm n)).symm
  have cc : ∀ {i j : I.Idx} (h : I.le i j) (m : Int) (x : ((F.obj i).obj m).Carrier),
      ((c.ι j).map m).toFun (((F.map h).map m).toFun x) = ((c.ι i).map m).toFun x :=
    fun h m x => congrArg (fun φ => F2Lin.toFun φ x) (c.comm h m)
  have mt : ∀ {i j k : I.Idx} (hij : I.le i j) (hjk : I.le j k) (m : Int)
      (x : ((F.obj i).obj m).Carrier),
      ((F.map (I.trans hij hjk)).map m).toFun x =
        ((F.map hjk).map m).toFun (((F.map hij).map m).toFun x) :=
    fun hij hjk m x => congrArg (fun φ => F2Lin.toFun φ x) (F.map_trans hij hjk m)
  constructor
  · intro z hz
    obtain ⟨i, x0, hx0⟩ := (hc n).1 z
    obtain ⟨x, hx'⟩ : ∃ x : ((F.obj i).obj n).Carrier, ((c.ι i).map n).toFun x = z := ⟨x0, hx0⟩
    have h0 : ((c.ι i).map (n + 1)).toFun (((F.obj i).d n).toFun x) =
        ((c.ι i).map (n + 1)).toFun ((F.obj i).obj (n + 1)).zero := by
      rw [ιc, hx', hz, lin_zero]
    obtain ⟨j, hij, hj⟩ := (hc (n + 1)).2 i _ _ h0
    have hj' : ((F.map hij).map (n + 1)).toFun (((F.obj i).d n).toFun x) =
        ((F.map hij).map (n + 1)).toFun ((F.obj i).obj (n + 1)).zero := hj
    refine ⟨j, ((F.map hij).map n).toFun x, ?_, ?_⟩
    · rw [← Fc hij, hj', lin_zero]
    · rw [cc, hx']
  · intro i x y hxy
    obtain ⟨i', y0, hy0⟩ := (hc n).1 y
    obtain ⟨y', hy'⟩ : ∃ y' : ((F.obj i').obj n).Carrier, ((c.ι i').map n).toFun y' = y :=
      ⟨y0, hy0⟩
    obtain ⟨k, hik, hi'k⟩ := I.directed i i'
    have h0 : ((c.ι k).map (n + 1)).toFun
          (((F.obj k).d n).toFun (((F.map hi'k).map n).toFun y')) =
        ((c.ι k).map (n + 1)).toFun (((F.map hik).map (n + 1)).toFun x) := by
      rw [ιc, cc, cc, hy', hxy]
    obtain ⟨j, hkj, hj⟩ := (hc (n + 1)).2 k _ _ h0
    have hj' : ((F.map hkj).map (n + 1)).toFun
          (((F.obj k).d n).toFun (((F.map hi'k).map n).toFun y')) =
        ((F.map hkj).map (n + 1)).toFun (((F.map hik).map (n + 1)).toFun x) := hj
    refine ⟨j, I.trans hik hkj, ((F.map hkj).map n).toFun (((F.map hi'k).map n).toFun y'), ?_⟩
    rw [← Fc hkj, hj', mt hik hkj (n + 1)]

-- The counterexample

def dimN (N : Nat) (n : Int) : Nat := if -(N : Int) ≤ n ∧ n ≤ (N : Int) then 1 else 0

theorem dimN_le (N M : Nat) (h : N ≤ M) (n : Int) : dimN N n ≤ dimN M n := by
  unfold dimN
  split <;> split <;> omega

theorem dimN_le_one (N : Nat) (n : Int) : dimN N n ≤ 1 := by
  unfold dimN
  split <;> omega

def incl (p q : Nat) : F2Lin.{v} (finVec2.{v} p) (finVec2.{v} q) where
  toFun := fun x => ULift.up (fun k => if h : k.val < p then x.down ⟨k.val, h⟩ else false)
  map_add := fun a b => congrArg ULift.up (funext fun k => by
    show (if h : k.val < p then xor (a.down ⟨k.val, h⟩) (b.down ⟨k.val, h⟩) else false) =
      xor (if h : k.val < p then a.down ⟨k.val, h⟩ else false)
        (if h : k.val < p then b.down ⟨k.val, h⟩ else false)
    by_cases h : k.val < p
    · simp only [dif_pos h]
    · simp only [dif_neg h] <;> rfl)

theorem incl_self (p : Nat) : incl.{v} p p = Vect2Cat.id (finVec2.{v} p) := by
  apply lin_ext
  intro x
  obtain ⟨x⟩ := x
  show ULift.up (fun k => if h : k.val < p then x ⟨k.val, h⟩ else false) = ULift.up x
  apply congrArg ULift.up
  funext k
  exact dif_pos k.isLt

theorem incl_trans (p q r : Nat) (hpq : p ≤ q) :
    incl.{v} p r = Vect2Cat.comp (incl.{v} q r) (incl.{v} p q) := by
  apply lin_ext
  intro x
  obtain ⟨x⟩ := x
  show ULift.up (fun k => if h : k.val < p then x ⟨k.val, h⟩ else false) =
    ULift.up (fun k : Fin r => if h : k.val < q then
      (if h' : k.val < p then x ⟨k.val, h'⟩ else false) else false)
  apply congrArg ULift.up
  funext k
  by_cases h1 : k.val < p
  · have h2 : k.val < q := by omega
    simp only [dif_pos h1, dif_pos h2]
  · simp only [dif_neg h1]
    by_cases h2 : k.val < q
    · simp only [dif_pos h2]
    · simp only [dif_neg h2]

theorem incl_inj (p q : Nat) (hpq : p ≤ q) (x1 x2 : (finVec2.{v} p).Carrier)
    (H : (incl.{v} p q).toFun x1 = (incl.{v} p q).toFun x2) : x1 = x2 := by
  obtain ⟨x1⟩ := x1
  obtain ⟨x2⟩ := x2
  apply congrArg ULift.up
  funext k
  have hk := k.isLt
  have e : (if h : k.val < p then x1 ⟨k.val, h⟩ else false) =
      (if h : k.val < p then x2 ⟨k.val, h⟩ else false) :=
    congrArg (fun z : ULift.{v} (Fin q → Bool) => ULift.down z ⟨k.val, by omega⟩) H
  rw [dif_pos hk, dif_pos hk] at e
  exact e

def FCx (N : Nat) : ChainCx Vect2Cat.{v} where
  obj := fun n => finVec2.{v} (dimN N n)
  d := fun _ => Vect2Cat.zero _ _
  d_sq := fun _ => rfl

def FMap (N M : Nat) : ChainMap Vect2Cat.{v} (FCx.{v} N) (FCx.{v} M) where
  map := fun n => incl (dimN N n) (dimN M n)
  comm := fun n => lin_ext _ _ fun _ => (lin_zero (incl.{v} (dimN N (n + 1)) (dimN M (n + 1)))).symm

def FS : ChainDirSys Vect2Cat.{v} natDirPoset.{v} where
  obj := fun N => FCx N.down
  map := fun {N M} _ => FMap N.down M.down
  map_refl := fun _ _ => incl_self _
  map_trans := fun hij _ n => incl_trans _ _ _ (dimN_le _ _ hij n)

def cptCx : ChainCx Vect2Cat.{v} where
  obj := fun _ => finVec2.{v} 1
  d := fun _ => Vect2Cat.zero _ _
  d_sq := fun _ => rfl

def CS : ChainCocone Vect2Cat.{v} FS.{v} where
  pt := cptCx
  ι := fun N => { map := fun n => incl (dimN N.down n) 1,
                  comm := fun n => lin_ext _ _ fun _ =>
                    (lin_zero (incl.{v} (dimN N.down (n + 1)) 1)).symm }
  comm := fun h n => (incl_trans _ _ _ (dimN_le _ _ h n)).symm

theorem htpy_pt (g1 g2 : ChainMap Vect2Cat.{v} cptCx.{v} cptCx.{v})
    (hg : ChainHtpy Vect2Cat.{v} g1 g2) (m : Int) (x : (finVec2.{v} 1).Carrier) :
    (g1.map (m + 1)).toFun x = (g2.map (m + 1)).toFun x := by
  obtain ⟨h, hh⟩ := hg
  have e : (finVec2.{v} 1).add ((g1.map (m + 1)).toFun x) ((g2.map (m + 1)).toFun x) =
      (finVec2.{v} 1).add (finVec2.{v} 1).zero ((h (m + 1)).toFun (finVec2.{v} 1).zero) :=
    congrArg (fun φ => F2Lin.toFun φ x) (hh m)
  have z : (h (m + 1)).toFun (finVec2.{v} 1).zero = (finVec2.{v} 1).zero := lin_zero (h (m + 1))
  rw [z, F2Vec.zero_add] at e
  exact f2_eq_of_add _ _ _ e

theorem part2b : ∃ (F : ChainDirSys Vect2Cat.{v} natDirPoset.{v})
        (c : ChainCocone Vect2Cat.{v} F),
        (∀ n : Int, IsFinDim2 (c.pt.obj n)) ∧
        (∀ N : natDirPoset.{v}.Idx,
          IsBounded Vect2Cat.{v} (F.obj N) (-(Int.ofNat N.down)) (Int.ofNat N.down) ∧
          (∀ n : Int, IsFinDim2 ((F.obj N).obj n))) ∧
        (∀ n : Int, IsF2Colim (c.deg n)) ∧
        (¬ ∃ α : ColimKHom Vect2Cat.{v} c.pt F,
            colimKComp Vect2Cat.{v} c.pt c α = kHomMk Vect2Cat.{v} (chainMapId Vect2Cat.{v} c.pt)) ∧
        (∀ a b : Int, ¬ IsBounded Vect2Cat.{v} c.pt a b) := by
  refine ⟨FS, CS, fun _ => finDim_fin 1, fun N => ⟨?_, fun _ => finDim_fin _⟩,
    fun n => ⟨?_, ?_⟩, ?_, ?_⟩
  · intro n hn
    have e0 : Int.ofNat N.down = (N.down : Int) := rfl
    have hd : dimN N.down n = 0 := by
      unfold dimN
      split <;> omega
    exact lin_ext _ _ fun x => sub_zero_fin x hd
  · intro y
    obtain ⟨y⟩ := y
    have hd : dimN n.natAbs n = 1 := by
      unfold dimN
      split <;> omega
    refine ⟨ULift.up n.natAbs, ULift.up (fun _ => y ⟨0, Nat.zero_lt_one⟩), ?_⟩
    apply congrArg ULift.up
    funext k
    have hk : k.val < dimN n.natAbs n := by
      rw [hd]
      exact k.isLt
    show (if h : k.val < dimN n.natAbs n then y ⟨0, Nat.zero_lt_one⟩ else false) = y k
    rw [dif_pos hk]
    exact congrArg y (Fin.eq_of_val_eq (by have := k.isLt; show 0 = k.val; omega))
  · intro N x1 x2 hx
    have e := incl_inj (dimN N.down n) 1 (dimN_le_one _ _) x1 x2 hx
    subst e
    exact ⟨N, Nat.le_refl _, rfl⟩
  · rintro ⟨α, hα⟩
    obtain ⟨⟨N, f⟩, rfl⟩ := Quot.exists_rep α
    have e1 : (incl.{v} (dimN N.down ((N.down : Int) + 1)) 1).toFun
        ((f.map ((N.down : Int) + 1)).toFun (ULift.up (fun _ => true))) =
          ULift.up (fun _ => true) :=
      congrArg (Quot.lift (fun g : ChainMap Vect2Cat.{v} cptCx.{v} cptCx.{v} =>
          (g.map ((N.down : Int) + 1)).toFun (ULift.up (fun _ => true)))
        (fun g1 g2 (hg : ChainHtpy Vect2Cat.{v} g1 g2) => htpy_pt g1 g2 hg _ _)) hα
    have hd : dimN N.down ((N.down : Int) + 1) = 0 := by
      unfold dimN
      split <;> omega
    rw [sub_zero_fin ((f.map ((N.down : Int) + 1)).toFun (ULift.up (fun _ => true))) hd,
      lin_zero] at e1
    have e2 : false = true :=
      congrArg (fun z : ULift.{v} (Fin 1 → Bool) => ULift.down z ⟨0, Nat.zero_lt_one⟩) e1
    exact Bool.noConfusion e2
  · intro a b hb'
    have h1 := hb' (b + 1) (Or.inr (by omega))
    have e2 : true = false :=
      congrArg (fun φ : F2Lin (finVec2.{v} 1) (finVec2.{v} 1) =>
        ULift.down (φ.toFun (ULift.up (fun _ => true))) ⟨0, Nat.zero_lt_one⟩) h1
    exact Bool.noConfusion e2

end OMA.S_mo_312870.H

theorem OMA.solution : type_of% @OMA.S_mo_312870.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro Obj D I X a b hb F c hcomp
    exact OMA.S_mo_312870.H.part1 D I X a b hb F c hcomp
  · intro V hV I F c hc
    exact OMA.S_mo_312870.H.fin_compact V hV I F c hc
  · exact OMA.S_mo_312870.H.part2b
  · intro I F c hc n
    exact OMA.S_mo_312870.H.part4 I F c hc n
