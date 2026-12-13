import OMAStatements.S_mo_67051
import Mathlib

-- Problem: mo-67051
-- Upstream: https://mathoverflow.net/questions/67051
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.H67051

open OMA.S_mo_67051

theorem abAddZero (A : AbData) (x : A.Carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

theorem abNegAdd (A : AbData) (x : A.Carrier) : A.add (A.neg x) x = A.zero := by
  rw [A.add_comm, A.add_neg]

theorem abCancel (A : AbData) {a b c : A.Carrier} (h : A.add a b = A.add a c) : b = c := by
  have h1 : A.add (A.neg a) (A.add a b) = A.add (A.neg a) (A.add a c) := by rw [h]
  rw [← A.add_assoc, ← A.add_assoc, abNegAdd, A.zero_add, A.zero_add] at h1
  exact h1

theorem abEqNeg (A : AbData) {a b : A.Carrier} (h : A.add a b = A.zero) : a = A.neg b := by
  have h1 : A.add (A.add a b) (A.neg b) = A.add A.zero (A.neg b) := by rw [h]
  rw [A.add_assoc, A.add_neg, abAddZero, A.zero_add] at h1
  exact h1

theorem abNegZero (A : AbData) : A.neg A.zero = A.zero :=
  (abEqNeg A (A.zero_add A.zero)).symm

theorem abNegNeg (A : AbData) (x : A.Carrier) : A.neg (A.neg x) = x :=
  (abEqNeg A (A.add_neg x)).symm

theorem abAAAC (A : AbData) (p q r s : A.Carrier) :
    A.add (A.add p q) (A.add r s) = A.add (A.add p r) (A.add q s) := by
  rw [A.add_assoc, A.add_assoc, ← A.add_assoc q r s, A.add_comm q r, A.add_assoc r q s]

theorem abNegDistrib (A : AbData) (x y : A.Carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  refine (abEqNeg A ?_).symm
  rw [abAAAC, abNegAdd, abNegAdd, A.zero_add]

theorem homZero {A B : AbData} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have h : B.add (f.toFun A.zero) (f.toFun A.zero) = B.add (f.toFun A.zero) B.zero := by
    rw [← f.map_add, A.zero_add, abAddZero]
  exact abCancel B h

theorem homNeg {A B : AbData} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  apply abEqNeg
  rw [← f.map_add, abNegAdd, homZero]

theorem qL4 (A : AbData) {u v w : A.Carrier} (h : A.add u v = w) : u = A.add w (A.neg v) := by
  rw [← h, A.add_assoc, A.add_neg, abAddZero]

theorem qL5 (A : AbData) (w v : A.Carrier) : A.add (A.add w (A.neg v)) v = w := by
  rw [A.add_assoc, abNegAdd, abAddZero]

theorem qL6 (A : AbData) {a b c : A.Carrier} (h1 : A.add a b = A.zero) (h2 : A.add b c = A.zero) :
    A.add a (A.neg c) = A.zero := by
  have ha := abEqNeg A h1
  have hc : c = A.neg b := abEqNeg A (by rw [A.add_comm]; exact h2)
  rw [ha, hc, A.add_neg]

theorem qL7 (A : AbData) (u w : A.Carrier) : A.add u (A.neg (A.add u (A.neg w))) = w := by
  rw [abNegDistrib, abNegNeg, ← A.add_assoc, A.add_neg, A.zero_add]

theorem qaddz {A B : AbData} (f : AbHom B A) (u : A.Carrier) (v : B.Carrier)
    (h : f.toFun v = A.zero) : A.add u (f.toFun v) = u := by
  rw [h, abAddZero]

theorem qkey1 {A0 A1 B1 : AbData} (dv0 : AbHom A1 A0) (dh0 : AbHom B1 A0) (u v : A1.Carrier)
    (p q : B1.Carrier) (hu : dv0.toFun u = A0.zero)
    (hanti : A0.add (dh0.toFun p) (dv0.toFun v) = A0.zero) (hq : dh0.toFun q = A0.zero) :
    A0.add (dv0.toFun (A1.add u v)) (dh0.toFun (B1.add p q)) = A0.zero := by
  rw [dv0.map_add, dh0.map_add, hu, hq, A0.zero_add, abAddZero, A0.add_comm]
  exact hanti

theorem qkey2 {A0 A1 B1 : AbData} (dv0 : AbHom A1 A0) (dh0 : AbHom B1 A0) (u v : A1.Carrier)
    (p : B1.Carrier) (hu : dv0.toFun u = A0.zero)
    (hanti : A0.add (dh0.toFun p) (dv0.toFun v) = A0.zero) :
    A0.add (dv0.toFun (A1.add u v)) (dh0.toFun p) = A0.zero := by
  rw [dv0.map_add, hu, A0.zero_add, A0.add_comm]
  exact hanti

theorem qpart1a (N : Nat) (D : BoundedDoubleCx N) (n : Nat) (x : TotCarrier D (n + 2)) :
    totD D n (totD D (n + 1) x) = totZero D n := by
  funext α
  obtain ⟨a, ha⟩ := α
  by_cases h : a < N
  · by_cases h2 : a + 1 < N
    · simp only [totD, totZero, dif_pos h, dif_pos h2]
      exact qkey1 _ _ _ _ _ _ (D.dv_comp _ _ _) (D.anticomm ⟨a, h⟩ n _)
        (D.dh_comp a (by omega) n _)
    · simp only [totD, totZero, dif_pos h, dif_neg h2]
      exact qkey2 _ _ _ _ _ (D.dv_comp _ _ _) (D.anticomm ⟨a, h⟩ n _)
  · simp only [totD, totZero, dif_neg h]
    exact D.dv_comp _ _ _

theorem qpart1b (N : Nat) (D : BoundedDoubleCx N)
    (hdh : ∀ (α : Fin N) (n : Nat) (x : (D.obj α.succ (n + 1)).Carrier),
      (D.dh α n).toFun x = (D.obj α.castSucc n).zero) (n : Nat) (x : TotCarrier D (n + 1)) :
    (IsTotCycle D n x ↔ ∀ α, IsVertCycle D α n (x α)) ∧
    (IsTotBoundary D n x ↔ ∀ α, IsVertBoundary D α n (x α)) := by
  have hT : ∀ (m : Nat) (y : TotCarrier D (m + 1)) (α : Fin (N + 1)),
      totD D m y α = (D.dv α m).toFun (y α) := by
    intro m y α
    simp only [totD]
    split
    · rename_i h
      exact qaddz _ _ _ (hdh ⟨α.val, h⟩ m _)
    · rfl
  simp only [IsTotCycle, IsVertCycle, IsTotBoundary, IsVertBoundary]
  refine ⟨⟨fun hc α => ?_, fun hc => ?_⟩, ⟨fun hb α => ?_, fun hb => ?_⟩⟩
  · have h1 := congrFun hc α
    rw [hT] at h1
    exact h1
  · funext α
    rw [hT]
    exact hc α
  · obtain ⟨y, hy⟩ := hb
    exact ⟨y α, (hT _ _ _).symm.trans (congrFun hy α)⟩
  · exact ⟨fun α => Classical.choose (hb α),
      funext fun α => (hT _ _ _).trans (Classical.choose_spec (hb α))⟩

theorem qT0 (D : BoundedDoubleCx 1) (n : Nat) (x : TotCarrier D (n + 1)) :
    totD D n x ⟨0, by decide⟩ = (D.obj ⟨0, by decide⟩ n).add
      ((D.dv ⟨0, by decide⟩ n).toFun (x ⟨0, by decide⟩))
      ((D.dh ⟨0, by decide⟩ n).toFun (x ⟨1, by decide⟩)) := rfl

theorem qT1 (D : BoundedDoubleCx 1) (n : Nat) (x : TotCarrier D (n + 1)) :
    totD D n x ⟨1, by decide⟩ = (D.dv ⟨1, by decide⟩ n).toFun (x ⟨1, by decide⟩) := rfl

theorem qZ0 {N : Nat} (D : BoundedDoubleCx N) (n : Nat) (α : Fin (N + 1)) :
    totZero D n α = (D.obj α n).zero := rfl

theorem qTA {N : Nat} (D : BoundedDoubleCx N) (n : Nat) (x y : TotCarrier D n) (α : Fin (N + 1)) :
    totAdd D n x y α = (D.obj α n).add (x α) (y α) := rfl

theorem qTN {N : Nat} (D : BoundedDoubleCx N) (n : Nat) (x : TotCarrier D n) (α : Fin (N + 1)) :
    totNeg D n x α = (D.obj α n).neg (x α) := rfl

theorem qC0 (D : BoundedDoubleCx 1) (n : Nat) (x : (D.obj ⟨0, by decide⟩ n).Carrier) :
    col0Incl D n x ⟨0, by decide⟩ = x := rfl

theorem qC1 (D : BoundedDoubleCx 1) (n : Nat) (x : (D.obj ⟨0, by decide⟩ n).Carrier) :
    col0Incl D n x ⟨1, by decide⟩ = (D.obj ⟨1, by decide⟩ n).zero := rfl

def qpair (D : BoundedDoubleCx 1) (n : Nat) (u : (D.obj ⟨0, by decide⟩ n).Carrier)
    (v : (D.obj ⟨1, by decide⟩ n).Carrier) : TotCarrier D n :=
  fun α =>
    match α with
    | ⟨0, _⟩ => u
    | ⟨1, _⟩ => v

theorem qP0 (D : BoundedDoubleCx 1) (n : Nat) (u : (D.obj ⟨0, by decide⟩ n).Carrier)
    (v : (D.obj ⟨1, by decide⟩ n).Carrier) : qpair D n u v ⟨0, by decide⟩ = u := rfl

theorem qP1 (D : BoundedDoubleCx 1) (n : Nat) (u : (D.obj ⟨0, by decide⟩ n).Carrier)
    (v : (D.obj ⟨1, by decide⟩ n).Carrier) : qpair D n u v ⟨1, by decide⟩ = v := rfl

theorem qext (D : BoundedDoubleCx 1) (n : Nat) (f g : TotCarrier D n)
    (h0 : f ⟨0, by decide⟩ = g ⟨0, by decide⟩) (h1 : f ⟨1, by decide⟩ = g ⟨1, by decide⟩) :
    f = g := by
  funext α
  obtain ⟨a, ha⟩ := α
  rcases a with _ | _ | a
  · exact h0
  · exact h1
  · exact absurd ha (by omega)

theorem qpart2 (D : BoundedDoubleCx 1) (n : Nat) :
    (∀ (c₀ : (D.obj ⟨0, by decide⟩ (n + 1)).Carrier),
        IsVertCycle D ⟨0, by decide⟩ n c₀ →
          (IsTotBoundary D n (col0Incl D (n + 1) c₀) ↔
            ∃ c₁ : (D.obj ⟨1, by decide⟩ (n + 2)).Carrier,
              IsVertCycle D ⟨1, by decide⟩ (n + 1) c₁ ∧
              VertHomologous D ⟨0, by decide⟩ n c₀
                ((D.dh ⟨0, by decide⟩ (n + 1)).toFun c₁))) ∧
      (∀ (x : TotCarrier D (n + 1)),
        IsTotCycle D n x →
          (IsVertBoundary D ⟨1, by decide⟩ n (x ⟨1, by decide⟩) ↔
            ∃ c₀ : (D.obj ⟨0, by decide⟩ (n + 1)).Carrier,
              IsVertCycle D ⟨0, by decide⟩ n c₀ ∧
              TotHomologous D n x (col0Incl D (n + 1) c₀))) ∧
      (∀ (c₁ : (D.obj ⟨1, by decide⟩ (n + 2)).Carrier),
        IsVertCycle D ⟨1, by decide⟩ (n + 1) c₁ →
          ((∃ x : TotCarrier D (n + 2), IsTotCycle D (n + 1) x ∧ x ⟨1, by decide⟩ = c₁) ↔
            IsVertBoundary D ⟨0, by decide⟩ n
              ((D.dh ⟨0, by decide⟩ (n + 1)).toFun c₁))) := by
  simp only [IsTotBoundary, IsVertCycle, VertHomologous, IsVertBoundary, TotHomologous, IsTotCycle]
  refine ⟨fun c₀ hc₀ => ⟨?_, ?_⟩, fun x hx => ⟨?_, ?_⟩, fun c₁ hc₁ => ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy⟩
    have h0 := congrFun hy ⟨0, by decide⟩
    have h1 := congrFun hy ⟨1, by decide⟩
    rw [qT0, qC0] at h0
    rw [qT1, qC1] at h1
    exact ⟨y ⟨1, by decide⟩, h1, y ⟨0, by decide⟩, qL4 _ h0⟩
  · rintro ⟨c₁, hc₁, z, hz⟩
    refine ⟨qpair D (n + 2) z c₁, qext D (n + 1) _ _ ?_ ?_⟩
    · rw [qT0, qC0, qP0, qP1, hz]
      exact qL5 _ _ _
    · rw [qT1, qC1, qP1]
      exact hc₁
  · have hx0 := congrFun hx ⟨0, by decide⟩
    rw [qT0, qZ0] at hx0
    rintro ⟨y1, hy1⟩
    have han : (D.obj ⟨0, by decide⟩ n).add
        ((D.dh ⟨0, by decide⟩ n).toFun ((D.dv ⟨1, by decide⟩ (n + 1)).toFun y1))
        ((D.dv ⟨0, by decide⟩ n).toFun ((D.dh ⟨0, by decide⟩ (n + 1)).toFun y1)) =
        (D.obj ⟨0, by decide⟩ n).zero := D.anticomm ⟨0, by decide⟩ n y1
    rw [hy1] at han
    refine ⟨(D.obj ⟨0, by decide⟩ (n + 1)).add (x ⟨0, by decide⟩)
      ((D.obj ⟨0, by decide⟩ (n + 1)).neg ((D.dh ⟨0, by decide⟩ (n + 1)).toFun y1)), ?_,
      qpair D (n + 2) (D.obj ⟨0, by decide⟩ (n + 2)).zero y1, qext D (n + 1) _ _ ?_ ?_⟩
    · rw [AbHom.map_add, homNeg]
      exact qL6 _ hx0 han
    · rw [qT0, qP0, qP1, qTA, qTN, qC0, homZero, AbData.zero_add]
      exact (qL7 _ _ _).symm
    · rw [qT1, qP1, qTA, qTN, qC1, abNegZero, abAddZero]
      exact hy1
  · rintro ⟨c₀, hc₀, y, hy⟩
    have h1 := congrFun hy ⟨1, by decide⟩
    rw [qT1, qTA, qTN, qC1, abNegZero, abAddZero] at h1
    exact ⟨y ⟨1, by decide⟩, h1⟩
  · rintro ⟨x, hx, rfl⟩
    have hx0 := congrFun hx ⟨0, by decide⟩
    rw [qT0, qZ0] at hx0
    refine ⟨(D.obj ⟨0, by decide⟩ (n + 2)).neg (x ⟨0, by decide⟩), ?_⟩
    rw [homNeg, abEqNeg _ hx0, abNegNeg]
  · rintro ⟨z, hz⟩
    refine ⟨qpair D (n + 2) ((D.obj ⟨0, by decide⟩ (n + 2)).neg z) c₁,
      qext D (n + 1) _ _ ?_ ?_, rfl⟩
    · rw [qT0, qP0, qP1, qZ0, homNeg, hz, abNegAdd]
    · rw [qT1, qP1, qZ0]
      exact hc₁

theorem qpart3a (S : ShortExactSeq) (c : S.C.Carrier) (hc : S.C.add c c = S.C.zero) :
    (∃ a : S.A.Carrier, SnakeDeltaRel S c a) ∧
    (∀ a₁ a₂ : S.A.Carrier, SnakeDeltaRel S c a₁ → SnakeDeltaRel S c a₂ →
      ∃ u : S.A.Carrier, S.A.add a₁ (S.A.neg a₂) = S.A.add u u) := by
  unfold SnakeDeltaRel
  constructor
  · obtain ⟨b, hb⟩ := S.p_surj c
    have h2 : S.p.toFun (S.B.add b b) = S.C.zero := by rw [S.p.map_add, hb, hc]
    obtain ⟨a, ha⟩ := (S.exact _).1 h2
    exact ⟨a, b, hb, ha⟩
  · rintro a₁ a₂ ⟨b₁, hb₁, ha₁⟩ ⟨b₂, hb₂, ha₂⟩
    have h2 : S.p.toFun (S.B.add b₁ (S.B.neg b₂)) = S.C.zero := by
      rw [S.p.map_add, homNeg, hb₁, hb₂, S.C.add_neg]
    obtain ⟨u, hu⟩ := (S.exact _).1 h2
    refine ⟨u, S.i_inj _ _ ?_⟩
    rw [S.i.map_add, S.i.map_add, homNeg, ha₁, ha₂, hu, abNegDistrib, abAAAC]

def Ab2 : AbData where
  Carrier := Fin 2
  zero := ⟨0, by decide⟩
  add := fun a b => a + b
  neg := fun a => ⟨(2 - a.val) % 2, Nat.mod_lt _ (by decide)⟩
  add_assoc := fun a b c => Fin.eq_of_val_eq (by simp only [Fin.val_add]; omega)
  zero_add := fun a => Fin.eq_of_val_eq (by have := a.isLt; simp only [Fin.val_add]; omega)
  add_comm := fun a b => Fin.eq_of_val_eq (by simp only [Fin.val_add]; omega)
  add_neg := fun a => Fin.eq_of_val_eq (by have := a.isLt; simp only [Fin.val_add]; omega)

def Ab4 : AbData where
  Carrier := Fin 4
  zero := ⟨0, by decide⟩
  add := fun a b => a + b
  neg := fun a => ⟨(4 - a.val) % 4, Nat.mod_lt _ (by decide)⟩
  add_assoc := fun a b c => Fin.eq_of_val_eq (by simp only [Fin.val_add]; omega)
  zero_add := fun a => Fin.eq_of_val_eq (by have := a.isLt; simp only [Fin.val_add]; omega)
  add_comm := fun a b => Fin.eq_of_val_eq (by simp only [Fin.val_add]; omega)
  add_neg := fun a => Fin.eq_of_val_eq (by have := a.isLt; simp only [Fin.val_add]; omega)

def Ab22 : AbData where
  Carrier := Fin 2 × Fin 2
  zero := (Ab2.zero, Ab2.zero)
  add := fun x y => (x.1 + y.1, x.2 + y.2)
  neg := fun x => (Ab2.neg x.1, Ab2.neg x.2)
  add_assoc := fun x y z => Prod.ext (Ab2.add_assoc x.1 y.1 z.1) (Ab2.add_assoc x.2 y.2 z.2)
  zero_add := fun x => Prod.ext (Ab2.zero_add x.1) (Ab2.zero_add x.2)
  add_comm := fun x y => Prod.ext (Ab2.add_comm x.1 y.1) (Ab2.add_comm x.2 y.2)
  add_neg := fun x => Prod.ext (Ab2.add_neg x.1) (Ab2.add_neg x.2)

def AbU : AbData where
  Carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_comm := fun _ _ => rfl
  add_neg := fun _ => rfl

def qzeroHom (A B : AbData) : AbHom A B :=
  ⟨fun _ => B.zero, fun _ _ => (B.zero_add B.zero).symm⟩

def qidHom (A : AbData) : AbHom A A :=
  ⟨fun x => x, fun _ _ => rfl⟩

def qiNs (a : Fin 2) : Fin 4 := ⟨2 * a.val, by have := a.isLt; omega⟩

def qpNs (b : Fin 4) : Fin 2 := ⟨b.val % 2, Nat.mod_lt _ (by decide)⟩

def qSns : ShortExactSeq where
  A := Ab2
  B := Ab4
  C := Ab2
  i := ⟨qiNs, fun (a b : Fin 2) => Fin.eq_of_val_eq (by
      show (qiNs (a + b)).val = (qiNs a + qiNs b).val
      simp only [qiNs, Fin.val_add]; omega)⟩
  p := ⟨qpNs, fun (a b : Fin 4) => Fin.eq_of_val_eq (by
      show (qpNs (a + b)).val = (qpNs a + qpNs b).val
      simp only [qpNs, Fin.val_add]; omega)⟩
  i_inj := fun (a₁ a₂ : Fin 2) (h : qiNs a₁ = qiNs a₂) => Fin.eq_of_val_eq (by
      have h' : 2 * a₁.val = 2 * a₂.val := congrArg Fin.val h
      omega)
  p_surj := fun (c : Fin 2) => ⟨(⟨c.val, by have := c.isLt; omega⟩ : Fin 4),
      Fin.eq_of_val_eq (show c.val % 2 = c.val by have := c.isLt; omega)⟩
  exact := fun (b : Fin 4) => by
    have hb := b.isLt
    constructor
    · intro h
      have h' : b.val % 2 = 0 := congrArg Fin.val h
      exact ⟨(⟨b.val / 2, by omega⟩ : Fin 2),
        Fin.eq_of_val_eq (show 2 * (b.val / 2) = b.val by omega)⟩
    · rintro ⟨a, rfl⟩
      have ha := a.isLt
      exact Fin.eq_of_val_eq (show (2 * a.val) % 2 = 0 by omega)

def qSsp : ShortExactSeq where
  A := Ab2
  B := Ab22
  C := Ab2
  i := ⟨fun (a : Fin 2) => ((a, Ab2.zero) : Fin 2 × Fin 2), fun _ _ => rfl⟩
  p := ⟨fun (b : Fin 2 × Fin 2) => b.2, fun _ _ => rfl⟩
  i_inj := fun _ _ h => congrArg Prod.fst h
  p_surj := fun (c : Fin 2) => ⟨((Ab2.zero, c) : Fin 2 × Fin 2), rfl⟩
  exact := fun (b : Fin 2 × Fin 2) => by
    constructor
    · intro h
      exact ⟨b.1, Prod.ext rfl h.symm⟩
    · rintro ⟨a, rfl⟩
      rfl

def qStr : ShortExactSeq where
  A := Ab4
  B := Ab4
  C := AbU
  i := qidHom Ab4
  p := qzeroHom Ab4 AbU
  i_inj := fun _ _ h => h
  p_surj := fun _ => ⟨Ab4.zero, rfl⟩
  exact := fun b => ⟨fun _ => ⟨b, rfl⟩, fun _ => rfl⟩

def qDz (obj : Fin 2 → Nat → AbData) : BoundedDoubleCx 1 where
  obj := obj
  dv := fun α n => qzeroHom (obj α (n + 1)) (obj α n)
  dh := fun α n => qzeroHom (obj α.succ (n + 1)) (obj α.castSucc n)
  dv_comp := fun _ _ _ => rfl
  dh_comp := fun k hk _ _ => absurd hk (by omega)
  anticomm := fun α n _ => (obj α.castSucc n).zero_add _

def qDns : BoundedDoubleCx 1 where
  obj := fun _ _ => Ab2
  dv := fun _ _ => qzeroHom Ab2 Ab2
  dh := fun _ _ => qidHom Ab2
  dv_comp := fun _ _ _ => rfl
  dh_comp := fun k hk _ _ => absurd hk (by omega)
  anticomm := fun _ _ _ => Ab2.zero_add _

def qobjTr : Fin 2 → Nat → AbData := fun _ n => if n = 1 then Ab2 else AbU

theorem qsnsRel (x : Fin 2) : SnakeDeltaRel qSns x x := by
  have hx := x.isLt
  unfold SnakeDeltaRel
  exact ⟨(⟨x.val, by omega⟩ : Fin 4), Fin.eq_of_val_eq (show x.val % 2 = x.val by omega),
    Fin.eq_of_val_eq (show 2 * x.val = (x.val + x.val) % 4 by omega)⟩

theorem qsspRel (x : Fin 2) : SnakeDeltaRel qSsp x Ab2.zero := by
  have hx := x.isLt
  unfold SnakeDeltaRel
  exact ⟨((Ab2.zero, x) : Fin 2 × Fin 2), rfl,
    Prod.ext rfl (Fin.eq_of_val_eq (show 0 = (x.val + x.val) % 2 by omega))⟩

theorem qstrRel : SnakeDeltaRel qStr () Ab4.zero := by
  unfold SnakeDeltaRel
  exact ⟨Ab4.zero, rfl, rfl⟩

theorem qDz_totD (obj : Fin 2 → Nat → AbData) (n : Nat) (x : TotCarrier (qDz obj) (n + 1)) :
    totD (qDz obj) n x = totZero (qDz obj) n := by
  funext α
  simp only [totD, totZero]
  split
  · exact (obj α n).zero_add _
  · rfl

theorem qDz_nontriv (obj : Fin 2 → Nat → AbData) (n : Nat) (x : TotCarrier (qDz obj) (n + 1))
    (hx : x ⟨0, by decide⟩ ≠ (obj ⟨0, by decide⟩ (n + 1)).zero) :
    ¬ TotHomologyTrivial (qDz obj) n := by
  intro h
  obtain ⟨y, hy⟩ := h x (qDz_totD obj n x)
  exact hx (congrFun (hy.symm.trans (qDz_totD obj (n + 1) y)) ⟨0, by decide⟩)

theorem qone_ne : (⟨1, by decide⟩ : Fin 2) ≠ Ab2.zero :=
  fun h => absurd (congrArg Fin.val h) (by decide)

theorem qdnsTriv (n : Nat) : TotHomologyTrivial qDns n := by
  simp only [TotHomologyTrivial, IsTotCycle, IsTotBoundary]
  intro x hx
  have h0 := congrFun hx ⟨0, by decide⟩
  rw [qT0, qZ0] at h0
  refine ⟨fun _ => x ⟨0, by decide⟩, qext qDns (n + 1) _ _ ?_ ?_⟩
  · exact Ab2.zero_add (x ⟨0, by decide⟩)
  · exact ((Ab2.zero_add (x ⟨1, by decide⟩)).symm.trans h0).symm

end OMA.H67051

open OMA.H67051

theorem OMA.solution : type_of% @OMA.S_mo_67051.main := by
  refine ⟨fun N D => ⟨fun n x => qpart1a N D n x, fun hdh n x => qpart1b N D hdh n x⟩,
    fun D n => qpart2 D n, fun S c hc => qpart3a S c hc, ?_⟩
  refine ⟨qSns, qSsp, qStr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    qDns, qDz (fun _ _ => Ab2), qDz qobjTr,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl,
    ⟨rfl, rfl, fun x => qsnsRel x⟩, ⟨rfl, rfl, fun x => qsspRel x⟩,
    ⟨rfl, rfl, fun _ => ⟨Ab4.zero, qstrRel, rfl⟩⟩,
    qdnsTriv,
    ⟨qDz_nontriv _ 0 (fun _ => (⟨1, by decide⟩ : Fin 2)) qone_ne,
      qDz_nontriv _ 1 (fun _ => (⟨1, by decide⟩ : Fin 2)) qone_ne⟩,
    qDz_nontriv _ 0 (fun _ => (⟨1, by decide⟩ : Fin 2)) qone_ne⟩
