import OMAStatements.S_mo_326029
import Mathlib

-- Problem: mo-326029
-- Upstream: https://mathoverflow.net/questions/326029
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.S_mo_326029.Pf

theorem hom_ext {X Y : SSet} {f g : SSetHom X Y} (h : ∀ n x, f.toFun n x = g.toFun n x) : f = g := by
  cases f with | mk a ha =>
  cases g with | mk b hb =>
  have : a = b := by funext n x; exact h n x
  subst this; rfl

theorem mm_ext {m n : Nat} {f g : MonoMap m n} (h : ∀ i, (f.toFun i).val = (g.toFun i).val) : f = g := by
  cases f with | mk a ha =>
  cases g with | mk b hb =>
  have : a = b := by funext i; exact Fin.ext (h i)
  subst this; rfl

theorem ns_ext {P : Poset} {n : Nat} {s t : NerveSimplex P n} (h : ∀ i, s.vertex i = t.vertex i) : s = t := by
  cases s with | mk a ha =>
  cases t with | mk b hb =>
  have : a = b := by funext i; exact h i
  subst this; rfl

theorem lim_ext {F : InvTower} {k : Nat} {s t : LimSimplex F k} (h : ∀ i, s.val i = t.val i) : s = t := by
  cases s with | mk a ha =>
  cases t with | mk b hb =>
  have : a = b := by funext i; exact h i
  subst this; rfl

theorem sub_ext {n : Nat} {s t : NonemptySubset n} (h : ∀ i, s.mem i = t.mem i) : s = t := by
  cases s with | mk a ha =>
  cases t with | mk b hb =>
  have : a = b := by funext i; exact h i
  subst this; rfl

theorem map_map (X : SSet) {l m n : Nat} (g : MonoMap m n) (f : MonoMap l m) (x : X.obj n) :
    X.map f (X.map g x) = X.map (monoComp g f) x := (X.map_comp g f x).symm

theorem fin1 (i j : Fin (0 + 1)) : i = j := by apply Fin.ext; omega

/-! vertices of Ex -/

def pt : NonemptySubset 0 := ⟨fun _ => true, ⟨⟨0, by omega⟩, rfl⟩⟩

theorem eq_pt (s : NonemptySubset 0) : s = pt := by
  apply sub_ext
  intro i
  obtain ⟨j, hj⟩ := s.nonempty
  rw [fin1 i j, hj]; rfl

def cst {P : Poset} (p : P.carrier) : NerveSimplex P 0 := ⟨fun _ => p, fun _ => P.le_refl p⟩

def ptS : NerveSimplex (SdPoset 0) 0 := cst (P := SdPoset 0) pt

def ev (X : SSet) (φ : (Ex X).obj 0) : X.obj 0 := SSetHom.toFun φ 0 ptS

theorem ev_unit (X : SSet) (x : X.obj 0) : ev X ((exUnit X).toFun 0 x) = x := by
  refine Eq.trans ?_ (X.map_id 0 x)
  show X.map _ x = X.map _ x
  congr 1
  apply mm_ext; intro i; exact congrArg _ (fin1 _ _)

theorem ex0 (X : SSet) (φ : (Ex X).obj 0) : φ = (exUnit X).toFun 0 (ev X φ) := by
  apply hom_ext
  intro n s
  refine Eq.trans ?_ (SSetHom.naturality φ _ ptS)
  congr 1
  apply ns_ext
  intro i
  exact eq_pt _

theorem ex0_ext (X : SSet) (φ ψ : (Ex X).obj 0) (h : ev X φ = ev X ψ) : φ = ψ := by
  rw [ex0 X φ, ex0 X ψ, h]

def full : NonemptySubset 1 := ⟨fun _ => true, ⟨⟨0, by omega⟩, rfl⟩⟩

def edgeA (A : NonemptySubset 1) : NerveSimplex (SdPoset 1) 1 where
  vertex := fun i => if i.val = 0 then A else full
  mono := by
    intro a b hab
    by_cases hb : b.val = 0
    · have ha : a.val = 0 := by omega
      simp only [ha, hb]
      exact (SdPoset 1).le_refl _
    · simp only [hb]
      intro i _
      rfl

theorem edgeFull (X : SSet) (e : SSetHom (Sd 1) X) (A : NonemptySubset 1) :
    EdgeRel X (e.toFun 0 (cst (P := SdPoset 1) A)) (e.toFun 0 (cst (P := SdPoset 1) full)) := by
  refine ⟨e.toFun 1 (edgeA A), ?_, ?_⟩
  · refine (e.naturality _ (edgeA A)).symm.trans ?_
    refine congrArg (e.toFun 0) (ns_ext (P := SdPoset 1) ?_)
    intro i
    have : i = ⟨0, by omega⟩ := fin1 _ _
    subst this
    rfl
  · refine (e.naturality _ (edgeA A)).symm.trans ?_
    refine congrArg (e.toFun 0) (ns_ext (P := SdPoset 1) ?_)
    intro i
    have : i = ⟨0, by omega⟩ := fin1 _ _
    subst this
    rfl

theorem ev_edge (X : SSet) (φ ψ : (Ex X).obj 0) (h : EdgeRel (Ex X) φ ψ) :
    Quot.mk (EdgeRel X) (ev X φ) = Quot.mk (EdgeRel X) (ev X ψ) := by
  obtain ⟨e, h1, h2⟩ := h
  subst h1; subst h2
  exact (Quot.sound (edgeFull X e ((sdPosetMap (faceMono ⟨1, by decide⟩)).toFun pt))).trans
    (Quot.sound (edgeFull X e ((sdPosetMap (faceMono ⟨0, by decide⟩)).toFun pt))).symm

theorem pi_lift {X Y : SSet} (f : X.obj 0 → Y.obj 0)
    (h : ∀ u v, EdgeRel X u v → Quot.mk (EdgeRel Y) (f u) = Quot.mk (EdgeRel Y) (f v))
    {u v : X.obj 0} (huv : Quot.mk (EdgeRel X) u = Quot.mk (EdgeRel X) v) :
    Quot.mk (EdgeRel Y) (f u) = Quot.mk (EdgeRel Y) (f v) :=
  congrArg (Quot.lift (fun x => Quot.mk (EdgeRel Y) (f x)) h) huv

def rr (X : SSet) : (m : Nat) → (ExIter m X).obj 0 → X.obj 0
  | 0, x => x
  | m + 1, φ => rr X m (ev (ExIter m X) φ)

theorem rr_edge (X : SSet) : ∀ (m : Nat) (u v : (ExIter m X).obj 0), EdgeRel (ExIter m X) u v →
    Quot.mk (EdgeRel X) (rr X m u) = Quot.mk (EdgeRel X) (rr X m v)
  | 0, _, _, h => Quot.sound h
  | m + 1, u, v, h => pi_lift (rr X m) (rr_edge X m) (ev_edge (ExIter m X) u v h)

def rInf (X : SSet) : (ExInf X).obj 0 → X.obj 0 :=
  Quot.lift (fun p => rr X p.1 p.2) (by
    intro a b hab
    cases hab with
    | step k x => exact (congrArg (rr X k) (ev_unit (ExIter k X) x)).symm)

theorem rInf_edge (X : SSet) (a b : (ExInf X).obj 0) (h : EdgeRel (ExInf X) a b) :
    Quot.mk (EdgeRel X) (rInf X a) = Quot.mk (EdgeRel X) (rInf X b) := by
  obtain ⟨e, h1, h2⟩ := h
  subst h1; subst h2
  induction e using Quot.ind with
  | _ p => exact rr_edge X p.1 _ _ ⟨p.2, rfl, rfl⟩

theorem rInf_unit (X : SSet) (q : (ExInf X).obj 0) : q = (exInfUnit X).toFun 0 (rInf X q) := by
  induction q using Quot.ind with
  | _ p =>
    obtain ⟨m, x⟩ := p
    induction m with
    | zero => rfl
    | succ m ih =>
      refine Eq.trans ?_ (ih (ev (ExIter m X) x))
      refine Eq.trans ?_ (Quot.sound (ExInfRel.step m (ev (ExIter m X) x))).symm
      exact congrArg (fun z => Quot.mk (ExInfRel X 0) ⟨m + 1, z⟩) (ex0 (ExIter m X) x)

theorem part2 (X : SSet) : IsPi0Bijection (exInfUnit X) := by
  constructor
  · intro a b h
    induction a using Quot.ind with
    | _ u =>
    induction b using Quot.ind with
    | _ v => exact pi_lift (X := ExInf X) (rInf X) (rInf_edge X) h
  · intro y
    induction y using Quot.ind with
    | _ q => exact ⟨Quot.mk _ (rInf X q), congrArg (Quot.mk _) (rInf_unit X q).symm⟩

/-! nerves are fibrant -/

theorem face_val {m : Nat} (j : Fin (m + 2)) (l : Fin (m + 1)) :
    ((faceMono j).toFun l).val = if l.val < j.val then l.val else l.val + 1 := by
  unfold faceMono
  dsimp only
  split <;> rfl

theorem face_pre {m : Nat} (j k : Fin (m + 2)) (h : j.val ≠ k.val) : ∃ l, (faceMono j).toFun l = k := by
  by_cases hk : k.val < j.val
  · refine ⟨⟨k.val, by omega⟩, Fin.ext ?_⟩
    rw [face_val]; simp only; split <;> omega
  · refine ⟨⟨k.val - 1, by omega⟩, Fin.ext ?_⟩
    rw [face_val]; simp only; split <;> omega

theorem pick (m i a b : Nat) (h : 1 ≤ m ∨ a = i ∨ b = i ∨ a = b) :
    ∃ j : Fin (m + 3), j.val ≠ i ∧ j.val ≠ a ∧ j.val ≠ b := by
  by_cases h0 : 0 ≠ i ∧ 0 ≠ a ∧ 0 ≠ b
  · exact ⟨⟨0, by omega⟩, h0⟩
  by_cases h1 : 1 ≠ i ∧ 1 ≠ a ∧ 1 ≠ b
  · exact ⟨⟨1, by omega⟩, h1⟩
  by_cases h2 : 2 ≠ i ∧ 2 ≠ a ∧ 2 ≠ b
  · exact ⟨⟨2, by omega⟩, h2⟩
  exact ⟨⟨3, by omega⟩, by simp only; omega⟩

theorem wd_lt {P : Poset} {m : Nat} {i : Fin (m + 3)} (h : InnerHorn (nerve P) m i)
    (a b : Fin (m + 3)) (ha : a ≠ i) (hb : b ≠ i) (hab : a.val < b.val) (l l' : Fin (m + 2))
    (hl : (faceMono a).toFun l = (faceMono b).toFun l') :
    (h.faces a ha).vertex l = (h.faces b hb).vertex l' := by
  have hv := congrArg Fin.val hl
  rw [face_val, face_val] at hv
  have hc := h.compat a b hab ha hb
  have hc2 : ∀ t : Fin (m + 1), (h.faces b hb).vertex ((faceMono ⟨a.val, by omega⟩).toFun t) =
      (h.faces a ha).vertex ((faceMono ⟨b.val - 1, by omega⟩).toFun t) :=
    fun t => congrArg (fun s : NerveSimplex P m => s.vertex t) hc
  have key : ∃ t : Fin (m + 1), (faceMono (⟨a.val, by omega⟩ : Fin (m + 2))).toFun t = l' ∧
      (faceMono (⟨b.val - 1, by omega⟩ : Fin (m + 2))).toFun t = l := by
    by_cases h1 : l'.val < a.val
    · refine ⟨⟨l'.val, by omega⟩, Fin.ext ?_, Fin.ext ?_⟩
      · rw [face_val]; simp only; split <;> omega
      · rw [face_val]; simp only; split at hv <;> split at hv <;> split <;> omega
    · have hne : l'.val ≠ a.val := by
        split at hv <;> split at hv <;> omega
      refine ⟨⟨l'.val - 1, by omega⟩, Fin.ext ?_, Fin.ext ?_⟩
      · rw [face_val]; simp only; split <;> omega
      · rw [face_val]; simp only; split at hv <;> split at hv <;> split <;> omega
  obtain ⟨t, h1, h2⟩ := key
  have := hc2 t
  rw [h1, h2] at this
  exact this.symm

theorem wd {P : Poset} {m : Nat} {i : Fin (m + 3)} (h : InnerHorn (nerve P) m i)
    (a b : Fin (m + 3)) (ha : a ≠ i) (hb : b ≠ i) (l l' : Fin (m + 2))
    (hl : (faceMono a).toFun l = (faceMono b).toFun l') :
    (h.faces a ha).vertex l = (h.faces b hb).vertex l' := by
  rcases Nat.lt_trichotomy a.val b.val with hab | hab | hab
  · exact wd_lt h a b ha hb hab l l' hl
  · have : a = b := Fin.ext hab
    subst this
    have hv := congrArg Fin.val hl
    rw [face_val, face_val] at hv
    have : l = l' := by
      apply Fin.ext
      split at hv <;> split at hv <;> omega
    rw [this]
  · exact (wd_lt h b a hb ha hab l' l hl.symm).symm

theorem filler {P : Poset} {m : Nat} {i : Fin (m + 3)} (h : InnerHorn (nerve P) m i) :
    ∃ σ : (nerve P).obj (m + 2), ∀ (j : Fin (m + 3)) (hj : j ≠ i),
      (nerve P).map (faceMono j) σ = h.faces j hj := by
  have ex : ∀ k : Fin (m + 3), ∃ v : P.carrier, ∀ (j : Fin (m + 3)) (hj : j ≠ i) (l : Fin (m + 2)),
      (faceMono j).toFun l = k → (h.faces j hj).vertex l = v := by
    intro k
    obtain ⟨j, hj1, hj2, _⟩ := pick m i.val k.val k.val (by simp)
    obtain ⟨l, hl⟩ := face_pre j k hj2
    have hj : j ≠ i := fun e => hj1 (congrArg Fin.val e)
    exact ⟨(h.faces j hj).vertex l, fun j' hj' l' hl' => wd h j' j hj' hj l' l (hl'.trans hl.symm)⟩
  obtain ⟨f, hf⟩ : ∃ f : Fin (m + 3) → P.carrier, ∀ (k : Fin (m + 3)) (j : Fin (m + 3)) (hj : j ≠ i)
      (l : Fin (m + 2)), (faceMono j).toFun l = k → (h.faces j hj).vertex l = f k :=
    ⟨fun k => Classical.choose (ex k), fun k => Classical.choose_spec (ex k)⟩
  have A : ∀ a b : Fin (m + 3), a.val ≤ b.val → (1 ≤ m ∨ a.val = i.val ∨ b.val = i.val ∨ a.val = b.val) →
      P.le (f a) (f b) := by
    intro a b hab hc
    obtain ⟨j, hj1, hj2, hj3⟩ := pick m i.val a.val b.val hc
    have hj : j ≠ i := fun e => hj1 (congrArg Fin.val e)
    obtain ⟨l, hl⟩ := face_pre j a hj2
    obtain ⟨l', hl'⟩ := face_pre j b hj3
    rw [← hf a j hj l hl, ← hf b j hj l' hl']
    apply (h.faces j hj).mono
    have e1 := congrArg Fin.val hl
    have e2 := congrArg Fin.val hl'
    rw [face_val] at e1 e2
    split at e1 <;> split at e2 <;> omega
  refine ⟨⟨f, ?_⟩, ?_⟩
  · intro a b hab
    by_cases hc : 1 ≤ m ∨ a.val = i.val ∨ b.val = i.val ∨ a.val = b.val
    · exact A a b hab hc
    · have h1 := h.inner_low
      have h2 := h.inner_high
      exact P.le_trans (A a i (by omega) (by simp)) (A i b (by omega) (by simp))
  · intro j hj
    apply ns_ext
    intro l
    exact (hf _ j hj l rfl).symm

theorem nerve_qc (P : Poset) : IsQuasiCategory (nerve P) := fun _ _ h => filler h

theorem faces_eq {Q : Poset} {m : Nat} (i : Fin (m + 3)) (s t : (nerve Q).obj (m + 2))
    (h : ∀ j : Fin (m + 3), j ≠ i → (nerve Q).map (faceMono j) s = (nerve Q).map (faceMono j) t) : s = t := by
  apply ns_ext
  intro k
  obtain ⟨j, hj1, hj2, _⟩ := pick m i.val k.val k.val (by simp)
  obtain ⟨l, hl⟩ := face_pre j k hj2
  have hj : j ≠ i := fun e => hj1 (congrArg Fin.val e)
  have := congrArg (fun s : NerveSimplex Q (m + 1) => s.vertex l) (h j hj)
  change NerveSimplex.vertex s ((faceMono j).toFun l) = NerveSimplex.vertex t ((faceMono j).toFun l) at this
  rw [hl] at this
  exact this

theorem iso_const {Q : Poset} (e : NerveSimplex Q 1) (h : IsIso1 (nerve Q) e) (i : Fin 2) :
    e.vertex i = e.vertex ⟨0, by omega⟩ := by
  obtain ⟨e', α, β, h1, h2, h3, _⟩ := h
  have a0 : NerveSimplex.vertex α ⟨0, by omega⟩ = e.vertex ⟨0, by omega⟩ :=
    congrArg (fun s : NerveSimplex Q 1 => s.vertex ⟨0, by omega⟩) h1
  have a1 : NerveSimplex.vertex α ⟨1, by omega⟩ = e.vertex ⟨1, by omega⟩ :=
    congrArg (fun s : NerveSimplex Q 1 => s.vertex ⟨1, by omega⟩) h1
  have a2 : NerveSimplex.vertex α ⟨2, by omega⟩ = e.vertex ⟨0, by omega⟩ :=
    congrArg (fun s : NerveSimplex Q 1 => s.vertex ⟨1, by omega⟩) h3
  have l1 : Q.le (e.vertex ⟨0, by omega⟩) (e.vertex ⟨1, by omega⟩) := e.mono (by simp)
  have l2 : Q.le (e.vertex ⟨1, by omega⟩) (e.vertex ⟨0, by omega⟩) := by
    rw [← a1, ← a2]; exact NerveSimplex.mono α (by simp)
  have hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
    have := i.isLt
    rcases Nat.lt_or_ge i.val 1 with h | h
    · left; apply Fin.ext; simp only; omega
    · right; apply Fin.ext; simp only; omega
  rcases hi with hi | hi
  · rw [hi]
  · rw [hi]; exact Q.le_antisymm l2 l1

theorem nerve_fib {P Q : Poset} (p : SSetHom (nerve P) (nerve Q)) : IsJoyalFibration p := by
  constructor
  · intro m i h τ hτ
    obtain ⟨σ, hσ⟩ := filler h
    refine ⟨σ, ?_, hσ⟩
    apply faces_eq i
    intro j hj
    rw [← p.naturality, hσ j hj, hτ j hj]
  · intro x e he hx
    have hv : ∀ i j, NerveSimplex.vertex x i = NerveSimplex.vertex x j := fun i j => congrArg _ (fin1 i j)
    refine ⟨(nerve P).map (toZeroMono 1) x, ⟨(nerve P).map (toZeroMono 1) x, (nerve P).map (toZeroMono 2) x,
      (nerve P).map (toZeroMono 2) x, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
    · exact ns_ext fun i => hv _ _
    · rw [p.naturality, ← hx]
      exact ns_ext fun i => (iso_const e he i).symm

/-! limits: vertices -/

theorem lim_vertex (F : InvTower) (w : (towerLim (exInfTower F)).obj 0) :
    ∃ y : (towerLim F).obj 0, w = (exInfLimMap F).toFun 0 ((exInfUnit (towerLim F)).toFun 0 y) := by
  have hy : ∀ n, (F.proj n).toFun 0 (rInf (F.obj (n+1)) (LimSimplex.val w (n+1))) =
      rInf (F.obj n) (LimSimplex.val w n) := by
    intro n
    have h := LimSimplex.compat w n
    have h2 := congrArg (rInf (F.obj n)) h
    refine Eq.trans ?_ h2
    have h3 := rInf_unit (F.obj (n+1)) (LimSimplex.val w (n+1))
    exact (congrArg (fun z => rInf (F.obj n) ((ExInfMap (F.proj n)).toFun 0 z)) h3).symm
  refine ⟨⟨fun n => rInf (F.obj n) (LimSimplex.val w n), hy⟩, ?_⟩
  exact lim_ext fun n => rInf_unit (F.obj n) (LimSimplex.val w n)

theorem pi_map {X Y : SSet} (f : SSetHom X Y) {u v : X.obj 0}
    (h : Quot.mk (EdgeRel X) u = Quot.mk (EdgeRel X) v) :
    Quot.mk (EdgeRel Y) (f.toFun 0 u) = Quot.mk (EdgeRel Y) (f.toFun 0 v) := congrArg (pi0Map f) h

def toConst (X : SSet) : SSetHom X (towerLim (constTower X)) where
  toFun := fun _ x => ⟨fun _ => x, fun _ => rfl⟩
  naturality := fun _ _ => rfl

theorem const_eq (X : SSet) (w : (towerLim (constTower X)).obj 0) :
    (toConst X).toFun 0 (LimSimplex.val w 0) = w := by
  apply lim_ext
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact ih.trans (LimSimplex.compat w n).symm

theorem part3 (X : SSet) : IsPi0Bijection (exInfLimMap (constTower X)) := by
  constructor
  · intro a b h
    induction a using Quot.ind with
    | _ u =>
    induction b using Quot.ind with
    | _ v =>
      rw [rInf_unit _ u, rInf_unit _ v] at h ⊢
      generalize rInf (towerLim (constTower X)) u = u' at h ⊢
      generalize rInf (towerLim (constTower X)) v = v' at h ⊢
      have h1 := pi_map (towerLimProj (exInfTower (constTower X)) 0) h
      have h2 : Quot.mk (EdgeRel X) (LimSimplex.val u' 0) = Quot.mk (EdgeRel X) (LimSimplex.val v' 0) :=
        pi_lift (X := ExInf X) (rInf X) (rInf_edge X) h1
      have h3 := pi_map (toConst X) h2
      rw [const_eq, const_eq] at h3
      exact pi_map (exInfUnit _) h3
  · intro y
    induction y using Quot.ind with
    | _ w =>
      obtain ⟨y, hy⟩ := lim_vertex _ w
      exact ⟨Quot.mk _ ((exInfUnit _).toFun 0 y), congrArg (Quot.mk _) hy.symm⟩

/-! gluing two edges into an edge of Ex -/

def chi (b : Fin 2) {k : Nat} (s : NerveSimplex (SdPoset 1) k) : MonoMap k 1 where
  toFun := fun i => if NonemptySubset.mem (s.vertex i) b = true then ⟨1, by omega⟩ else ⟨0, by omega⟩
  mono := by
    intro x y hxy
    have := s.mono hxy b
    by_cases h : NonemptySubset.mem (s.vertex x) b = true
    · simp [h, this h]
    · simp [h]

def b0 : Fin 2 := ⟨0, by omega⟩
def b1 : Fin 2 := ⟨1, by omega⟩

theorem mem_or (s : NonemptySubset 1) (h : ¬ s.mem b0 = true) : s.mem b1 = true := by
  obtain ⟨i, hi⟩ := s.nonempty
  have : i = b0 ∨ i = b1 := by
    have := i.isLt
    rcases Nat.lt_or_ge i.val 1 with h | h
    · left; apply Fin.ext; simp only [b0]; omega
    · right; apply Fin.ext; simp only [b1]; omega
  rcases this with e | e
  · rw [e] at hi; exact absurd hi h
  · rw [e] at hi; exact hi

def d0 (Y : SSet) (f : Y.obj 1) : Y.obj 0 := Y.map (faceMono ⟨0, by decide⟩) f
def d1 (Y : SSet) (f : Y.obj 1) : Y.obj 0 := Y.map (faceMono ⟨1, by decide⟩) f

theorem map_one (Y : SSet) {k : Nat} (α : MonoMap k 1) (f : Y.obj 1) (h : ∀ i, (α.toFun i).val = 1) :
    Y.map α f = Y.map (toZeroMono k) (d0 Y f) := by
  unfold d0
  rw [map_map]
  congr 1
  apply mm_ext
  intro i
  rw [h]; rfl

def z {k : Nat} : Fin (k + 1) := ⟨0, by omega⟩

def glueF (Y : SSet) (f g : Y.obj 1) (k : Nat) (s : NerveSimplex (SdPoset 1) k) : Y.obj k :=
  if NonemptySubset.mem (s.vertex z) b0 = true then Y.map (chi b1 s) f else Y.map (chi b0 s) g

def glue (Y : SSet) (f g : Y.obj 1) (h : d0 Y f = d0 Y g) : (Ex Y).obj 1 :=
  SSetHom.mk (X := Sd 1) (Y := Y) (glueF Y f g) (by
    intro m n α s
    by_cases h0 : NonemptySubset.mem (NerveSimplex.vertex s z) b0 = true
    · have h1 : NonemptySubset.mem (NerveSimplex.vertex ((Sd 1).map α s) z) b0 = true :=
        NerveSimplex.mono s (a := z) (b := α.toFun z) (Nat.zero_le _) b0 h0
      unfold glueF
      rw [if_pos h0, if_pos h1, map_map]; rfl
    · have h01 := mem_or _ h0
      by_cases h1 : NonemptySubset.mem (NerveSimplex.vertex ((Sd 1).map α s) z) b0 = true
      · unfold glueF
        rw [if_neg h0, if_pos h1, map_map, map_one, map_one, h]
        · intro i
          have : NonemptySubset.mem (NerveSimplex.vertex s (α.toFun i)) b0 = true :=
            NerveSimplex.mono ((Sd 1).map α s) (a := z) (b := i) (Nat.zero_le _) b0 h1
          simp [monoComp, chi, this]
        · intro i
          have : NonemptySubset.mem (NerveSimplex.vertex ((Sd 1).map α s) i) b1 = true :=
            NerveSimplex.mono s (a := z) (b := α.toFun i) (Nat.zero_le _) b1 h01
          simp [chi, this]
      · unfold glueF
        rw [if_neg h0, if_neg h1, map_map]; rfl)

theorem glue_d1 (Y : SSet) (f g : Y.obj 1) (h : d0 Y f = d0 Y g) :
    d1 (Ex Y) (glue Y f g h) = (exUnit Y).toFun 0 (d1 Y f) := by
  apply ex0_ext
  rw [ev_unit]
  show glueF Y f g 0 (cst (P := SdPoset 1) ((sdPosetMap (faceMono ⟨1, by decide⟩)).toFun pt)) = _
  unfold glueF
  rw [if_pos (by decide)]
  unfold d1
  congr 1
  apply mm_ext
  intro i
  rw [fin1 i z]
  decide

theorem glue_d0 (Y : SSet) (f g : Y.obj 1) (h : d0 Y f = d0 Y g) :
    d0 (Ex Y) (glue Y f g h) = (exUnit Y).toFun 0 (d1 Y g) := by
  apply ex0_ext
  rw [ev_unit]
  show glueF Y f g 0 (cst (P := SdPoset 1) ((sdPosetMap (faceMono ⟨0, by decide⟩)).toFun pt)) = _
  unfold glueF
  rw [if_neg (by decide)]
  unfold d1
  congr 1
  apply mm_ext
  intro i
  rw [fin1 i z]
  decide

def dg (Y : SSet) (x : Y.obj 0) : Y.obj 1 := Y.map (toZeroMono 1) x

theorem d0_dg (Y : SSet) (x : Y.obj 0) : d0 Y (dg Y x) = x := by
  unfold d0 dg
  rw [map_map]
  refine Eq.trans ?_ (Y.map_id 0 x)
  congr 1
  exact mm_ext fun i => congrArg Fin.val (fin1 _ _)

theorem d1_dg (Y : SSet) (x : Y.obj 0) : d1 Y (dg Y x) = x := by
  unfold d1 dg
  rw [map_map]
  refine Eq.trans ?_ (Y.map_id 0 x)
  congr 1
  exact mm_ext fun i => congrArg Fin.val (fin1 _ _)

theorem last_one (s : NonemptySubset 1) (h : s.mem b1 = true) : (lastVertex s).val.val = 1 := by
  have h1 := (lastVertex s).property.2 b1 h
  have h2 := (lastVertex s).val.isLt
  have h3 : b1.val = 1 := rfl
  omega

theorem last_zero (s : NonemptySubset 1) (h : ¬ s.mem b1 = true) : (lastVertex s).val.val = 0 := by
  have h1 := (lastVertex s).property.1
  have h2 := (lastVertex s).val.isLt
  rcases Nat.lt_or_ge (lastVertex s).val.val 1 with h3 | h3
  · omega
  · have : (lastVertex s).val = b1 := by apply Fin.ext; simp only [b1]; omega
    rw [this] at h1
    exact absurd h1 h

theorem unit_glue (Y : SSet) (e g : Y.obj 1) (hg : g = dg Y (d0 Y e)) (h : d0 Y e = d0 Y g) :
    (exUnit Y).toFun 1 e = glue Y e g h := by
  apply hom_ext
  intro k s
  show Y.map _ e = glueF Y e g k s
  unfold glueF
  by_cases h0 : NonemptySubset.mem (NerveSimplex.vertex s z) b0 = true
  · rw [if_pos h0]
    congr 1
    apply mm_ext
    intro i
    show (lastVertex (NerveSimplex.vertex s i)).val.val = _
    by_cases h1 : NonemptySubset.mem (NerveSimplex.vertex s i) b1 = true
    · rw [last_one _ h1]; simp [chi, h1]
    · rw [last_zero _ h1]; simp [chi, h1]
  · rw [if_neg h0, hg, map_one]
    · unfold dg
      rw [map_map]; rfl
    · intro i
      exact last_one _ (NerveSimplex.mono s (a := z) (b := i) (Nat.zero_le _) b1 (mem_or _ h0))

theorem nat_d0 {X Y : SSet} (φ : SSetHom X Y) (f : X.obj 1) : φ.toFun 0 (d0 X f) = d0 Y (φ.toFun 1 f) :=
  φ.naturality _ _
theorem nat_d1 {X Y : SSet} (φ : SSetHom X Y) (f : X.obj 1) : φ.toFun 0 (d1 X f) = d1 Y (φ.toFun 1 f) :=
  φ.naturality _ _
theorem nat_dg {X Y : SSet} (φ : SSetHom X Y) (f : X.obj 0) : φ.toFun 1 (dg X f) = dg Y (φ.toFun 0 f) :=
  φ.naturality _ _

theorem map_glue {X Y : SSet} (φ : SSetHom X Y) (f g : X.obj 1) (h : d0 X f = d0 X g)
    (f' g' : Y.obj 1) (hf : φ.toFun 1 f = f') (hg : φ.toFun 1 g = g') (h' : d0 Y f' = d0 Y g') :
    (ExMap φ).toFun 1 (glue X f g h) = glue Y f' g' h' := by
  subst hf; subst hg
  apply hom_ext
  intro k s
  show φ.toFun k (glueF X f g k s) = glueF Y _ _ k s
  unfold glueF
  split <;> exact φ.naturality _ _

theorem unit_nat {X Y : SSet} (φ : SSetHom X Y) (n : Nat) (x : X.obj n) :
    (ExMap φ).toFun n ((exUnit X).toFun n x) = (exUnit Y).toFun n (φ.toFun n x) := by
  apply hom_ext
  intro k s
  exact φ.naturality _ _

def uk (X : SSet) : (m : Nat) → SSetHom X (ExIter m X)
  | 0 => ssetId X
  | m + 1 => ssetComp (exUnit (ExIter m X)) (uk X m)

theorem uk_nat {X Y : SSet} (φ : SSetHom X Y) (r : Nat) (x : X.obj r) : ∀ m,
    (ExIterMap m φ).toFun r ((uk X m).toFun r x) = (uk Y m).toFun r (φ.toFun r x)
  | 0 => rfl
  | m + 1 => (unit_nat (ExIterMap m φ) r _).trans (congrArg _ (uk_nat φ r x m))

theorem uk_quot (X : SSet) (r : Nat) (x : X.obj r) : ∀ m,
    Quot.mk (ExInfRel X r) ⟨m, (uk X m).toFun r x⟩ = Quot.mk (ExInfRel X r) ⟨0, x⟩
  | 0 => rfl
  | m + 1 => (Quot.sound (ExInfRel.step m _)).symm.trans (uk_quot X r x m)

theorem iter_comp {X Y : SSet} (f : SSetHom X Y) (g : SSetHom Y X)
    (h : ∀ r x, g.toFun r (f.toFun r x) = x) : ∀ (m r : Nat) (x : (ExIter m X).obj r),
    (ExIterMap m g).toFun r ((ExIterMap m f).toFun r x) = x
  | 0, r, x => h r x
  | m + 1, _, x => hom_ext fun k s => iter_comp f g h m k (SSetHom.toFun x k s)

def lift1 (X : SSet) (r : Nat) (x : (Ex X).obj r) : (k : Nat) → (ExIter (k + 1) X).obj r
  | 0 => x
  | k + 1 => (exUnit (ExIter (k + 1) X)).toFun r (lift1 X r x k)

theorem lift1_map (X : SSet) {m n : Nat} (α : MonoMap m n) (x : (Ex X).obj n) : ∀ k,
    (ExIter (k+1) X).map α (lift1 X n x k) = lift1 X m ((Ex X).map α x) k
  | 0 => rfl
  | k + 1 => ((exUnit (ExIter (k+1) X)).naturality α _).symm.trans (congrArg _ (lift1_map X α x k))

theorem lift1_nat {X Y : SSet} (φ : SSetHom X Y) (r : Nat) (x : (Ex X).obj r) : ∀ k,
    (ExIterMap (k+1) φ).toFun r (lift1 X r x k) = lift1 Y r ((ExMap φ).toFun r x) k
  | 0 => rfl
  | k + 1 => (unit_nat (ExIterMap (k+1) φ) r _).trans (congrArg _ (lift1_nat φ r x k))

theorem lift1_unit (X : SSet) (r : Nat) (x : X.obj r) : ∀ k,
    lift1 X r ((exUnit X).toFun r x) k = (uk X (k+1)).toFun r x
  | 0 => rfl
  | k + 1 => congrArg ((exUnit (ExIter (k+1) X)).toFun r) (lift1_unit X r x k)

/-! the tower -/

def zle (a b : Nat) : Prop := a = b ∨ (a % 2 = 0 ∧ (b = a + 1 ∨ a = b + 1))

def Z (n : Nat) : FinPoset where
  carrier := Fin (2 * n + 1)
  le := fun a b => zle a.val b.val
  le_refl := fun _ => Or.inl rfl
  le_trans := by intro x y w h1 h2; unfold zle at *; omega
  le_antisymm := by intro x y h1 h2; apply Fin.ext; unfold zle at *; omega
  card := 2 * n + 1
  toFin := fun x => x
  fromFin := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def zp (n : Nat) : PosetHom (Z (n+1)).toPoset (Z n).toPoset where
  toFun := fun (a : Fin (2 * (n+1) + 1)) => (⟨min a.val (2 * n), by omega⟩ : Fin (2 * n + 1))
  mono := by
    intro (x : Fin _) (y : Fin _) h
    change zle x.val y.val at h
    show zle (min x.val (2*n)) (min y.val (2*n))
    unfold zle at *; omega

def zi (n : Nat) : PosetHom (Z n).toPoset (Z (n+1)).toPoset where
  toFun := fun (a : Fin (2 * n + 1)) => (⟨a.val, by omega⟩ : Fin (2 * (n+1) + 1))
  mono := fun h => h

def T : InvTower where
  obj := fun n => nerve (Z n).toPoset
  proj := fun n => nerveMap (zp n)

def vx (n a : Nat) (h : a < 2 * n + 1) : (T.obj n).obj 0 := cst (P := (Z n).toPoset) (⟨a, h⟩ : Fin (2 * n + 1))

def ed (n a b : Nat) (ha : a < 2 * n + 1) (hb : b < 2 * n + 1) (h : zle a b) : (T.obj n).obj 1 :=
  NerveSimplex.mk (P := (Z n).toPoset)
    (fun i => if i.val = 0 then (⟨a, ha⟩ : Fin (2 * n + 1)) else (⟨b, hb⟩ : Fin (2 * n + 1)))
    (by
      intro x y hxy
      by_cases hy : y.val = 0
      · have hx : x.val = 0 := by omega
        simp only [hx, hy]
        exact Or.inl rfl
      · by_cases hx : x.val = 0
        · simp only [hx, hy]; exact h
        · simp only [hx, hy]; exact Or.inl rfl)

theorem ed_d1 (n a b : Nat) (ha hb h) : d1 (T.obj n) (ed n a b ha hb h) = vx n a ha := by
  apply ns_ext; intro i
  rw [fin1 i z]; rfl

theorem ed_d0 (n a b : Nat) (ha hb h) : d0 (T.obj n) (ed n a b ha hb h) = vx n b hb := by
  apply ns_ext; intro i
  rfl

theorem ed_proj (n a b : Nat) (ha hb h) (h1 : 2 * n ≤ a) (h2 : 2 * n ≤ b) :
    (T.proj n).toFun 1 (ed (n+1) a b ha hb h) = dg (T.obj n) (vx n (2*n) (by omega)) := by
  apply ns_ext; intro i
  apply Fin.ext
  show min (Fin.val (if i.val = 0 then (⟨a, ha⟩ : Fin (2 * (n+1) + 1)) else (⟨b, hb⟩ : Fin (2 * (n+1) + 1)))) (2*n) = 2 * n
  split <;> simp only <;> omega

def zig (n : Nat) : (Ex (T.obj (n+1))).obj 1 :=
  glue (T.obj (n+1)) (ed (n+1) (2*n+2) (2*n+1) (by omega) (by omega) (by unfold zle; omega))
    (ed (n+1) (2*n) (2*n+1) (by omega) (by omega) (by unfold zle; omega)) (by rw [ed_d0, ed_d0])

theorem zig_d1 (n : Nat) : d1 _ (zig n) = (exUnit _).toFun 0 (vx (n+1) (2*n+2) (by omega)) := by
  unfold zig; rw [glue_d1, ed_d1]

theorem zig_d0 (n : Nat) : d0 _ (zig n) = (exUnit _).toFun 0 (vx (n+1) (2*n) (by omega)) := by
  unfold zig; rw [glue_d0, ed_d1]

theorem zig_proj (n : Nat) : (ExMap (T.proj n)).toFun 1 (zig n) =
    (exUnit _).toFun 1 (dg (T.obj n) (vx n (2*n) (by omega))) := by
  unfold zig
  rw [map_glue (T.proj n) _ _ _ (dg (T.obj n) (vx n (2*n) (by omega))) (dg (T.obj n) (vx n (2*n) (by omega)))
    (ed_proj _ _ _ _ _ _ (by omega) (by omega)) (ed_proj _ _ _ _ _ _ (by omega) (by omega)) rfl]
  exact (unit_glue _ _ _ (by rw [d0_dg]) _).symm

theorem zl_d1 (n : Nat) : d1 _ (lift1 _ 1 (zig n) n) = (uk _ (n+1)).toFun 0 (vx (n+1) (2*n+2) (by omega)) := by
  refine (lift1_map _ _ _ n).trans ?_
  refine Eq.trans ?_ (lift1_unit _ _ _ n)
  exact congrArg (fun t => lift1 _ 0 t n) (zig_d1 n)

theorem zl_d0 (n : Nat) : d0 _ (lift1 _ 1 (zig n) n) = (uk _ (n+1)).toFun 0 (vx (n+1) (2*n) (by omega)) := by
  refine (lift1_map _ _ _ n).trans ?_
  refine Eq.trans ?_ (lift1_unit _ _ _ n)
  exact congrArg (fun t => lift1 _ 0 t n) (zig_d0 n)

theorem inc_d0 (n : Nat) (e : (ExIter (n+1) (T.obj n)).obj 1)
    (h : d0 _ e = (uk _ (n+1)).toFun 0 (vx n (2*n) (by omega))) :
    d0 _ ((ExIterMap (n+1) (nerveMap (zi n))).toFun 1 e) =
      (uk (T.obj (n+1)) (n+1)).toFun 0 (vx (n+1) (2*n) (by omega)) := by
  refine (nat_d0 _ _).symm.trans ?_
  refine (congrArg _ h).trans ?_
  exact uk_nat (nerveMap (zi n)) 0 _ (n+1)

theorem inc_d1 (n : Nat) (e : (ExIter (n+1) (T.obj n)).obj 1)
    (h : d1 _ e = (uk _ (n+1)).toFun 0 (vx n 0 (by omega))) :
    d1 _ ((ExIterMap (n+1) (nerveMap (zi n))).toFun 1 e) =
      (uk (T.obj (n+1)) (n+1)).toFun 0 (vx (n+1) 0 (by omega)) := by
  refine (nat_d1 _ _).symm.trans ?_
  refine (congrArg _ h).trans ?_
  exact uk_nat (nerveMap (zi n)) 0 _ (n+1)

def path : (n : Nat) → { e : (ExIter (n+1) (T.obj n)).obj 1 //
    d1 _ e = (uk _ (n+1)).toFun 0 (vx n 0 (by omega)) ∧
    d0 _ e = (uk _ (n+1)).toFun 0 (vx n (2*n) (by omega)) }
  | 0 => ⟨(uk _ 1).toFun 1 (dg _ (vx 0 0 (by omega))),
      (nat_d1 _ _).symm.trans (congrArg _ (d1_dg _ _)), (nat_d0 _ _).symm.trans (congrArg _ (d0_dg _ _))⟩
  | n + 1 => ⟨glue (ExIter (n+1) (T.obj (n+1)))
      ((ExIterMap (n+1) (nerveMap (zi n))).toFun 1 (path n).val) (lift1 _ 1 (zig n) n)
      ((inc_d0 n _ (path n).property.2).trans (zl_d0 n).symm),
      (glue_d1 _ _ _ _).trans (congrArg _ (inc_d1 n _ (path n).property.1)),
      (glue_d0 _ _ _ _).trans (congrArg _ (zl_d1 n))⟩

theorem zpi (n r : Nat) (x : (T.obj n).obj r) : (T.proj n).toFun r ((nerveMap (zi n)).toFun r x) = x := by
  apply ns_ext; intro i
  apply Fin.ext
  have h : Fin.val (n := 2 * n + 1) (NerveSimplex.vertex x i) < 2 * n + 1 := Fin.isLt _
  show min (Fin.val (n := 2 * n + 1) (NerveSimplex.vertex x i)) (2 * n) = Fin.val (n := 2 * n + 1) (NerveSimplex.vertex x i)
  omega

theorem path_proj (n : Nat) : (ExIterMap (n+2) (T.proj n)).toFun 1 (path (n+1)).val =
    (exUnit (ExIter (n+1) (T.obj n))).toFun 1 (path n).val := by
  have hz : (ExIterMap (n+1) (T.proj n)).toFun 1 (lift1 _ 1 (zig n) n) =
      dg _ (d0 _ (path n).val) := by
    refine (lift1_nat (T.proj n) 1 (zig n) n).trans ?_
    rw [zig_proj, lift1_unit, (path n).property.2]
    exact nat_dg _ _
  refine (map_glue (ExIterMap (n+1) (T.proj n)) _ _
    ((inc_d0 n _ (path n).property.2).trans (zl_d0 n).symm) (path n).val (dg _ (d0 _ (path n).val))
    (iter_comp (nerveMap (zi n)) (T.proj n) (zpi n) (n+1) 1 _) hz (d0_dg _ _).symm).trans ?_
  exact (unit_glue _ _ _ rfl _).symm

def pathLim : (towerLim (exInfTower T)).obj 1 :=
  LimSimplex.mk (F := exInfTower T) (fun n => Quot.mk (ExInfRel (T.obj n) 1) ⟨n+1, (path n).val⟩) (fun n => by
    refine Eq.trans ?_ (Quot.sound (ExInfRel.step (n+1) (path n).val)).symm
    exact congrArg (fun t => Quot.mk (ExInfRel (T.obj n) 1) ⟨n+2, t⟩) (path_proj n))

def th (k : Nat) : (towerLim T).obj 0 :=
  LimSimplex.mk (F := T) (fun n => vx n (min k (2*n)) (by omega)) (fun n => by
    apply ns_ext; intro i
    apply Fin.ext
    show min (min k (2*(n+1))) (2*n) = min k (2*n)
    omega)

def top : (towerLim T).obj 0 :=
  LimSimplex.mk (F := T) (fun n => vx n (2*n) (by omega)) (fun n => by
    apply ns_ext; intro i
    apply Fin.ext
    show min (2*(n+1)) (2*n) = 2*n
    omega)

def cmp : SSetHom (towerLim T) (towerLim (exInfTower T)) := ssetComp (exInfLimMap T) (exInfUnit _)

theorem vx_congr (n a b : Nat) (ha hb) (h : a = b) : vx n a ha = vx n b hb := by subst h; rfl

theorem edge_top : EdgeRel (towerLim (exInfTower T)) (cmp.toFun 0 (th 0)) (cmp.toFun 0 top) := by
  refine ⟨pathLim, ?_, ?_⟩
  · apply lim_ext; intro n
    refine Eq.trans ?_ (uk_quot (T.obj n) 0 _ (n+1))
    refine (congrArg (fun t => Quot.mk (ExInfRel (T.obj n) 0) ⟨n+1, t⟩) (path n).property.1).trans ?_
    exact congrArg (fun t => Quot.mk (ExInfRel (T.obj n) 0) ⟨n+1, (uk _ (n+1)).toFun 0 t⟩)
      (vx_congr n 0 (min 0 (2*n)) (by omega) (by omega) (by omega))
  · apply lim_ext; intro n
    refine Eq.trans ?_ (uk_quot (T.obj n) 0 _ (n+1))
    exact congrArg (fun t => Quot.mk (ExInfRel (T.obj n) 0) ⟨n+1, t⟩) (path n).property.2

def vv (y : (towerLim T).obj 0) (n : Nat) : Nat := Fin.val (n := 2*n+1) (NerveSimplex.vertex (LimSimplex.val y n) z)

theorem vv_lt (y : (towerLim T).obj 0) (n : Nat) : vv y n < 2*n+1 := Fin.isLt _

theorem vv_compat (y : (towerLim T).obj 0) (n : Nat) : min (vv y (n+1)) (2*n) = vv y n :=
  congrArg (fun s : NerveSimplex (Z n).toPoset 0 => Fin.val (n := 2*n+1) (s.vertex z)) (LimSimplex.compat y n)

theorem vv_ext {x y : (towerLim T).obj 0} (h : ∀ n, vv x n = vv y n) : x = y := by
  apply lim_ext; intro n
  apply ns_ext; intro i
  rw [fin1 i z]
  exact Fin.ext (h n)

theorem edge_mk (a b : Nat) (h : zle a b) : EdgeRel (towerLim T) (th a) (th b) := by
  have hz : ∀ n, zle (min a (2*n)) (min b (2*n)) := by intro n; unfold zle at *; omega
  refine ⟨LimSimplex.mk (F := T) (fun n => ed n (min a (2*n)) (min b (2*n)) (by omega) (by omega) (hz n)) ?_, ?_, ?_⟩
  · intro n
    apply ns_ext; intro i
    apply Fin.ext
    show min (Fin.val (if i.val = 0 then (⟨min a (2*(n+1)), by omega⟩ : Fin (2 * (n+1) + 1)) else (⟨min b (2*(n+1)), by omega⟩ : Fin (2 * (n+1) + 1)))) (2*n)
      = Fin.val (if i.val = 0 then (⟨min a (2*n), by omega⟩ : Fin (2 * n + 1)) else (⟨min b (2*n), by omega⟩ : Fin (2 * n + 1)))
    split <;> simp only <;> omega
  · apply lim_ext; intro n
    exact ed_d1 n _ _ _ _ (hz n)
  · apply lim_ext; intro n
    exact ed_d0 n _ _ _ _ (hz n)

theorem th_conn : ∀ k, Quot.mk (EdgeRel (towerLim T)) (th k) = Quot.mk (EdgeRel (towerLim T)) (th 0)
  | 0 => rfl
  | k + 1 => by
    refine Eq.trans ?_ (th_conn k)
    by_cases h : k % 2 = 0
    · exact (Quot.sound (edge_mk k (k+1) (by unfold zle; omega))).symm
    · exact Quot.sound (edge_mk (k+1) k (by unfold zle; omega))

theorem classify (y : (towerLim T).obj 0) : y = top ∨ ∃ k, y = th k := by
  by_cases h : ∃ n, vv y n < 2*n
  · obtain ⟨n, hn⟩ := h
    right
    refine ⟨vv y n, vv_ext ?_⟩
    intro m
    show vv y m = min (vv y n) (2*m)
    have up : ∀ d, vv y (n+d) = vv y n := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
        have := vv_compat y (n+d)
        have e : n + (d+1) = n + d + 1 := by omega
        rw [e]; omega
    have dn : ∀ d, vv y m = min (vv y (m+d)) (2*m) := by
      intro d
      induction d with
      | zero => have := vv_lt y m; show vv y m = min (vv y m) (2*m); omega
      | succ d ih =>
        have := vv_compat y (m+d)
        have e : m + (d+1) = m + d + 1 := by omega
        rw [e]; omega
    have h1 := up m
    have h2 := dn n
    rw [Nat.add_comm m n, h1] at h2
    exact h2
  · left
    apply vv_ext
    intro n
    show vv y n = 2*n
    have h1 := vv_lt y n
    have h2 : ¬ vv y n < 2*n := fun h' => h ⟨n, h'⟩
    omega

theorem allconn (y : (towerLim T).obj 0) :
    Quot.mk (EdgeRel (towerLim (exInfTower T))) (cmp.toFun 0 y) =
      Quot.mk (EdgeRel (towerLim (exInfTower T))) (cmp.toFun 0 (th 0)) := by
  rcases classify y with h | ⟨k, h⟩
  · rw [h]; exact (Quot.sound edge_top).symm
  · rw [h]; exact pi_map cmp (th_conn k)

def fin' (y : (towerLim T).obj 0) : Prop := ∃ n, vv y n < 2*n

theorem fin_edge (u v : (towerLim T).obj 0) (h : EdgeRel (towerLim T) u v) : fin' u = fin' v := by
  obtain ⟨e, h1, h2⟩ := h
  have hz : ∀ n, zle (vv u n) (vv v n) := by
    intro n
    subst h1; subst h2
    exact NerveSimplex.mono (LimSimplex.val e n) (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩) (by simp)
  apply propext
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n+1, ?_⟩
    have a := vv_compat u n
    have b := hz (n+1)
    unfold zle at b
    omega
  · rintro ⟨n, hn⟩
    refine ⟨n+1, ?_⟩
    have a := vv_compat v n
    have b := hz (n+1)
    unfold zle at b
    omega

theorem not_conn : Quot.mk (EdgeRel (towerLim T)) (th 0) ≠ Quot.mk (EdgeRel (towerLim T)) top := by
  intro h
  have h1 : fin' (th 0) = fin' top := congrArg (Quot.lift fin' fin_edge) h
  have h2 : fin' (th 0) := ⟨1, by show min 0 (2*1) < 2*1; omega⟩
  rw [h1] at h2
  obtain ⟨n, hn⟩ := h2
  change 2*n < 2*n at hn
  omega

theorem part1 : ∃ F : InvTower,
      IsInjectivelyFibrantTower F ∧
      (∀ n : Nat, ∃ P : FinPoset, Nonempty (SSetIso (F.obj n) (nerve P.toPoset))) ∧
      (∃ c₀ : Pi0 (towerLim (exInfTower F)), ∀ c : Pi0 (towerLim (exInfTower F)), c = c₀) ∧
      (∃ u v : Pi0 (ExInf (towerLim F)),
        u ≠ v ∧ pi0Map (exInfLimMap F) u = pi0Map (exInfLimMap F) v) ∧
      ¬ IsPi0Bijection (exInfLimMap F) := by
  have key : ∃ u v : Pi0 (ExInf (towerLim T)),
        u ≠ v ∧ pi0Map (exInfLimMap T) u = pi0Map (exInfLimMap T) v := by
    refine ⟨Quot.mk _ ((exInfUnit _).toFun 0 (th 0)), Quot.mk _ ((exInfUnit _).toFun 0 top), ?_, ?_⟩
    · intro h
      exact not_conn (pi_lift (X := ExInf (towerLim T)) (rInf _) (rInf_edge _) h)
    · exact (allconn top).symm
  refine ⟨T, ⟨fun n => nerve_qc _, fun n => nerve_fib _⟩, fun n => ⟨Z n, ⟨⟨ssetId _, ssetId _, fun _ _ => rfl, fun _ _ => rfl⟩⟩⟩,
    ⟨Quot.mk _ (cmp.toFun 0 (th 0)), ?_⟩, key, ?_⟩
  · intro c
    induction c using Quot.ind with
    | _ w =>
      obtain ⟨y, hy⟩ := lim_vertex T w
      rw [hy]
      exact allconn y
  · intro h
    obtain ⟨u, v, h1, h2⟩ := key
    exact h1 (h.1 u v h2)

end OMA.S_mo_326029.Pf

theorem OMA.solution : type_of% @OMA.S_mo_326029.main := by
  exact ⟨OMA.S_mo_326029.Pf.part1, OMA.S_mo_326029.Pf.part2,
    fun P => ⟨⟨fun _ => OMA.S_mo_326029.Pf.nerve_qc P, fun _ => OMA.S_mo_326029.Pf.nerve_fib _⟩,
      OMA.S_mo_326029.Pf.part3 _⟩⟩
