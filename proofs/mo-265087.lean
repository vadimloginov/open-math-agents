import OMAStatements.S_mo_265087
import Mathlib

-- Problem: mo-265087
-- Upstream: https://mathoverflow.net/questions/265087
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_265087
open S_mo_265087 Form
variable {G H : Form → Prop} {a b c : Form}

lemma transfer (f : ∀ p, G p → IntProv H p) (h : IntProv G a) : IntProv H a := by
  induction h with
  | ax h => exact f _ h
  | allGen h _ i => exact .allGen h i
  | exElim h _ i => exact .exElim h i
  | mp _ _ i j => exact .mp i j
  | k a b => exact .k a b
  | s a b c => exact .s a b c
  | andIntro a b => exact .andIntro a b
  | andLeft a b => exact .andLeft a b
  | andRight a b => exact .andRight a b
  | orLeft a b => exact .orLeft a b
  | orRight a b => exact .orRight a b
  | orElim a b c => exact .orElim a b c
  | exFalso a => exact .exFalso a
  | allInst a b c d => exact .allInst a b c d
  | exIntro a b c d => exact .exIntro a b c d

lemma embed (f : ∀ p, G p → ClassProv H p) (h : IntProv G a) : ClassProv H a := by
  induction h with
  | ax h => exact f _ h
  | allGen h _ i => exact .allGen h i
  | exElim h _ i => exact .exElim h i
  | mp _ _ i j => exact .mp i j
  | k a b => exact .k a b
  | s a b c => exact .s a b c
  | andIntro a b => exact .andIntro a b
  | andLeft a b => exact .andLeft a b
  | andRight a b => exact .andRight a b
  | orLeft a b => exact .orLeft a b
  | orRight a b => exact .orRight a b
  | orElim a b c => exact .orElim a b c
  | exFalso a => exact .exFalso a
  | allInst a b c d => exact .allInst a b c d
  | exIntro a b c d => exact .exIntro a b c d

inductive D (G : Form → Prop) (L : List Form) : Form → Prop
  | base {a : Form} : IntProv G a → D G L a
  | hyp {a : Form} : a ∈ L → D G L a
  | app {a b : Form} : D G L (.imp a b) → D G L a → D G L b

variable {L : List Form}
lemma ident : IntProv G (.imp a a) :=
  .mp (.mp (.s a (.imp a a) a) (.k _ _)) (.k _ _)

lemma liftD (h : D G L b) : D G L (.imp a b) := .app (.base (.k _ _)) h

lemma introD (h : D G (a :: L) b) : D G L (.imp a b) := by
  induction h with
  | base h => exact liftD (.base h)
  | hyp h =>
    rcases List.mem_cons.mp h with rfl | h
    · exact .base ident
    · exact liftD (.hyp h)
  | app _ _ i j => exact .app (.app (.base (.s _ _ _)) i) j

lemma doneD (h : D G [] a) : IntProv G a := by
  induction h with
  | base h => exact h
  | hyp h => simp at h
  | app _ _ i j => exact .mp i j

lemma pairD (h : D G L a) (k : D G L b) : D G L (.and a b) :=
  .app (.app (.base (.andIntro _ _)) h) k

lemma leftD (h : D G L (.and a b)) : D G L a := .app (.base (.andLeft _ _)) h
lemma rightD (h : D G L (.and a b)) : D G L b := .app (.base (.andRight _ _)) h

lemma casesD (h : D G L (.or a b)) (i : D G (a::L) c) (j : D G (b::L) c) : D G L c :=
  .app (.app (.app (.base (.orElim _ _ _)) (introD i)) (introD j)) h

lemma zeroD : D G (a::L) a := .hyp (by simp)
lemma oneD : D G (b::a::L) a := .hyp (by simp)
lemma twoD : D G (c::b::a::L) a := .hyp (by simp)
lemma threeD {d} : D G (d::c::b::a::L) a := .hyp (by simp)

lemma comp (i : IntProv G (.imp a b)) (j : IntProv G (.imp b c)) : IntProv G (.imp a c) :=
  doneD (introD (.app (.base j) (.app (.base i) zeroD)))

lemma contra (i : IntProv G (.imp a b)) : IntProv G (.imp (neg b) (neg a)) :=
  doneD (introD (introD (.app oneD (.app (.base i) zeroD))))

lemma selfSub (x) (p : Form) : substForm x (.var x) p = p := by
  have t (u : Term) : substTerm x (.var x) u = u := by
    induction u <;> simp_all [substTerm]
  induction p <;> simp_all [substForm]

lemma selfFree (x) (p : Form) : freeFor x (.var x) p = true := by
  induction p <;> simp_all [freeFor, varInTerm] <;> grind

lemma inst (x) (p) : IntProv G (.imp (.all x p) p) := by
  simpa only [selfSub] using IntProv.allInst (Γ := G) x _ p (selfFree x p)

lemma witnessP (x) (p) : IntProv G (.imp p (.ex x p)) := by
  simpa only [selfSub] using IntProv.exIntro (Γ := G) x _ p (selfFree x p)

lemma universal (x) (h : IntProv G (.imp a b)) : IntProv G (.imp (.all x a) (.all x b)) :=
  .allGen (by simp [freeIn]) (comp (inst x a) h)

lemma nf (x) (p) : freeIn x (negTrans p) = freeIn x p := by
  induction p <;> simp_all [negTrans, neg, freeIn]
lemma ff (x t p) : freeFor x t (negTrans p) = freeFor x t p := by
  induction p <;> simp_all [negTrans, neg, freeFor, freeIn, nf]
lemma ns (x t p) : negTrans (substForm x t p) = substForm x t (negTrans p) := by
  induction p <;> simp_all [negTrans, neg, substForm] <;> split <;> simp_all [negTrans, neg]

def Stable (G : Form → Prop) (p : Form) := IntProv G (.imp (neg (neg p)) p)

lemma stableImp (a) (h : Stable G b) : Stable G (.imp a b) :=
  doneD (introD (introD (.app (.base h) (introD
    (.app twoD (introD (.app oneD (.app zeroD twoD))))))))

lemma stableNeg (a) : Stable G (neg a) :=
  stableImp a (doneD (introD (.app zeroD (.base ident))))

lemma stable (G) (p) : Stable G (negTrans p) := by
  induction p with
  | bot => exact doneD (introD (.app zeroD (.base ident)))
  | imp _ _ _ i => exact stableImp _ i
  | and a b i j =>
    exact doneD (introD (pairD
      (.app (.base i) (.app (.base (contra (contra (.andLeft _ _)))) zeroD))
      (.app (.base j) (.app (.base (contra (contra (.andRight _ _)))) zeroD))))
  | all x a i =>
    exact .allGen (by simp [negTrans, neg, freeIn])
      (comp (contra (contra (inst x _))) i)
  | _ => exact stableNeg _

lemma dn (p) : IntProv G (.imp p (neg (neg p))) :=
  doneD (introD (introD (.app zeroD oneD)))

lemma translate (f : ∀ p, G p → IntProv H (negTrans p)) (h : ClassProv G a) :
    IntProv H (negTrans a) := by
  induction h with
  | ax h => exact f _ h
  | k _ _ => exact .k _ _
  | s _ _ _ => exact .s _ _ _
  | andIntro _ _ => exact .andIntro _ _
  | andLeft _ _ => exact .andLeft _ _
  | andRight _ _ => exact .andRight _ _
  | orLeft _ _ => exact doneD (introD (introD (.app (leftD zeroD) oneD)))
  | orRight _ _ => exact doneD (introD (introD (.app (rightD zeroD) oneD)))
  | orElim p q r =>
    exact doneD (introD (introD (introD (.app (.base (stable H r)) (introD
      (.app oneD (pairD
        (introD (.app oneD (.app (.hyp (by simp [negTrans])) zeroD)))
        (introD (.app oneD (.app threeD zeroD))))))))))
  | exFalso _ => exact .exFalso _
  | dne p => exact stable H p
  | allInst x t p h =>
    rw [negTrans, negTrans, ns]
    exact .allInst _ _ _ (by rw [ff, h])
  | @allGen x q p h _ i =>
    exact .allGen (by rw [nf, h]) i
  | exIntro x t p h =>
    rw [negTrans, ns, negTrans]
    have u := IntProv.allInst (Γ := H) x t (neg (negTrans p))
      (by simp [neg, freeFor, ff, h])
    exact doneD (introD (introD (.app (.app (.base u) zeroD) oneD)))
  | @exElim x p q h _ i =>
    have u : IntProv H (.imp (neg (negTrans q)) (.all x (neg (negTrans p)))) :=
      .allGen (by simp [neg, freeIn, nf, h]) (contra i)
    exact comp (contra u) (stable H q)
  | mp _ _ i j => exact .mp i j

def EquivN (G : Form → Prop) (p : Form) :=
  IntProv G (.imp (negTrans p) p) ∧ IntProv G (.imp p (negTrans p))

lemma pack (h : EquivN G a) : IntProv G (iffForm (negTrans a) a) :=
  .mp (.mp (.andIntro _ _) h.1) h.2

lemma eqAnd (i : EquivN G a) (j : EquivN G b) : EquivN G (.and a b) :=
  ⟨doneD (introD (pairD (.app (.base i.1) (leftD zeroD)) (.app (.base j.1) (rightD zeroD)))),
   doneD (introD (pairD (.app (.base i.2) (leftD zeroD)) (.app (.base j.2) (rightD zeroD))))⟩

lemma eqImp (i : EquivN G a) (j : EquivN G b) : EquivN G (.imp a b) :=
  ⟨doneD (introD (introD (.app (.base j.1) (.app oneD (.app (.base i.2) zeroD))))),
   doneD (introD (introD (.app (.base j.2) (.app oneD (.app (.base i.1) zeroD)))))⟩

lemma eqAll (x) (i : EquivN G a) : EquivN G (.all x a) :=
  ⟨universal x i.1, universal x i.2⟩

lemma eqOr (i : EquivN G a) (j : EquivN G b) (h : Stable G (.or a b)) :
    EquivN G (.or a b) :=
  ⟨doneD (introD (.app (.base h) (introD (.app oneD (pairD
    (.app (.base (contra (comp i.1 (.orLeft _ _)))) zeroD)
    (.app (.base (contra (comp j.1 (.orRight _ _)))) zeroD)))))),
   doneD (introD (introD (casesD oneD
    (.app (leftD oneD) (.app (.base i.2) zeroD))
    (.app (rightD oneD) (.app (.base j.2) zeroD)))))⟩

lemma eqEx (x) (i : EquivN G a) (h : Stable G (.ex x a)) : EquivN G (.ex x a) := by
  have u : IntProv G (.imp (neg (.ex x a)) (.all x (neg (negTrans a)))) :=
    .allGen (by simp [neg, freeIn]) (contra (comp i.1 (witnessP x _)))
  refine ⟨comp (contra u) h, .exElim (by simp [negTrans, neg, freeIn]) ?_⟩
  exact doneD (introD (introD (.app (.app (.base (inst x _)) zeroD) (.app (.base i.2) oneD))))

lemma classicalEq (G) (p) : EquivN (ClassProv G) p := by
  have st (q) : Stable (ClassProv G) q := .ax (.dne q)
  induction p with
  | bot => exact ⟨ident, ident⟩
  | and _ _ i j => exact eqAnd i j
  | imp _ _ i j => exact eqImp i j
  | all _ _ i => exact eqAll _ i
  | ex _ _ i => exact eqEx _ i (st _)
  | or _ _ i j => exact eqOr i j (st _)
  | _ => exact ⟨st _, dn _⟩

lemma back (h : IntProv (fun q => ∃ p, G p ∧ q = negTrans p) (negTrans a)) :
    ClassProv G a := by
  apply embed (G := ClassProv G) (fun _ i => i)
  apply IntProv.mp (classicalEq G a).1
  refine transfer ?_ h
  rintro _ ⟨p, hp, rfl⟩
  exact .mp (classicalEq G p).2 (.ax (.ax hp))

lemma deltaEq (f : ∀ p, IsDelta0 p → IntProv G (.or p (neg p))) (h : IsDelta0 a) :
    EquivN G a := by
  have st (p) (hp : IsDelta0 p) : Stable G p :=
    doneD (introD (casesD (.base (f p hp)) zeroD (.app (.base (.exFalso _)) (.app oneD zeroD))))
  induction h with
  | eq _ _ => exact ⟨st _ (.eq _ _), dn _⟩
  | lt _ _ => exact ⟨st _ (.lt _ _), dn _⟩
  | bot => exact ⟨ident, ident⟩
  | and _ _ i j => exact eqAnd i j
  | imp _ _ i j => exact eqImp i j
  | or u v i j => exact eqOr i j (st _ (.or u v))
  | bAll u _ i => exact eqAll _ (eqImp ⟨st _ (.lt _ _), dn _⟩ i)
  | bEx u v i => exact eqEx _ (eqAnd ⟨st _ (.lt _ _), dn _⟩ i) (st _ (.bEx u v))

lemma deltaSub (x) (s : Term) (hs : ∀ y, y ≠ x → varInTerm y s = false)
    (h : IsDelta0 a) : IsDelta0 (substForm x s a) := by
  have aux (y) (hy : y ≠ x) (t) (ht : varInTerm y t = false) :
      varInTerm y (substTerm x s t) = false := by
    induction t <;> simp_all [substTerm, varInTerm]
    split <;> simp_all [varInTerm]
  induction h with
  | eq _ _ => exact .eq _ _
  | lt _ _ => exact .lt _ _
  | bot => exact .bot
  | and _ _ i j => exact .and i j
  | or _ _ i j => exact .or i j
  | imp _ _ i j => exact .imp i j
  | @bAll y t p ht hp i =>
    by_cases e : y = x
    · simp only [substForm, if_pos e]
      exact .bAll ht hp
    · simp only [substForm, if_neg e, substTerm]
      exact .bAll (aux y e t ht) i
  | @bEx y t p ht hp i =>
    by_cases e : y = x
    · simp only [substForm, if_pos e]
      exact .bEx ht hp
    · simp only [substForm, if_neg e, substTerm]
      exact .bEx (aux y e t ht) i

variable (M : KripkeModel)

lemma swapEnv {α : Type} (e : Nat → α) {x y : Nat} (h : y ≠ x) (a b : α) :
    envSet y b (envSet x a e) = envSet x a (envSet y b e) := by
  funext z
  simp only [envSet]
  split_ifs <;> grind

lemma shadow {α : Type} (e : Nat → α) (x) (a b : α) :
    envSet x b (envSet x a e) = envSet x b e := by
  funext z
  by_cases h : z = x <;> simp [envSet, h]

lemma termFresh (x) (a : M.D) (e) (t) (h : varInTerm x t = false) :
    evalKripkeTerm M (envSet x a e) t = evalKripkeTerm M e t := by
  induction t <;> simp_all [evalKripkeTerm, varInTerm, envSet]

lemma fresh (x) (a : M.D) (e w p) (h : freeIn x p = false) :
    Forces M w (envSet x a e) p ↔ Forces M w e p := by
  induction p generalizing e w with
  | eq t u | lt t u =>
    simp [freeIn] at h
    simp [Forces, termFresh M x a e t h.1, termFresh M x a e u h.2]
  | pred k t => simp [Forces, termFresh M x a e t (by simpa [freeIn] using h)]
  | all y p i | ex y p i =>
    by_cases hy : y = x
    · subst y
      simp [Forces, shadow]
    · simp [freeIn, hy] at h
      simp only [Forces, swapEnv e hy, fun e w => i e w h]
  | _ => simp_all [freeIn, Forces]

lemma termSub (x s e t) : evalKripkeTerm M e (substTerm x s t) =
    evalKripkeTerm M (envSet x (evalKripkeTerm M e s) e) t := by
  induction t <;> simp_all [substTerm, evalKripkeTerm, envSet]
  split <;> rfl

lemma forceSub (x s e w p) (h : freeFor x s p = true) :
    Forces M w e (substForm x s p) ↔ Forces M w (envSet x (evalKripkeTerm M e s) e) p := by
  induction p generalizing e w with
  | all y p i | ex y p i =>
    by_cases hy : y = x
    · subst y
      simp [substForm, Forces, shadow]
    · simp [freeFor, hy] at h
      have u (b : M.D) (v) : Forces M v (envSet y b e) (substForm x s p) ↔
          Forces M v (envSet y b (envSet x (evalKripkeTerm M e s) e)) p := by
        rw [i _ _ h.2, swapEnv e hy]
        rcases h.1 with ht | hp
        · rw [termFresh M y b e s ht]
        · rw [fresh M x _ _ _ p hp, fresh M x _ _ _ p hp]
      simp only [substForm, if_neg hy, Forces, u]
  | _ => simp_all [freeFor, substForm, Forces, termSub]

lemma mono {w v : M.W} (e p) (h : M.le w v) (u : Forces M w e p) : Forces M v e p := by
  induction p generalizing w v e <;> simp only [Forces] at *
  case eq => exact M.eq_mono h u
  case lt => exact M.lt_mono h u
  case pred => exact M.pred_mono h u
  case and i j => exact ⟨i _ h u.1, j _ h u.2⟩
  case or i j => exact u.imp (i _ h) (j _ h)
  case imp => exact fun z hz => u z (M.le_trans h hz)
  case all => exact fun z hz => u z (M.le_trans h hz)
  case ex i =>
    obtain ⟨b,hb⟩ := u
    exact ⟨b,i _ h hb⟩

lemma sound (G p) (h : IntProv G p) (f : ∀ q, G q → ∀ w e, Forces M w e q) :
    ∀ w e, Forces M w e p := by
  induction h with
  | ax h => exact f _ h
  | k p q =>
    simp only [Forces]
    exact fun _ e _ _ hp _ h _ => mono M e p h hp
  | s p q r =>
    simp only [Forces]
    exact fun _ _ _ _ i _ h j z k u => i z (M.le_trans h k) u z (M.le_refl z) (j z k u)
  | andIntro p q =>
    simp only [Forces]
    exact fun _ e _ _ hp _ h hq => ⟨mono M e p h hp,hq⟩
  | andLeft _ _ => simp only [Forces]; exact fun _ _ _ _ h => h.1
  | andRight _ _ => simp only [Forces]; exact fun _ _ _ _ h => h.2
  | orLeft _ _ => simp only [Forces]; exact fun _ _ _ _ h => .inl h
  | orRight _ _ => simp only [Forces]; exact fun _ _ _ _ h => .inr h
  | orElim p q r =>
    simp only [Forces]
    exact fun _ _ _ _ i _ h j z k u => u.elim (i z (M.le_trans h k)) (j z k)
  | exFalso _ => simp [Forces]
  | allInst x t p ht =>
    simp only [Forces]
    exact fun _ e v _ u => (forceSub M x t e v p ht).mpr (u v (M.le_refl v) _)
  | exIntro x t p ht =>
    simp only [Forces]
    exact fun _ e v _ u => ⟨_,(forceSub M x t e v p ht).mp u⟩
  | @allGen x q p h _ i =>
    simp only [Forces] at i ⊢
    intro w e v hv u z hz b
    exact i z _ z (M.le_refl z) ((fresh M x b e z q h).mpr (mono M e q hz u))
  | @exElim x p q h _ i =>
    simp only [Forces] at i ⊢
    rintro w e v hv ⟨b,u⟩
    exact (fresh M x b e v q h).mp (i v _ v (M.le_refl v) u)
  | mp _ _ i j =>
    simp only [Forces] at i
    exact fun w e => i w e w (M.le_refl w) (j w e)

def model (j : Nat) : KripkeModel where
  W := Bool
  le u v := u = true → v = true
  le_refl _ := id
  le_trans h k := k ∘ h
  D := Unit
  zeroVal := ()
  succVal := id
  addVal _ _ := ()
  mulVal _ _ := ()
  eqRel _ _ _ := True
  ltRel _ _ _ := True
  predRel w k _ := k < j ∨ w = true
  eq_mono _ := id
  lt_mono _ := id
  pred_mono h u := u.imp_right h

lemma sep (j) : ¬ (∀ p, lemUnion p → IntProv (lemHierarchy j) p) := by
  intro f
  have g : ∀ p, lemHierarchy j p → ∀ w e, Forces (model j) w e p := by
    rintro _ ⟨k,hk,rfl⟩ w e
    simp only [Forces]
    exact .inl (.inl hk)
  have h := sound (model j) _ _ (f _ ⟨j,rfl⟩) g false (fun _ => ())
  simp only [Forces, neg] at h
  rcases h with (h | h) | h
  · exact Nat.lt_irrefl j h
  · cases h
  · exact h true (fun _ => rfl) (.inr rfl)

lemma lemC (p) : ClassProv G (.or p (neg p)) := by
  apply embed (G := ClassProv G) (fun _ i => i)
  apply IntProv.mp (.ax (.dne _))
  exact doneD (introD (.app zeroD (.app (.base (.orRight _ _))
    (introD (.app oneD (.app (.base (.orLeft _ _)) zeroD))))))

lemma reverseCollapse (A : Nat → Form → Prop)
    (h : ∃ j, ∀ p, (∃ n, A n p) → IntProv (A j) p) :
    ∃ i, ∀ p, (∃ n, A n p) → ClassProv (A i) p := by
  obtain ⟨j,f⟩ := h
  exact ⟨j,fun p hp => embed (fun _ u => .ax u) (f p hp)⟩

end OMA.Aux_mo_265087

open OMA.S_mo_265087 OMA.Aux_mo_265087 in
theorem OMA.solution : type_of% @OMA.S_mo_265087.main := by
  have lc : ∀ p, lemUnion p → ClassProv (lemHierarchy 0) p := by
    rintro _ ⟨k,rfl⟩
    exact lemC _
  refine ⟨⟨fun _ _ => embed (fun _ u => .ax u), sound, reverseCollapse⟩,
    ⟨stable, fun G p => embed (fun _ u => u) (pack (classicalEq G p)), ?_⟩,
    ⟨?_, ?_⟩, lc, sep, ?_⟩
  · intro G p
    exact ⟨translate (fun q h => .ax ⟨q,h,rfl⟩), back⟩
  · intro T f
    refine ⟨fun _ h => pack (deltaEq f h), ?_⟩
    intro x p h _ _
    have i := deltaEq f h
    exact pack (eqImp (eqAnd (deltaEq f (deltaSub x .zero (by simp [varInTerm]) h))
      (eqAll x (eqImp i (deltaEq f (deltaSub x (.succ (.var x))
        (by intro y hy; simp [varInTerm, Ne.symm hy]) h))))) (eqAll x i))
  · rintro A m ⟨k,hk⟩
    refine ⟨?_, reverseCollapse A⟩
    rintro ⟨i,hi⟩
    have u (p) (hp : ∃ n, A n p) :
        IntProv (A (max i k)) (iffForm (negTrans p) p) :=
      transfer (fun q h => .ax (m k _ (le_max_right i k) q h)) (hk p hp)
    refine ⟨max i k, fun p hp => .mp (.mp (.andLeft _ _) (u p hp)) ?_⟩
    refine translate ?_ (hi p hp)
    intro q hq
    exact .mp (.mp (.andRight _ _) (u q ⟨i,hq⟩)) (.ax (m i _ (le_max_left i k) q hq))
  · intro h
    obtain ⟨j,hj⟩ := h.mp ⟨0,lc⟩
    exact sep j hj
