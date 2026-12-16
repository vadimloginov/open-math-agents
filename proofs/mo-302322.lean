import OMAStatements.S_mo_302322
import Mathlib

-- Problem: mo-302322
-- Upstream: https://mathoverflow.net/questions/302322
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux302322
open OMA.S_mo_302322

theorem ins_eq {E : Type} (S : ExpSpec E) (y : E) (ys : List E) :
    insertDescUnique S y (y :: ys) = y :: ys := by simp [insertDescUnique]

theorem ne_of_lt {E : Type} (S : ExpSpec E) {x y : E} (h : S.lt x y) : x ≠ y := by
  intro e; subst e; exact S.lt_irrefl _ h

theorem ins_gt {E : Type} (S : ExpSpec E) {x y : E} (h : S.lt y x) (ys : List E) :
    insertDescUnique S x (y :: ys) = x :: y :: ys := by
  simp [insertDescUnique, h, (ne_of_lt S h).symm]

theorem ins_lt {E : Type} (S : ExpSpec E) {x y : E} (h : S.lt x y) (ys : List E) :
    insertDescUnique S x (y :: ys) = y :: insertDescUnique S x ys := by
  have h2 : ¬ S.lt y x := fun h' => S.lt_irrefl _ (S.lt_trans _ _ _ h h')
  simp [insertDescUnique, h2, ne_of_lt S h]

theorem ins_nil {E : Type} (S : ExpSpec E) (x : E) : insertDescUnique S x [] = [x] := rfl

theorem ins_comm_lt {E : Type} (S : ExpSpec E) {x y : E} (h : S.lt x y) (l : List E) :
    insertDescUnique S x (insertDescUnique S y l) =
      insertDescUnique S y (insertDescUnique S x l) := by
  induction l with
  | nil => rw [ins_nil, ins_nil, ins_lt S h, ins_gt S h, ins_nil]
  | cons z l ih =>
    rcases S.lt_total y z with hz | hz | hz
    · have hx := S.lt_trans _ _ _ h hz
      rw [ins_lt S hz, ins_lt S hx, ins_lt S hx, ins_lt S hz, ih]
    · subst hz
      rw [ins_eq, ins_lt S h, ins_eq]
    · rw [ins_gt S hz, ins_lt S h]
      rcases S.lt_total x z with hx | hx | hx
      · rw [ins_lt S hx, ins_gt S hz]
      · subst hx
        rw [ins_eq, ins_gt S hz]
      · rw [ins_gt S hx, ins_gt S h]

theorem ins_comm {E : Type} (S : ExpSpec E) (x y : E) (l : List E) :
    insertDescUnique S x (insertDescUnique S y l) =
      insertDescUnique S y (insertDescUnique S x l) := by
  rcases S.lt_total x y with h | h | h
  · exact ins_comm_lt S h l
  · rw [h]
  · exact (ins_comm_lt S h l).symm

theorem mem_ins {E : Type} (S : ExpSpec E) (b x : E) (l : List E) :
    b ∈ insertDescUnique S x l ↔ b = x ∨ b ∈ l := by
  induction l with
  | nil => simp [ins_nil]
  | cons z l ih =>
    rcases S.lt_total x z with h | h | h
    · rw [ins_lt S h, List.mem_cons, ih, List.mem_cons]
      constructor
      · rintro (h | h | h) <;> simp [h]
      · rintro (h | h | h) <;> simp [h]
    · subst h
      rw [ins_eq, List.mem_cons]
      constructor
      · intro h; exact Or.inr h
      · rintro (h | h)
        · exact Or.inl h
        · exact h
    · rw [ins_gt S h, List.mem_cons]

theorem sd_cons {E : Type} (S : ExpSpec E) (a : E) (l : List E) :
    StrictlyDesc S (a :: l) ↔ (∀ b ∈ l, S.lt b a) ∧ StrictlyDesc S l := by
  induction l generalizing a with
  | nil => simp [StrictlyDesc]
  | cons c l ih =>
    show (S.lt c a ∧ StrictlyDesc S (c :: l)) ↔ _
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      intro b hb
      rcases List.mem_cons.1 hb with e | hb
      · rw [e]; exact h1
      · exact S.lt_trans _ _ _ (((ih c).1 h2).1 b hb) h1
    · rintro ⟨h1, h2⟩
      exact ⟨h1 c (List.mem_cons_self ..), h2⟩

theorem sd_ins {E : Type} (S : ExpSpec E) (x : E) (l : List E) (hl : StrictlyDesc S l) :
    StrictlyDesc S (insertDescUnique S x l) := by
  induction l with
  | nil => exact True.intro
  | cons z l ih =>
    rcases S.lt_total x z with h | h | h
    · rw [ins_lt S h, sd_cons]
      have h2 := (sd_cons S z l).1 hl
      refine ⟨?_, ih h2.2⟩
      intro b hb
      rcases (mem_ins S b x l).1 hb with e | hb
      · rw [e]; exact h
      · exact h2.1 b hb
    · subst h; rw [ins_eq]; exact hl
    · rw [ins_gt S h]; exact ⟨h, hl⟩

theorem sd_dist {C E : Type} (S : ExpSpec E) (xs : List (Segment C E)) :
    StrictlyDesc S (distinctExpsDesc S xs) := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih => exact sd_ins S _ _ ih

theorem mem_dist {C E : Type} (S : ExpSpec E) (a : E) (xs : List (Segment C E)) :
    a ∈ distinctExpsDesc S xs ↔ ∃ s ∈ xs, s.center = a := by
  induction xs with
  | nil => simp [distinctExpsDesc]
  | cons x xs ih =>
    show a ∈ insertDescUnique S x.center (distinctExpsDesc S xs) ↔ _
    rw [mem_ins, ih]
    constructor
    · rintro (h | ⟨s, h, h'⟩)
      · exact ⟨x, List.mem_cons_self .., h.symm⟩
      · exact ⟨s, List.mem_cons_of_mem _ h, h'⟩
    · rintro ⟨s, h, h'⟩
      rcases List.mem_cons.1 h with e | h
      · left; rw [← h', e]
      · exact Or.inr ⟨s, h, h'⟩

theorem lv_pos {C E : Type} (S : ExpSpec E) (a : E) (x : Segment C E) (xs : List (Segment C E))
    (h : x.center = a) :
    levelSetTemperedList S a (x :: xs) = x.core :: levelSetTemperedList S a xs := by
  simp [levelSetTemperedList, h]

theorem lv_neg {C E : Type} (S : ExpSpec E) (a : E) (x : Segment C E) (xs : List (Segment C E))
    (h : x.center ≠ a) :
    levelSetTemperedList S a (x :: xs) = levelSetTemperedList S a xs := by
  simp [levelSetTemperedList, h]

theorem perm_refl {α : Type} (l : List α) : Perm l l := by
  induction l with
  | nil => exact Perm.nil
  | cons x _ ih => exact Perm.cons x ih

theorem lv_perm {C E : Type} (S : ExpSpec E) (a : E) {xs ys : List (Segment C E)}
    (h : Perm xs ys) :
    Perm (levelSetTemperedList S a xs) (levelSetTemperedList S a ys) := by
  induction h with
  | nil => exact perm_refl _
  | @cons x l₁ l₂ _ ih =>
    by_cases hx : x.center = a
    · rw [lv_pos S a x _ hx, lv_pos S a x _ hx]; exact Perm.cons _ ih
    · rw [lv_neg S a x _ hx, lv_neg S a x _ hx]; exact ih
  | swap x y l =>
    by_cases hx : x.center = a
    · by_cases hy : y.center = a
      · rw [lv_pos S a y _ hy, lv_pos S a x _ hx, lv_pos S a x _ hx, lv_pos S a y _ hy]
        exact Perm.swap _ _ _
      · rw [lv_neg S a y _ hy, lv_pos S a x _ hx, lv_pos S a x _ hx, lv_neg S a y _ hy]
        exact perm_refl _
    · by_cases hy : y.center = a
      · rw [lv_pos S a y _ hy, lv_neg S a x _ hx, lv_neg S a x _ hx, lv_pos S a y _ hy]
        exact perm_refl _
      · rw [lv_neg S a y _ hy, lv_neg S a x _ hx, lv_neg S a x _ hx, lv_neg S a y _ hy]
        exact perm_refl _
  | trans _ _ h1 h2 => exact Perm.trans h1 h2

theorem dist_perm {C E : Type} (S : ExpSpec E) {xs ys : List (Segment C E)}
    (h : Perm xs ys) : distinctExpsDesc S xs = distinctExpsDesc S ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => exact congrArg (insertDescUnique S x.center) ih
  | swap x y l => exact ins_comm S _ _ _
  | trans _ _ h1 h2 => exact h1.trans h2

theorem bl_perm {C E : Type} (CS : CuspSpec C) (S : ExpSpec E) {xs ys : List (Segment C E)}
    (h : Perm xs ys) : bzListToLanglandsBlocks CS S xs = bzListToLanglandsBlocks CS S ys := by
  unfold bzListToLanglandsBlocks
  rw [dist_perm S h]
  apply List.map_congr_left
  intro a _
  have h1 : MSet.ofList (levelSetTemperedList S a xs) = MSet.ofList (levelSetTemperedList S a ys) :=
    Quot.sound (lv_perm S a h)
  have h2 : listSumNat (CenteredSeg.segDeg CS) (levelSetTemperedList S a xs) =
      listSumNat (CenteredSeg.segDeg CS) (levelSetTemperedList S a ys) :=
    congrArg (MSet.sumNat (CenteredSeg.segDeg CS)) h1
  show LanglandsBlock.mk _ _ _ = LanglandsBlock.mk _ _ _
  rw [h1, h2]

theorem of_mid {α : Type} (x : α) (a b : List α) :
    MSet.ofList (a ++ x :: b) = MSet.ofList (x :: (a ++ b)) := by
  induction a with
  | nil => rfl
  | cons y a ih =>
    exact (congrArg (MSet.append (MSet.ofList [y])) ih).trans (Quot.sound (Perm.swap x y _))

def tw {C E : Type} (a : E) (c : CenteredSeg C) : Segment C E := { core := c, center := a }

theorem split {C E : Type} (S : ExpSpec E) (a : E) (xs : List (Segment C E)) :
    ∃ ys, MSet.ofList ((levelSetTemperedList S a xs).map (tw a) ++ ys) = MSet.ofList xs ∧
      (∀ b, b ≠ a → levelSetTemperedList S b ys = levelSetTemperedList S b xs) ∧
      (∀ s ∈ ys, s ∈ xs ∧ s.center ≠ a) := by
  induction xs with
  | nil => exact ⟨[], rfl, fun _ _ => rfl, fun s hs => by cases hs⟩
  | cons x xs ih =>
    obtain ⟨ys, h1, h2, h3⟩ := ih
    by_cases hx : x.center = a
    · refine ⟨ys, ?_, ?_, ?_⟩
      · rw [lv_pos S a x _ hx]
        have e : tw a x.core = x := by subst hx; rfl
        rw [List.map_cons, e]
        exact congrArg (MSet.append (MSet.ofList [x])) h1
      · intro b hb
        rw [h2 b hb, lv_neg S b x _ (by rw [hx]; exact hb.symm)]
      · intro s hs
        exact ⟨List.mem_cons_of_mem _ (h3 s hs).1, (h3 s hs).2⟩
    · refine ⟨x :: ys, ?_, ?_, ?_⟩
      · rw [lv_neg S a x _ hx, of_mid]
        exact congrArg (MSet.append (MSet.ofList [x])) h1
      · intro b hb
        by_cases hb' : x.center = b
        · rw [lv_pos S b x _ hb', lv_pos S b x _ hb', h2 b hb]
        · rw [lv_neg S b x _ hb', lv_neg S b x _ hb', h2 b hb]
      · intro s hs
        rcases List.mem_cons.1 hs with e | hs
        · rw [e]; exact ⟨List.mem_cons_self .., hx⟩
        · exact ⟨List.mem_cons_of_mem _ (h3 s hs).1, (h3 s hs).2⟩

theorem regroup {C E : Type} (S : ExpSpec E) (d : E → Nat) (F : E → List (CenteredSeg C))
    (es : List E) (hs : StrictlyDesc S es) (xs : List (Segment C E))
    (hF : ∀ a ∈ es, F a = levelSetTemperedList S a xs) (hc : ∀ s ∈ xs, s.center ∈ es) :
    langlandsToBZRaw (es.map fun a => (LanglandsBlock.mk (d a) (MSet.ofList (F a)) a)) =
      MSet.ofList xs := by
  induction es generalizing xs with
  | nil =>
    cases xs with
    | nil => rfl
    | cons x xs => cases hc x (List.mem_cons_self ..)
  | cons a es ih =>
    obtain ⟨ys, h1, h2, h3⟩ := split S a xs
    have hs' := (sd_cons S a es).1 hs
    have := ih hs'.2 ys (by
      intro b hb
      rw [hF b (List.mem_cons_of_mem _ hb), h2 b (ne_of_lt S (hs'.1 b hb))]) (by
      intro s hs
      rcases List.mem_cons.1 (hc s (h3 s hs).1) with e | h
      · exact absurd e (h3 s hs).2
      · exact h)
    rw [← h1, ← hF a (List.mem_cons_self ..)]
    exact congrArg (MSet.append (MSet.ofList ((F a).map (tw a)))) this

theorem bl_raw {C E : Type} (CS : CuspSpec C) (S : ExpSpec E) (xs : List (Segment C E)) :
    langlandsToBZRaw (bzListToLanglandsBlocks CS S xs) = MSet.ofList xs :=
  regroup S _ (fun a => levelSetTemperedList S a xs) _ (sd_dist S xs) xs (fun _ _ => rfl)
    (fun s hs => (mem_dist S _ xs).2 ⟨s, hs, rfl⟩)

theorem sum_app {α : Type} (f : α → Nat) (a b : MSet α) :
    MSet.sumNat f (MSet.append a b) = MSet.sumNat f a + MSet.sumNat f b := by
  induction a using Quot.ind with
  | _ a =>
  induction b using Quot.ind with
  | _ b =>
  show listSumNat f (a ++ b) = listSumNat f a + listSumNat f b
  induction a with
  | nil => simp [listSumNat]
  | cons x a ih => simp only [List.cons_append, listSumNat, ih]; omega

theorem deg_tw {C E : Type} (CS : CuspSpec C) (e : E) (a : MSet (CenteredSeg C)) :
    MSet.sumNat (Segment.segDeg CS) (MSet.map (tw e) a) = temperedDeg CS a := by
  induction a using Quot.ind with
  | _ a =>
  show listSumNat _ (a.map (tw e)) = listSumNat _ a
  induction a with
  | nil => rfl
  | cons x a ih => simp only [List.map_cons, listSumNat, ih]; rfl

theorem raw_deg {C E : Type} (CS : CuspSpec C) (bs : List (LanglandsBlock C E))
    (h : ∀ b ∈ bs, temperedDeg CS b.tempered = b.blockDeg) :
    bzDeg CS (langlandsToBZRaw bs) = listSumNat LanglandsBlock.blockDeg bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    show MSet.sumNat _ (MSet.append (MSet.map (tw b.exp) b.tempered) (langlandsToBZRaw bs)) = _
    rw [sum_app, deg_tw, h b (List.mem_cons_self ..)]
    exact congrArg (b.blockDeg + ·) this

theorem scale_add {E : Type} (S : ExpSpec E) (m n : Nat) (x : E) :
    S.scaleNat (m + n) x = S.add (S.scaleNat m x) (S.scaleNat n x) := by
  induction m with
  | zero => rw [Nat.zero_add]; exact (S.zero_add _).symm
  | succ m ih =>
    rw [Nat.succ_add]
    show S.add x _ = S.add (S.add x _) _
    rw [ih, S.add_assoc]

theorem exp_app {α E : Type} (S : ExpSpec E) (f : α → E) (a b : MSet α) :
    MSet.sumExp S f (MSet.append a b) = S.add (MSet.sumExp S f a) (MSet.sumExp S f b) := by
  induction a using Quot.ind with
  | _ a =>
  induction b using Quot.ind with
  | _ b =>
  show listSumExp S f (a ++ b) = S.add (listSumExp S f a) (listSumExp S f b)
  induction a with
  | nil => exact (S.zero_add _).symm
  | cons x a ih => simp only [List.cons_append, listSumExp, ih, S.add_assoc]

theorem exp_tw {C E : Type} (CS : CuspSpec C) (S : ExpSpec E) (e : E) (a : MSet (CenteredSeg C)) :
    bzCentralExp CS S (MSet.map (tw e) a) = S.scaleNat (temperedDeg CS a) e := by
  induction a using Quot.ind with
  | _ a =>
  show listSumExp S (fun s : Segment C E => S.scaleNat (s.segDeg CS) s.center) (a.map (tw e)) =
    S.scaleNat (listSumNat (CenteredSeg.segDeg CS) a) e
  induction a with
  | nil => rfl
  | cons x a ih => simp only [List.map_cons, listSumExp, listSumNat, ih, scale_add]; rfl

theorem raw_exp {C E : Type} (CS : CuspSpec C) (S : ExpSpec E) (bs : List (LanglandsBlock C E))
    (h : ∀ b ∈ bs, temperedDeg CS b.tempered = b.blockDeg) :
    listSumExp S (fun b => S.scaleNat b.blockDeg b.exp) bs =
      bzCentralExp CS S (langlandsToBZRaw bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have h1 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have h2 := exp_tw CS S b.exp b.tempered
    rw [h b (List.mem_cons_self ..)] at h2
    have h3 := exp_app S (fun s : Segment C E => S.scaleNat (s.segDeg CS) s.center)
      (MSet.map (tw b.exp) b.tempered) (langlandsToBZRaw bs)
    refine Eq.trans ?_ h3.symm
    show S.add (S.scaleNat b.blockDeg b.exp) _ =
      S.add (bzCentralExp CS S (MSet.map (tw b.exp) b.tempered)) (bzCentralExp CS S (langlandsToBZRaw bs))
    rw [h2, ← h1]

theorem map_app {α β : Type} (f : α → β) (a b : MSet α) :
    MSet.map f (MSet.append a b) = MSet.append (MSet.map f a) (MSet.map f b) := by
  induction a using Quot.ind with
  | _ a =>
  induction b using Quot.ind with
  | _ b =>
  show MSet.ofList ((a ++ b).map f) = MSet.ofList (a.map f ++ b.map f)
  rw [List.map_append]

theorem part_tw {C E : Type} (CS : CuspSpec C) (e : E) (t : MSet (CenteredSeg C)) :
    innerPartition CS t = MSet.map (Segment.segDeg CS) (MSet.map (tw e) t) := by
  induction t using Quot.ind with
  | _ t =>
  show MSet.ofList (t.map (CenteredSeg.segDeg CS)) =
    MSet.ofList ((t.map (tw e)).map (Segment.segDeg CS))
  rw [List.map_map]; rfl

theorem raw_part {C E : Type} (CS : CuspSpec C) (bs : List (LanglandsBlock C E)) :
    MSet.concat (bs.map (fun b => innerPartition CS b.tempered)) =
      bzSegmentDegrees CS (langlandsToBZRaw bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    refine Eq.trans ?_ (map_app (Segment.segDeg CS)
      (MSet.map (tw b.exp) b.tempered) (langlandsToBZRaw bs)).symm
    rw [← part_tw]
    exact congrArg (MSet.append (innerPartition CS b.tempered)) ih

theorem lv_nil {C E : Type} (S : ExpSpec E) (a : E) (xs : List (Segment C E))
    (h : ∀ s ∈ xs, s.center ≠ a) : levelSetTemperedList S a xs = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [lv_neg S a x _ (h x (List.mem_cons_self ..))]
    exact ih (fun s hs => h s (List.mem_cons_of_mem _ hs))

theorem lv_tw_eq {C E : Type} (S : ExpSpec E) (a : E) (cs : List (CenteredSeg C))
    (xs : List (Segment C E)) :
    levelSetTemperedList S a (cs.map (tw a) ++ xs) = cs ++ levelSetTemperedList S a xs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, List.cons_append, lv_pos S a _ _ rfl, ih]; rfl

theorem lv_tw_ne {C E : Type} (S : ExpSpec E) (a b : E) (hab : a ≠ b) (cs : List (CenteredSeg C))
    (xs : List (Segment C E)) :
    levelSetTemperedList S b (cs.map (tw a) ++ xs) = levelSetTemperedList S b xs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, List.cons_append, lv_neg S b _ _ hab, ih]

theorem dist_tw {C E : Type} (S : ExpSpec E) (a : E) (c : CenteredSeg C) (cs : List (CenteredSeg C))
    (xs : List (Segment C E)) (h : ∀ b ∈ distinctExpsDesc S xs, S.lt b a) :
    distinctExpsDesc S ((c :: cs).map (tw a) ++ xs) = a :: distinctExpsDesc S xs := by
  induction cs generalizing c with
  | nil =>
    show insertDescUnique S a (distinctExpsDesc S xs) = _
    cases hd : distinctExpsDesc S xs with
    | nil => rfl
    | cons y ys => exact ins_gt S (h y (by rw [hd]; exact List.mem_cons_self ..)) _
  | cons c' cs ih =>
    show insertDescUnique S a (distinctExpsDesc S ((c' :: cs).map (tw a) ++ xs)) = _
    rw [ih c', ins_eq]

theorem back {C E : Type} (CS : CuspSpec C) (S : ExpSpec E) (bs : List (LanglandsBlock C E))
    (h0 : ∀ b ∈ bs, 0 < b.blockDeg)
    (h : ∀ b ∈ bs, temperedDeg CS b.tempered = b.blockDeg)
    (hs : StrictlyDesc S (bs.map LanglandsBlock.exp)) :
    ∃ xs, langlandsToBZRaw bs = MSet.ofList xs ∧
      distinctExpsDesc S xs = bs.map LanglandsBlock.exp ∧
      ∀ b ∈ bs, LanglandsBlock.mk
        (listSumNat (CenteredSeg.segDeg CS) (levelSetTemperedList S b.exp xs))
        (MSet.ofList (levelSetTemperedList S b.exp xs)) b.exp = b := by
  induction bs with
  | nil => exact ⟨[], rfl, rfl, fun b hb => by cases hb⟩
  | cons b bs ih =>
    have hs' := (sd_cons S b.exp (bs.map LanglandsBlock.exp)).1 hs
    obtain ⟨xs, h1, h2, h3⟩ := ih (fun b hb => h0 b (List.mem_cons_of_mem _ hb))
      (fun b hb => h b (List.mem_cons_of_mem _ hb)) hs'.2
    have hb0 := h0 b (List.mem_cons_self ..)
    have hb := h b (List.mem_cons_self ..)
    clear h h0 hs ih
    obtain ⟨d, t, e⟩ := b
    obtain ⟨cs, rfl⟩ := Quot.exists_rep t
    have hlt : ∀ b ∈ distinctExpsDesc S xs, S.lt b e := by rw [h2]; exact hs'.1
    have hd : listSumNat (CenteredSeg.segDeg CS) cs = d := hb
    refine ⟨cs.map (tw e) ++ xs, ?_, ?_, ?_⟩
    · exact congrArg (MSet.append (MSet.ofList (cs.map (tw e)))) h1
    · cases cs with
      | nil =>
        have : 0 < d := hb0
        rw [← hd] at this
        exact absurd this (Nat.lt_irrefl 0)
      | cons c cs => rw [dist_tw S e c cs xs hlt, h2]; rfl
    · intro b hb
      rcases List.mem_cons.1 hb with hbe | hb
      · subst hbe
        have : levelSetTemperedList S e (cs.map (tw e) ++ xs) = cs := by
          rw [lv_tw_eq, lv_nil S e xs, List.append_nil]
          intro s hs he
          exact S.lt_irrefl _ (hlt e ((mem_dist S e xs).2 ⟨s, hs, he⟩))
        simp only [this, hd]; rfl
      · rw [lv_tw_ne S e b.exp (ne_of_lt S (hs'.1 _ (List.mem_map_of_mem hb))).symm]
        exact h3 b hb

theorem valid {C E : Type} (CS : CuspSpec C) (S : ExpSpec E) (xs : List (Segment C E)) :
    ValidLanglands CS S (bzDeg CS (MSet.ofList xs)) (bzListToLanglandsBlocks CS S xs) := by
  have hm : ∀ b ∈ bzListToLanglandsBlocks CS S xs, temperedDeg CS b.tempered = b.blockDeg := by
    intro b hb
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hb
    rfl
  refine ⟨?_, hm, ?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    obtain ⟨s, hs, hsa⟩ := (mem_dist S a xs).1 ha
    show 0 < listSumNat (CenteredSeg.segDeg CS) (levelSetTemperedList S a xs)
    cases hl : levelSetTemperedList S a xs with
    | nil =>
      exfalso
      have : s.core ∈ levelSetTemperedList S a xs := by
        unfold levelSetTemperedList
        exact List.mem_map_of_mem (List.mem_filter.2 ⟨hs, by simp [hsa]⟩)
      rw [hl] at this
      cases this
    | cons c cs =>
      have : 0 < CenteredSeg.segDeg CS c := Nat.mul_pos (CS.deg_pos _) (Nat.succ_pos _)
      exact Nat.lt_of_lt_of_le this (Nat.le_add_right _ _)
  · rw [← raw_deg CS _ hm, bl_raw]
  · have : (bzListToLanglandsBlocks CS S xs).map LanglandsBlock.exp = distinctExpsDesc S xs := by
      unfold bzListToLanglandsBlocks
      rw [List.map_map]
      exact List.map_id _
    rw [this]; exact sd_dist S xs

def toLraw {C E : Type} (CS : CuspSpec C) (S : ExpSpec E) :
    MSet (Segment C E) → List (LanglandsBlock C E) :=
  Quot.lift (bzListToLanglandsBlocks CS S) (fun _ _ h => bl_perm CS S h)

theorem toL_valid {C E : Type} (CS : CuspSpec C) (S : ExpSpec E) (n : Nat)
    (M : BZMultisegment CS E n) : ValidLanglands CS S n (toLraw CS S M.1) := by
  obtain ⟨m, hm⟩ := M
  obtain ⟨xs, rfl⟩ := Quot.exists_rep m
  subst hm
  exact valid CS S xs

theorem part3 (C E : Type) (CS : CuspSpec C) (S : ExpSpec E) (n : Nat) :
      ∃ (toBZ : LanglandsDatum CS S n → BZMultisegment CS E n)
        (toL : BZMultisegment CS E n → LanglandsDatum CS S n),
        (∀ L, (toBZ L).1 = langlandsToBZRaw L.1) ∧
        (∀ xs (h : bzDeg CS (MSet.ofList xs) = n),
          (toL ⟨MSet.ofList xs, h⟩).1 = bzListToLanglandsBlocks CS S xs) ∧
        (∀ L, toL (toBZ L) = L) ∧
        (∀ M, toBZ (toL M) = M) ∧
        (∀ L, langlandsCentralExp L = bzCentralExp CS S (toBZ L).1) ∧
        (∀ L, langlandsRefinedPartition L = bzSegmentDegrees CS (toBZ L).1) := by
  refine ⟨fun L => ⟨langlandsToBZRaw L.1, (raw_deg CS L.1 L.2.deg_match).trans L.2.total_deg⟩,
    fun M => ⟨toLraw CS S M.1, toL_valid CS S n M⟩, fun _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro L
    apply Subtype.ext
    obtain ⟨xs, h1, h2, h3⟩ := back CS S L.1 L.2.pos_deg L.2.deg_match L.2.strict_exp
    show toLraw CS S (langlandsToBZRaw L.1) = L.1
    rw [h1]
    show bzListToLanglandsBlocks CS S xs = L.1
    unfold bzListToLanglandsBlocks
    rw [h2, List.map_map]
    exact (List.map_congr_left h3).trans (List.map_id _)
  · intro M
    apply Subtype.ext
    obtain ⟨m, hm⟩ := M
    obtain ⟨xs, rfl⟩ := Quot.exists_rep m
    exact bl_raw CS S xs
  · intro L; exact raw_exp CS S L.1 L.2.deg_match
  · intro L; exact raw_part CS L.1

theorem co_head {E : Type} (S : ExpSpec E) (m : Nat) (a : E) (xs : List (Nat × E)) :
    (∃ k t, coarsenByExp S ((m, a) :: xs) = (k, a) :: t) ∧
    (((∀ p ∈ (m, a) :: xs, 0 < p.1) → ∀ p ∈ coarsenByExp S ((m, a) :: xs), 0 < p.1) ∧
      listSumNat Prod.fst (coarsenByExp S ((m, a) :: xs)) = listSumNat Prod.fst ((m, a) :: xs) ∧
      (WeaklyDesc S (((m, a) :: xs).map Prod.snd) →
        StrictlyDesc S ((coarsenByExp S ((m, a) :: xs)).map Prod.snd)) ∧
      (coarsenByExp S ((m, a) :: xs)).length ≤ ((m, a) :: xs).length) := by
  induction xs generalizing m a with
  | nil =>
    have e : coarsenByExp S [(m, a)] = [(m, a)] := rfl
    rw [e]
    exact ⟨⟨m, [], rfl⟩, fun h => h, rfl, fun _ => True.intro, Nat.le_refl _⟩
  | cons x xs ih =>
    obtain ⟨n, b⟩ := x
    obtain ⟨⟨k, t, hk⟩, h1, h2, h3, h4⟩ := ih n b
    rw [hk] at h1 h2 h3 h4
    by_cases hab : a = b
    · subst hab
      have e : coarsenByExp S ((m, a) :: (n, a) :: xs) = (m + k, a) :: t := by
        rw [coarsenByExp, hk]; simp
      rw [e]
      refine ⟨⟨_, _, rfl⟩, ?_, ?_, ?_, ?_⟩
      · intro h p hp
        have h' := h1 (fun p hp => h p (List.mem_cons_of_mem _ hp))
        rcases List.mem_cons.1 hp with e | hp
        · rw [e]; exact Nat.lt_of_lt_of_le (h (m, a) (List.mem_cons_self ..)) (Nat.le_add_right _ _)
        · exact h' p (List.mem_cons_of_mem _ hp)
      · simp only [listSumNat] at h2 ⊢; omega
      · intro h; exact h3 h.2
      · simp only [List.length_cons] at h4 ⊢; omega
    · have e : coarsenByExp S ((m, a) :: (n, b) :: xs) = (m, a) :: (k, b) :: t := by
        rw [coarsenByExp, hk]; simp [hab]
      rw [e]
      refine ⟨⟨_, _, rfl⟩, ?_, ?_, ?_, ?_⟩
      · intro h p hp
        have h' := h1 (fun p hp => h p (List.mem_cons_of_mem _ hp))
        rcases List.mem_cons.1 hp with e | hp
        · rw [e]; exact h (m, a) (List.mem_cons_self ..)
        · exact h' p hp
      · simp only [listSumNat] at h2 ⊢; omega
      · intro h
        refine ⟨?_, h3 h.2⟩
        rcases h.1 with h | h
        · exact h
        · exact absurd h.symm hab
      · simp only [List.length_cons] at h4 ⊢; omega

theorem sum_rep (n : Nat) :
    listSumNat (CenteredSeg.segDeg unitCuspSpec) (List.replicate n ⟨(), 0⟩) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    show 1 * (0 + 1) + listSumNat (CenteredSeg.segDeg unitCuspSpec) (List.replicate n ⟨(), 0⟩) = _
    rw [ih]; omega

theorem mkvalid (n : Nat) (hn : 2 ≤ n) (cs : List (CenteredSeg Unit))
    (h : listSumNat (CenteredSeg.segDeg unitCuspSpec) cs = n) :
    ValidLanglands unitCuspSpec halfIntExpSpec n
      [LanglandsBlock.mk n (MSet.ofList cs) (0 : Int)] := by
  refine ⟨?_, ?_, rfl, True.intro⟩
  · intro b hb
    rw [List.mem_singleton.1 hb]; show 0 < n; omega
  · intro b hb
    rw [List.mem_singleton.1 hb]; exact h

theorem part5 (n : Nat) (hn : 2 ≤ n) :
      ∃ (L_st L_ps : LanglandsDatum unitCuspSpec halfIntExpSpec n),
        langlandsToBZRaw L_st.1 = steinbergBZRaw n ∧
        langlandsToBZRaw L_ps.1 = principalBZRaw n ∧
        langlandsParabolic L_st = [n] ∧
        langlandsParabolic L_ps = [n] ∧
        langlandsExps L_st = [0] ∧
        langlandsExps L_ps = [0] ∧
        MSet.card (langlandsRefinedPartition L_st) = 1 ∧
        MSet.card (langlandsRefinedPartition L_ps) = n ∧
        L_st ≠ L_ps := by
  have h1 := mkvalid n hn [⟨(), n - 1⟩] (by
    show 1 * (n - 1 + 1) + 0 = n; omega)
  have h2 := mkvalid n hn (List.replicate n ⟨(), 0⟩) (sum_rep n)
  have c1 : MSet.card (langlandsRefinedPartition
      (⟨_, h1⟩ : LanglandsDatum unitCuspSpec halfIntExpSpec n)) = 1 := rfl
  have c2 : MSet.card (langlandsRefinedPartition
      (⟨_, h2⟩ : LanglandsDatum unitCuspSpec halfIntExpSpec n)) = n := by
    show ((List.replicate n (CenteredSeg.mk () 0)).map
      (CenteredSeg.segDeg unitCuspSpec) ++ []).length = n
    simp
  refine ⟨⟨_, h1⟩, ⟨_, h2⟩, rfl, ?_, rfl, rfl, rfl, rfl, c1, c2, ?_⟩
  · show MSet.ofList ((List.replicate n (CenteredSeg.mk () 0)).map (tw (0 : Int)) ++ []) = _
    rw [List.append_nil, List.map_replicate]; rfl
  · intro h
    rw [h, c2] at c1
    omega

end OMA.Aux302322

open OMA.S_mo_302322 OMA.Aux302322 in
theorem OMA.solution : type_of% @OMA.S_mo_302322.main := by
  refine ⟨?_, ?_, part3, ?_, part5⟩
  · intro C E S s
    obtain ⟨c, x, y, k, h⟩ := s
    have h2 : (2 * (k : Int)) = (k : Int) + (k : Int) := by omega
    have h' := h
    rw [h2, S.half_add] at h'
    subst h'
    constructor
    · simp only [segmentToEndpoint, endpointToSegment,
        S.add_assoc, S.add_neg, S.add_zero]
    · show S.add (S.add x (S.half k)) (S.add x (S.half k)) =
        S.add x (S.add x (S.add (S.half k) (S.half k)))
      rw [S.add_assoc, ← S.add_assoc (S.half k) x, S.add_comm (S.half k) x, S.add_assoc x]
  · intro C E S s
    obtain ⟨⟨c, k⟩, e⟩ := s
    show Segment.mk _ (S.add (S.add e (S.neg (S.half k))) (S.half k)) = _
    rw [S.add_assoc, S.add_comm (S.neg _), S.add_neg, S.add_zero]
    rfl
  · intro E S xs h0 hw
    cases xs with
    | nil => exact ⟨h0, rfl, True.intro, Nat.le_refl _⟩
    | cons x xs =>
      obtain ⟨m, a⟩ := x
      obtain ⟨_, h1, h2, h3, h4⟩ := co_head S m a xs
      exact ⟨h1 h0, h2, h3 hw, h4⟩
