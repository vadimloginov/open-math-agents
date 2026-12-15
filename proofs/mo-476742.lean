import OMAStatements.S_mo_476742
import Mathlib

-- Problem: mo-476742
-- Upstream: https://mathoverflow.net/questions/476742
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_476742
open OMA.S_mo_476742 Ordinal Order
abbrev O := Ordinal.{0}
variable {a b x : O} {f g : O → SignSeq}

lemma cz (f : O → SignSeq) : cumLen f 0 = 0 := by
  simp [cumLen]
lemma cs (f : O → SignSeq) (b : O) :
    cumLen f (b + 1) = cumLen f b + (f b).len := by
  unfold cumLen
  rw [limitRecOn_add_one]
lemma cl (f : O → SignSeq) (h : IsSuccLimit b) :
    cumLen f b = ⨆ i : Set.Iio b, cumLen f i.val := by
  unfold cumLen
  rw [limitRecOn_limit _ _ _ _ h]

lemma cm (f : O → SignSeq) : Monotone (cumLen f) := by
  intro i j
  induction j using Ordinal.limitRecOn with
  | zero => intro h; rw [nonpos_iff_eq_zero.mp h]
  | add_one j ih =>
    intro h
    rcases h.eq_or_lt with rfl | l
    · exact le_rfl
    rw [cs]
    exact (ih (lt_add_one_iff.mp l)).trans le_self_add
  | limit j hj _ =>
    intro h
    rcases h.eq_or_lt with rfl | l
    · exact le_rfl
    rw [cl f hj]
    exact Ordinal.le_iSup (fun k : Set.Iio j => cumLen f k.val) ⟨i,l⟩

lemma hit (h : x < cumLen f b) : ∃ i < b, x < cumLen f (succ i) := by
  induction b using Ordinal.limitRecOn with
  | zero => rw [cz] at h; exact (not_lt_of_ge zero_le h).elim
  | add_one i _ => exact ⟨i, lt_succ i, h⟩
  | limit j hj ih =>
    rw [cl f hj, Ordinal.lt_iSup_iff] at h
    obtain ⟨i,hi⟩ := h
    obtain ⟨k,hk,e⟩ := ih i i.property hi
    exact ⟨k,hk.trans i.property,e⟩

lemma idx (l : cumLen f b ≤ x) (r : x < cumLen f (succ b)) :
    blockIdx f x = b := by
  unfold blockIdx
  let S := {i | x < cumLen f (succ i)}
  have m : b ∈ S := r
  refine le_antisymm (csInf_le' m) (le_of_not_gt fun h => ?_)
  have t : x < cumLen f (succ (sInf S)) := csInf_mem ⟨b,m⟩
  exact t.not_ge ((cm f (succ_le_iff.mpr h)).trans l)

lemma locate (h : x < cumLen f a) :
    ∃ i < a, cumLen f i ≤ x ∧ x < cumLen f (succ i) := by
  obtain ⟨i,hi,e⟩ := hit h
  let S := {j | x < cumLen f (succ j)}
  have m : i ∈ S := e
  refine ⟨sInf S, (csInf_le' m).trans_lt hi, le_of_not_gt ?_, csInf_mem ⟨i,m⟩⟩
  intro l
  obtain ⟨k,hk,t⟩ := hit l
  exact hk.not_ge (csInf_le' (show k ∈ S from t))

lemma bound (h : ∀ i < b, (f i).len ≤ a) : cumLen f b ≤ a * b := by
  induction b using Ordinal.limitRecOn with
  | zero => simp [cz]
  | add_one i ih =>
    rw [cs, mul_add, mul_one]
    exact add_le_add (ih fun j hj => h j (hj.trans (lt_succ i))) (h i (lt_succ i))
  | limit i hi ih =>
    rw [cl f hi]
    refine Ordinal.iSup_le fun j => ?_
    exact (ih j j.property fun k hk => h k (hk.trans j.property)).trans
      (mul_le_mul_right j.property.le a)

lemma lower (h : ∀ i, 0 < (f i).len) (b : O) : b ≤ cumLen f b := by
  induction b using Ordinal.limitRecOn with
  | zero => exact zero_le
  | add_one i ih =>
    rw [cs]
    exact add_le_add ih (one_le_iff_pos.mpr (h i))
  | limit i hi ih =>
    by_contra! e
    have t := hi.succ_lt e
    exact (lt_succ _).not_ge ((ih _ t).trans (cm f t.le))


lemma ce (h : ∀ i < b, f i = g i) : cumLen f b = cumLen g b := by
  induction b using Ordinal.limitRecOn with
  | zero => rw [cz,cz]
  | add_one i ih =>
    rw [cs,cs,ih (fun j hj => h j (hj.trans (lt_succ i))), h i (lt_succ i)]
  | limit i hi ih =>
    rw [cl f hi,cl g hi]
    exact iSup_congr fun j => ih j j.property fun k hk => h k (hk.trans j.property)

lemma same (h : ∀ i < b, f i = g i) (hx : x < cumLen f b)
    {u v : O} (p : x < (concatFamily u f).len) (q : x < (concatFamily v g).len) :
    (concatFamily u f).val x p = (concatFamily v g).val x q := by
  obtain ⟨i,hi,l,r⟩ := locate hx
  have e := ce (f := f) (g := g) (b := i) fun j hj => h j (hj.trans hi)
  have d := ce (f := f) (g := g) (b := succ i) fun j hj =>
    h j ((le_of_lt_succ hj).trans_lt hi)
  have k := idx (f := g) (b := i) (x := x) (e ▸ l) (d ▸ r)
  simp only [concatFamily,idx l r,k,e,h i hi]

lemma extS {s t : SignSeq} (e : s.len = t.len)
    (h : ∀ x p q, s.val x p = t.val x q) : s = t := by
  cases s
  cases t
  dsimp at *
  subst_vars
  congr
  funext x p
  exact h x p p

lemma fixed {s : SignSeq} (h : s.len ≤ a) : trunc a s = s :=
  extS (min_eq_right h) fun _ _ _ => rfl

lemma pc (s : SignSeq) (i : O) : posCount s i ≤ i := by
  induction i using Ordinal.limitRecOn with
  | zero => simp [posCount]
  | add_one i ih =>
    unfold posCount at *
    rw [limitRecOn_add_one]
    split_ifs
    · exact add_le_add ih le_rfl
    all_goals exact ih.trans le_self_add
  | limit i hi ih =>
    unfold posCount
    rw [limitRecOn_limit _ _ _ _ hi]
    exact Ordinal.iSup_le fun j => (ih j j.property).trans j.property.le

lemma pct (s : SignSeq) (h : a ≤ s.len) (l : b ≤ a) :
    posCount (trunc a s) b = posCount s b := by
  induction b using Ordinal.limitRecOn with
  | zero => simp [posCount]
  | add_one i ih =>
    have t : i < a := (lt_succ i).trans_le l
    have u : i < (trunc a s).len := lt_min t (t.trans_le h)
    have e := ih t.le
    unfold posCount at e ⊢
    rw [limitRecOn_add_one,limitRecOn_add_one,dif_pos u,dif_pos (t.trans_le h),e]
    rfl
  | limit i hi ih =>
    unfold posCount
    rw [limitRecOn_limit _ _ _ _ hi,limitRecOn_limit _ _ _ _ hi]
    exact iSup_congr fun j => ih j j.property (j.property.le.trans l)

noncomputable def blocks (z : Bool) (s : SignSeq) (i : O) :=
  constSignSeq (omega0 ^ (posCount s i + 1))
    (if h : i < s.len then (if z then s.val i h else !(s.val i h)) else z)

lemma agree (z : Bool) (s : SignSeq) (h : a ≤ s.len) :
    ∀ i < a, blocks z s i = blocks z (trunc a s) i := by
  intro i hi
  unfold blocks
  rw [pct s h hi.le, dif_pos (hi.trans_le h),
    dif_pos (show i < (trunc a s).len from lt_min hi (hi.trans_le h))]
  rfl

lemma pa (e : omega0 ^ a = a) : IsPrincipal (· + ·) a := by
  exact e ▸ isPrincipal_add_omega0_opow a
lemma pm (e : omega0 ^ a = a) : IsPrincipal (· * ·) a := by
  simpa only [e] using isPrincipal_mul_omega0_opow_opow a
lemma ow (e : omega0 ^ a = a) : omega0 < a := by
  have p : 0 < a := e ▸ opow_pos a omega0_pos
  have q : 1 < a := e ▸ one_lt_opow.mpr ⟨one_lt_omega0,p.ne'⟩
  exact (left_lt_opow one_lt_omega0 q).trans_eq e

lemma small (e : omega0 ^ a = a) (z : Bool) (s : SignSeq) (h : b < a) :
    cumLen (blocks z s) b < a := by
  apply lt_of_le_of_lt (bound (a := omega0 ^ (b + 1)) ?_)
  · exact pm e (((opow_lt_opow_iff_right one_lt_omega0).mpr
      (pa e h (one_lt_omega0.trans (ow e)))).trans_eq e) h
  intro i hi
  exact opow_le_opow_right omega0_pos (add_le_add ((pc s i).trans hi.le) le_rfl)


lemma full (e : omega0 ^ a = a) (z : Bool) (s : SignSeq) :
    cumLen (blocks z s) a = a := by
  have ha := isSuccLimit_of_isPrincipal_add (one_lt_omega0.trans (ow e)) (pa e)
  refine le_antisymm ?_ (lower (fun i => opow_pos _ omega0_pos) a)
  rw [cl _ ha]
  exact Ordinal.iSup_le fun i => (small e z s i.property).le

lemma body (e : omega0 ^ a = a) (z : Bool) (s : SignSeq) (h : a ≤ s.len) :
    a ≤ (omegaBody z s).len ∧ trunc a (omegaBody z s) = omegaBody z (trunc a s) := by
  have l : a ≤ (omegaBody z s).len := (full e z s).ge.trans (cm _ h)
  have r : (omegaBody z (trunc a s)).len = a := by
    change cumLen (blocks z (trunc a s)) (min a s.len) = a
    rw [min_eq_left h,full e]
  refine ⟨l, extS ((min_eq_left l).trans r.symm) ?_⟩
  intro i p q
  have t : i < a := lt_of_lt_of_le p (min_le_left _ _)
  exact same (agree z s h) (t.trans_eq (full e z s).symm)
    (u := s.len) (v := (trunc a s).len) (lt_of_lt_of_le p (min_le_right _ _)) q

lemma dropTail {s : SignSeq} (t : SignSeq) (h : a ≤ s.len) :
    trunc a (append s t) = trunc a s := by
  apply extS
  · exact (min_eq_left (h.trans le_self_add)).trans (min_eq_left h).symm
  intro i p q
  have l : i < s.len := lt_of_lt_of_le q (min_le_right _ _)
  simp only [trunc,append,dif_pos l]

lemma keepLeft (e : omega0 ^ a = a) {s t : SignSeq} (l : s.len < a) (r : a ≤ t.len) :
    trunc a (append s t) = append s (trunc a t) := by
  apply extS
  · change min a (s.len + t.len) = s.len + min a t.len
    rw [min_eq_left (r.trans le_add_self),min_eq_left r,(pa e).add_eq_right l]
  intro i p q
  have u : i < a := lt_of_lt_of_le p (min_le_left _ _)
  have v := (Ordinal.sub_le_self i s.len).trans_lt u
  dsimp only [trunc,append]
  rw [dif_pos (v.trans_le r),dif_pos (lt_min v (v.trans_le r))]

lemma singleShort (e : omega0 ^ a = a) (z : Bool) (t s : SignSeq)
    (ht : t.len ≤ omega0) (h : s.len < a) : (termSignSeq z t s).len < a := by
  have u : (realTail s t).len ≤ omega0 ^ posCount s s.len * t.len :=
    bound (f := fun k => constSignSeq (omega0 ^ posCount s s.len)
      (if p : k < t.len then t.val k p else true)) fun _ _ => le_rfl
  have v := ((opow_lt_opow_iff_right one_lt_omega0).mpr ((pc s s.len).trans_lt h)).trans_eq e
  exact pa e (pa e (one_lt_omega0.trans (ow e)) (small e z s h))
    (u.trans_lt (pm e v (ht.trans_lt (ow e))))

lemma singleLong (e : omega0 ^ a = a) (z : Bool) (t s : SignSeq) (h : a ≤ s.len) :
    a ≤ (termSignSeq z t s).len ∧
    trunc a (termSignSeq z t s) = termSignSeq z emptySignSeq (trunc a s) := by
  obtain ⟨l,d⟩ := body e z s h
  have u : a ≤ (append (constSignSeq 1 z) (omegaBody z s)).len := l.trans le_add_self
  refine ⟨u.trans le_self_add, ?_⟩
  unfold termSignSeq
  rw [dropTail _ u,keepLeft e (show (constSignSeq 1 z).len < a from
    one_lt_omega0.trans (ow e)) l,d]
  symm
  generalize append (constSignSeq 1 z) (omegaBody z (trunc a s)) = w
  apply extS
  · simp only [append,realTail,concatFamily,emptySignSeq,cz,add_zero]
  intro i p q
  simp only [append,dif_pos q]


lemma cut {c : O} (e : omega0 ^ a = a) (h : a < cumLen f c)
    (l : cumLen f b < a) (r : a < cumLen f (succ b)) :
    trunc a (concatFamily c f) = append (concatFamily b f) (trunc a (f b)) := by
  have t : a ≤ (f b).len := by
    by_contra! p
    rw [succ_eq_add_one,cs] at r
    exact r.not_ge (pa e l p).le
  apply extS
  · change min a (cumLen f c) = cumLen f b + min a (f b).len
    rw [min_eq_left h.le,min_eq_left t,(pa e).add_eq_right l]
  intro i p q
  have u : i < a := lt_of_lt_of_le p (min_le_left _ _)
  by_cases k : i < cumLen f b
  · dsimp only [trunc,append,concatFamily]
    rw [dif_pos k]
  have v := (Ordinal.sub_le_self i (cumLen f b)).trans_lt u
  have m := idx (le_of_not_gt k) (u.trans r)
  dsimp only [trunc,append,concatFamily]
  rw [dif_neg k,m,dif_pos (lt_min v (v.trans_le t)),
    dif_pos (v.trans_le t)]

end OMA.Aux_mo_476742

open OMA.Aux_mo_476742 OMA.S_mo_476742

theorem OMA.solution : type_of% @OMA.S_mo_476742.main := by
  intro a e
  constructor
  · intro z t s ht
    exact ⟨fun h => ⟨singleShort e z t s ht h, fixed (singleShort e z t s ht h).le⟩,
      singleLong e z t s⟩
  intro c z t s ht f X
  refine ⟨fun h => fixed h, fun h => ?_⟩
  change a < cumLen f c at h
  obtain ⟨b,hb,l,r⟩ := locate h
  refine ⟨b, ⟨hb,l,r,?_,?_⟩,?_⟩
  · intro d
    exact extS ((min_eq_left h.le).trans d.symm) fun _ _ _ => rfl
  · intro k
    have u : a ≤ (s b).len := by
      by_contra! p
      have v : (f b).len < a := singleShort e _ _ _ (ht b hb) p
      rw [Order.succ_eq_add_one,cs] at r
      exact r.not_ge (pa e k v).le
    refine ⟨u, (cut e h k r).trans ?_⟩
    exact congrArg (append (concatFamily b f)) (singleLong e (z b) (t b) (s b) u).2
  · intro i hi
    exact (idx hi.2.1 hi.2.2.1).symm.trans (idx l r)

