import OMAStatements.S_mo_432216
import Mathlib

-- Problem: mo-432216
-- Upstream: https://mathoverflow.net/questions/432216
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_432216
namespace OMA.Aux_mo_432216

variable (S : Sections)

lemma onto (q : ℕ) : Function.Surjective (S.delta q) := by
  intro y
  let a : ℕ → S.X.obj q := fun n => ∑ i ∈ Finset.range n, (y i).val
  have ha (n : ℕ) : a (n+1) = a n + (y n).val := Finset.sum_range_succ _ _
  obtain ⟨b, hb, _⟩ := S.glue q (fun n => (S.restriction n).f q (a n)) (by
    intro n
    change (S.step n).f q ((S.restrictStage (n+1)).f q (S.restrictU.f q (a (n+1)))) = _
    rw [S.step_res]
    change (S.restriction n).f q (a (n+1)) = _
    rw [ha, map_add, show (S.restriction n).f q (y n).val = 0 from (y n).property, add_zero])
  obtain ⟨c, hc⟩ := S.liftSection q b
  refine ⟨fun n => ⟨c - a n, ?_⟩, ?_⟩
  · change (S.restriction n).f q (c - a n) = 0
    rw [map_sub, sub_eq_zero]
    change (S.restrictStage n).f q (S.restrictU.f q c) = _
    rw [hc, hb]
  · funext n
    apply Subtype.ext
    change c - a n - (c - a (n+1)) = (y n).val
    rw [ha]
    abel

def diag (q : ℕ) : S.support.obj q →+ S.product.obj q :=
  AddMonoidHom.pi fun n => (S.toStage n).f q

lemma inj (q : ℕ) : Function.Injective (diag S q) := by
  intro x y h
  exact Subtype.ext (congrArg (fun z : (S.stage 0).obj q => z.val) (congrFun h 0))

lemma liftD (q : ℕ) (x : S.product.obj q) (h : S.delta q x = 0) :
    ∃ a, diag S q a = x := by
  have hx (n : ℕ) : (x n).val = (x 0).val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have e : x n - (S.transition n).f q (x (n+1)) = 0 := congrFun h n
      exact (congrArg Subtype.val (sub_eq_zero.mp e)).symm.trans ih
  obtain ⟨_, _, hu⟩ := S.glue q (fun _ => 0) (fun _ => map_zero _)
  have hz : S.restrictU.f q (x 0).val = 0 := by
    refine (hu _ ?_).trans (hu 0 (fun _ => map_zero _)).symm
    intro n
    rw [← hx n]
    exact (x n).property
  exact ⟨⟨_, hz⟩, funext fun n => Subtype.ext (hx n).symm⟩

lemma correct (q : ℕ) (x : S.product.obj q) (y : Previous S.product q)
    (h : S.delta q x = prevDiff S.product q y) :
    ∃ a, S.product.d q (diag S q a) = S.product.d q x ∧
      ∃ z : Previous S.total q, prevDiff S.total q z =
        (x - diag S q a, y) := by
  cases q with
  | zero =>
    obtain ⟨a, ha⟩ := liftD S 0 x h
    refine ⟨a, by rw [ha], 0, ?_⟩
    apply Prod.ext
    · change 0 = x - diag S 0 a
      rw [ha, sub_self]
    · exact Subsingleton.elim (α := PUnit) _ _
  | succ q =>
    obtain ⟨t, ht⟩ := onto S q y
    have e : S.delta (q+1) (x - S.product.d q t) = 0 := by
      rw [map_sub, h, sub_eq_zero]
      change S.product.d q y = _
      rw [← ht]
      funext n
      change (S.stage n).d q (t n - (S.transition n).f q (t (n+1))) =
        (S.stage n).d q (t n) - (S.transition n).f (q+1) ((S.stage (n+1)).d q (t (n+1)))
      rw [map_sub, (S.transition n).comm]
    obtain ⟨a, ha⟩ := liftD S _ _ e
    refine ⟨a, by rw [ha, map_sub, S.product.square, sub_zero], (t, 0), ?_⟩
    apply Prod.ext
    · change S.product.d q t = x - diag S (q+1) a
      rw [ha, sub_sub_cancel]
    · change S.delta q t - prevDiff S.product q 0 = y
      rw [map_zero, sub_zero, ht]

lemma bij (q : ℕ) : Function.Bijective (Hmap S.augmentation q) := by
  constructor
  · apply (injective_iff_map_eq_zero _).2
    intro b hb
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ b
    have h : cyclesMap S.augmentation q x ∈ Boundaries S.total q :=
      (QuotientAddGroup.eq_zero_iff _).mp hb
    apply (QuotientAddGroup.eq_zero_iff x).mpr
    cases q with
    | zero =>
      have e : cyclesMap S.augmentation 0 x = 0 := h
      change x = 0
      apply Subtype.ext
      apply inj S 0
      change diag S 0 x.val = diag S 0 0
      rw [map_zero]
      exact congrArg (fun z : Cycles S.total 0 => z.val.1) e
    | succ q =>
      obtain ⟨⟨u,v⟩, huv⟩ := h
      have hv : S.delta q u - prevDiff S.product q v = 0 :=
        congrArg Prod.snd huv
      obtain ⟨a, ha, _⟩ := correct S q u v (sub_eq_zero.mp hv)
      refine ⟨a, inj S _ ?_⟩
      change S.product.d q (diag S q a) = diag S (q+1) x.val
      rw [ha]
      exact congrArg Prod.fst huv
  · intro b
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk'_surjective _ b
    have hw : S.total.d q w.val = 0 := w.property
    have hv : S.delta q w.val.1 - prevDiff S.product q w.val.2 = 0 :=
      congrArg Prod.snd hw
    obtain ⟨a, ha, z, hz⟩ := correct S q _ _ (sub_eq_zero.mp hv)
    have ca : S.support.d q a = 0 := by
      apply inj S _
      rw [map_zero]
      exact ha.trans (congrArg Prod.fst hw)
    let c : Cycles S.support q := ⟨a, ca⟩
    refine ⟨QuotientAddGroup.mk' _ c, ?_⟩
    apply (QuotientAddGroup.eq (a := cyclesMap S.augmentation q c) (b := w)).mpr
    rw [add_comm, ← sub_eq_add_neg]
    cases q with
    | zero =>
      change w - cyclesMap S.augmentation 0 c = 0
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg Prod.fst hz.symm
      · exact Subsingleton.elim (α := PUnit) _ _
    | succ q =>
      refine ⟨z, ?_⟩
      change S.total.d q z = w.val - S.augmentation.f (q+1) a
      apply Prod.ext
      · have he := congrArg Prod.fst hz
        exact he
      · change (S.total.d q z).2 = w.val.2 - (0 : Previous S.product (q+1))
        rw [sub_zero]
        have he := congrArg Prod.snd hz
        exact he

lemma edgeLift (q : ℕ) (b : S.LimitH q) :
    ∃ c, S.edge q c = b.val := by
  choose x hx using fun n => QuotientAddGroup.mk'_surjective (Boundaries (S.stage n) q) (b.val n)
  let u : S.product.obj q := fun n => (x n).val
  have hb (n : ℕ) : x n - cyclesMap (S.transition n) q (x (n+1)) ∈
      Boundaries (S.stage n) q := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' (Boundaries (S.stage n) q) (_ - _) = 0
    rw [map_sub, hx]
    change b.val n - Hmap (S.transition n) q (QuotientAddGroup.mk' _ (x (n+1))) = 0
    rw [hx]
    exact congrFun (show S.cohomologyDelta q b.val = 0 from b.property) n
  have he : ∃ v, S.delta q u = prevDiff S.product q v := by
    cases q with
    | zero =>
      refine ⟨0, ?_⟩
      funext n
      have h : x n - cyclesMap (S.transition n) 0 (x (n+1)) = 0 := hb n
      exact congrArg (fun z : Cycles (S.stage n) 0 => z.val) h
    | succ q =>
      have h (n : ℕ) : ∃ t, (S.stage n).d q t = S.delta (q+1) u n := hb n
      choose t ht using h
      exact ⟨t, funext fun n => (ht n).symm⟩
  obtain ⟨v, hv⟩ := he
  let w : Cycles S.total q := ⟨(u,v), by
    change S.totalD q (u,v) = 0
    apply Prod.ext
    · exact funext fun n => (x n).property
    · exact sub_eq_zero.mpr hv⟩
  exact ⟨QuotientAddGroup.mk' _ w, funext hx⟩

end OMA.Aux_mo_432216

open OMA.Aux_mo_432216

theorem OMA.solution : type_of% @OMA.S_mo_432216.main := by
  intro S q
  let f := (S.edge q).comp (Hmap S.augmentation q)
  have hf (a) (n) : f a n = Hmap (S.toStage n) q a := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ a
    rfl
  have h (a) : f a ∈ S.LimitH q := by
    change S.cohomologyDelta q (f a) = 0
    funext n
    change f a n - Hmap (S.transition n) q (f a (n+1)) = 0
    rw [hf, hf, sub_eq_zero]
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ a
    rfl
  refine ⟨bij S q, f.codRestrict _ h, rfl, ?_, ?_⟩
  · intro b
    obtain ⟨c, hc⟩ := edgeLift S q b
    obtain ⟨a, rfl⟩ := (bij S q).2 c
    exact ⟨a, Subtype.ext hc⟩
  · intro n
    exact AddMonoidHom.ext fun a => hf a n
