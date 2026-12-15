import OMAStatements.S_mo_232814
import Mathlib

-- Problem: mo-232814
-- Upstream: https://mathoverflow.net/questions/232814
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_232814
open Polynomial OMA.S_mo_232814
variable {K : Type} [Field K] (p : ℕ) [hp : Fact p.Prime]

lemma shifts (a b : K) (f : K[X]) :
    unipShift a (unipShift b f) = unipShift (a+b) f := by
  simp [unipShift, comp_assoc, add_comp, add_assoc]

lemma gen [CharP K p] (f : K[X]) :
    IsUnipInvariant p f ↔ unipShift 1 f = f := by
  constructor
  · intro h
    have : Fact (1 < p) := ⟨hp.out.one_lt⟩
    simpa [ZMod.val_one] using h 1
  · intro h a
    suffices ∀ n : ℕ, unipShift (n : K) f = f from this a.val
    intro n
    induction n with
    | zero => simp [unipShift]
    | succ n ih => rw [Nat.cast_succ, ← shifts, h, ih]

lemma deg (K : Type) [Field K] : (artinSchreier K p).natDegree = p := by
  unfold artinSchreier
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  simpa using hp.out.one_lt

lemma inj (f g : K[X]) (h : f.comp (artinSchreier K p) = g.comp (artinSchreier K p)) :
    f = g := by
  have e : (f-g).comp (artinSchreier K p) = 0 := by rw [sub_comp,h,sub_self]
  have d := congrArg natDegree e
  rw [natDegree_comp, deg, natDegree_zero] at d
  obtain ⟨c,hc⟩ := natDegree_eq_zero.mp ((Nat.mul_eq_zero.mp d).resolve_right hp.out.ne_zero)
  rw [← hc, C_comp] at e
  exact sub_eq_zero.mp (hc.symm.trans e)

variable [CharP K p]

lemma fixed : IsUnipInvariant p (artinSchreier K p) := by
  rw [gen]
  simp only [unipShift, artinSchreier, sub_comp, pow_comp, X_comp, C_1, add_pow_char, one_pow]
  ring

lemma small (f : K[X]) (d : f.natDegree < p) (h : IsUnipInvariant p f) :
    f = C (f.eval 0) := by
  apply eq_of_natDegree_lt_card_of_eval_eq f _ (ZMod.castHom (dvd_refl p) K).injective
  · intro i
    change f.eval (i.cast : K) = _
    rw [ZMod.cast_eq_val, eval_C]
    simpa [unipShift, eval_comp] using congrArg (eval (0 : K)) (h i)
  · simpa using d

lemma represent (f : K[X]) (h : IsUnipInvariant p f) :
    ∃ g : K[X], f = g.comp (artinSchreier K p) := by
  induction f using WellFounded.induction (measure (fun f : K[X] => f.natDegree)).wf with
  | h f ih =>
    by_cases d : f.natDegree < p
    · exact ⟨C (f.eval 0), by rw [C_comp]; exact small p f d h⟩
    let t := artinSchreier K p
    have dt : t.natDegree = p := deg p K
    have mt : t.Monic := monic_X_pow_sub (by simpa using hp.out.one_lt)
    have nt : t ≠ 1 := by
      intro e
      rw [e,natDegree_one] at dt
      exact hp.out.ne_zero dt.symm
    let q := f /ₘ t
    let r := f %ₘ t
    have dr : r.natDegree < p := dt ▸ natDegree_modByMonic_lt f mt nt
    have dq : q.natDegree < f.natDegree := by
      unfold q
      rw [natDegree_divByMonic f mt, dt]
      have := hp.out.pos
      omega
    have eq : r + t * q = f := modByMonic_add_div f t
    have hi (a : ZMod p) : unipShift (a.val : K) q = q ∧ unipShift (a.val : K) r = r := by
      have u := congrArg (unipShift (a.val : K)) eq
      rw [h a] at u
      have ht : unipShift (a.val : K) t = t := fixed p a
      unfold unipShift at u ht
      rw [add_comp, mul_comp, ht] at u
      obtain ⟨e,b⟩ := div_modByMonic_unique _ _ mt ⟨u, by
        rw [← taylor_apply, degree_taylor]
        exact degree_modByMonic_lt f mt⟩
      exact ⟨e.symm,b.symm⟩
    obtain ⟨g,hg⟩ := ih q dq (fun a => (hi a).1)
    have hr := small p r dr (fun a => (hi a).2)
    refine ⟨C (r.eval 0) + X * g, ?_⟩
    rw [add_comp,C_comp,mul_comp,X_comp,← hg,← hr]
    exact eq.symm

lemma characterization (k : ℕ) (f : K[X]) :
    (f.natDegree ≤ k ∧ IsUnipInvariant p f) ↔
      ∃! g : K[X], g.natDegree ≤ k / p ∧ f = g.comp (artinSchreier K p) := by
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨g,e⟩ := represent p f h
    rw [e,natDegree_comp,deg] at d
    exact ⟨g, ⟨(Nat.le_div_iff_mul_le hp.out.pos).mpr d,e⟩,
      fun b hb => inj p b g (hb.2.symm.trans e)⟩
  · rintro ⟨g,⟨d,rfl⟩,_⟩
    rw [natDegree_comp,deg]
    refine ⟨(Nat.le_div_iff_mul_le hp.out.pos).mp d, fun a => ?_⟩
    unfold unipShift
    rw [comp_assoc, show (artinSchreier K p).comp (X + C (a.val : K)) = _ from fixed p a]

lemma recover {n : ℕ} (c : Fin (n+1) → K) (j : Fin (n+1)) :
    (dehomog c).coeff j.val = c j := by
  simp [dehomog, Fin.val_inj]

omit hp [CharP K p] in
lemma expansion {n : ℕ} (c : Fin (n+1) → K) :
    (dehomog c).comp (artinSchreier K p) =
      ∑ j, C (c j) * artinSchreier K p ^ j.val := by
  simp [dehomog,sum_comp,mul_comp,pow_comp]

omit [CharP K p] in
lemma basisRep {n : ℕ} (g : K[X]) (d : g.natDegree ≤ n) :
    ∃! c : Fin (n+1) → K, g.comp (artinSchreier K p) =
      ∑ j, C (c j) * artinSchreier K p ^ j.val := by
  let c : Fin (n+1) → K := fun j => g.coeff j.val
  have e : g = dehomog c := by
    unfold dehomog c
    rw [Fin.sum_univ_eq_sum_range (fun i => C (g.coeff i) * X ^ i)]
    exact g.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le d)
  refine ⟨c, by exact (congrArg (fun z : K[X] => z.comp (artinSchreier K p)) e).trans (expansion p c), ?_⟩
  intro b hb
  rw [← expansion] at hb
  have eq := inj p _ _ hb
  funext j
  change b j = g.coeff j.val
  rw [eq,recover]

def Hom (k : ℕ) (f : ℤ → ℤ → ℤ) : Prop :=
  ∃ c : Fin (k+1) → ℤ, ∀ x y, evalHomog c x y = f x y

lemma monoH (k i : ℕ) (hi : i ≤ k) (a : ℤ) :
    Hom k (fun x y => a * x ^ (k-i) * y ^ i) := by
  let j : Fin (k+1) := ⟨i, Nat.lt_succ_of_le hi⟩
  refine ⟨fun l => if l = j then a else 0, fun x y => ?_⟩
  simp [evalHomog,ite_mul,j]

lemma sumH {ι : Type} [Fintype ι] {k : ℕ} (f : ι → ℤ → ℤ → ℤ)
    (h : ∀ i, Hom k (f i)) : Hom k (fun x y => ∑ i, f i x y) := by
  unfold Hom at h
  choose c hc using h
  refine ⟨fun j => ∑ i, c i j, fun x y => ?_⟩
  simp only [← hc, evalHomog, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma mulH {k l : ℕ} {f g : ℤ → ℤ → ℤ} (hf : Hom k f) (hg : Hom l g) :
    Hom (k+l) (fun x y => f x y * g x y) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  simp only [← ha, ← hb,evalHomog,Finset.sum_mul,Finset.mul_sum]
  apply sumH
  intro j
  apply sumH
  intro i
  have e := monoH (k+l) (i.val+j.val) (by omega) (a i*b j)
  rw [show k+l-(i.val+j.val) = k-i.val+(l-j.val) by omega] at e
  convert e using 1
  funext x y
  rw [pow_add,pow_add]
  ring

lemma linPow (a b : ℤ) (n : ℕ) : Hom n (fun x y => (a*x+b*y)^n) := by
  induction n with
  | zero => simpa using monoH 0 0 le_rfl 1
  | succ n ih =>
    have h : Hom 1 (fun x y => a*x+b*y) := by
      refine ⟨![a,b], fun x y => ?_⟩
      simp [evalHomog,Fin.sum_univ_two]
    simp only [pow_succ]
    exact mulH ih h

lemma obstruction :
    (unipShift (1 : ZMod (p ^ 2)) (artinSchreier (ZMod (p ^ 2)) p) -
        artinSchreier (ZMod (p ^ 2)) p).coeff 1 = (p : ZMod (p ^ 2)) := by
  simp only [unipShift, artinSchreier,sub_comp,pow_comp,X_comp,C_1]
  rw [show (X+1)^p - (X+1) - (X^p-X) = (X+1)^p - X^p - (1 : (ZMod (p^2))[X]) by ring]
  simp [coeff_X_add_one_pow,coeff_X_pow,hp.out.one_lt.ne, coeff_one]

end OMA.Aux_mo_232814

open Polynomial OMA.S_mo_232814 OMA.Aux_mo_232814

theorem OMA.solution : type_of% @OMA.S_mo_232814.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp K _ _
    refine ⟨fun f => by simp [unipShift], shifts, ?_, gen p⟩
    intro a k f d
    rwa [unipShift, ← taylor_apply,natDegree_taylor]
  · intro p hp K _ _
    exact characterization p
  · intro p hp K _ _ k
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c h j
      rw [← expansion] at h
      have e := inj p (dehomog c) 0 (by simpa using h)
      rw [← recover c j,e,coeff_zero]
    · intro f d h
      obtain ⟨g,⟨dg,rfl⟩,_⟩ := (characterization p k f).mp ⟨d,h⟩
      exact basisRep p g dg
    · intro hk f d h
      exact ⟨_,small p f (d.trans_lt hk) h⟩
    · intro lo hi
      refine ⟨⟨(deg p K).le.trans lo, fixed p, ?_⟩, ?_⟩
      · intro c e
        have d := deg p K
        rw [e,natDegree_C] at d
        exact hp.out.ne_zero d.symm
      intro f d h
      obtain ⟨g,⟨dg,rfl⟩,_⟩ := (characterization p k f).mp ⟨d,h⟩
      have div : k / p = 1 := Nat.div_eq_of_lt_le (by simpa) hi
      rw [div] at dg
      obtain ⟨c,hc,hu⟩ := basisRep p g dg
      refine ⟨(c 0,c 1), ?_, ?_⟩
      · simpa [Fin.sum_univ_two] using hc
      · rintro ⟨a,b⟩ he
        have e := hu ![a,b] (by simpa [Fin.sum_univ_two] using he)
        rw [← e]
        rfl
  · intro k c a b d e
    unfold evalHomog
    apply sumH
    intro i
    have hc : Hom 0 (fun _ _ => c i) := by simpa using monoH 0 0 le_rfl (c i)
    have h := mulH (mulH hc (linPow a d (k-i.val))) (linPow b e i.val)
    rwa [Nat.zero_add,Nat.sub_add_cancel (by omega : i.val ≤ k)] at h
  · intro R _ k c m t
    simp [evalHomog,unipShift,dehomog,eval_finsetSum,add_comm]
  · intro p hp
    refine ⟨obstruction p, ?_⟩
    intro e
    have h := obstruction p
    rw [e,sub_self,coeff_zero] at h
    have le := Nat.le_of_dvd hp.out.pos ((ZMod.natCast_eq_zero_iff _ _).mp h.symm)
    exact (show p < p^2 by nlinarith [hp.out.one_lt]).not_ge le
