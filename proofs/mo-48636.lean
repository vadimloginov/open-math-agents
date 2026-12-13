import OMAStatements.S_mo_48636
import Mathlib

-- Problem: mo-48636
-- Upstream: https://mathoverflow.net/questions/48636
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_48636
namespace OMA.Aux_mo_48636
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] {c : k}

lemma central (M : SmithMod k c V) (v : V) :
    casimir M (M.actH v) = M.actH (casimir M v) ∧
    casimir M (M.actE v) = M.actE (casimir M v) ∧
    casimir M (M.actF v) = M.actF (casimir M v) := by
  let H : Module.End k V := ⟨⟨M.actH, M.actH_add⟩, M.actH_smul⟩
  let E : Module.End k V := ⟨⟨M.actE, M.actE_add⟩, M.actE_smul⟩
  let F : Module.End k V := ⟨⟨M.actF, M.actF_add⟩, M.actF_smul⟩
  have he : ∀ x, H (E x) = E (H x) + E x := M.comm_HE
  have hf : ∀ x, H (F x) = F (H x) - F x := M.comm_HF
  have fe : ∀ x, F (E x) = E (F x) -
      (-((3:k) • H (H x)) - (3:k) • H x + c • x) :=
    fun x => by rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq]; exact (M.comm_EF x).symm
  let C := fun x => E (F x) - (H (H (H x)) - H x - c • H x)
  change C (H v) = H (C v) ∧ C (E v) = E (C v) ∧ C (F v) = F (C v)
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [C, he, hf, fe, map_add, map_sub, map_neg, map_smul] <;> module

lemma sum_mem {P : V → Prop} (z : P 0) (a : ∀ x y, P x → P y → P (x+y))
    {n : ℕ} (f : Fin n → V) (h : ∀ i, P (f i)) : P (finSum f) := by
  induction n with
  | zero => exact z
  | succ n ih => exact a _ _ (h 0) (ih _ fun i => h i.succ)

lemma finite (h : IsFiniteDim k V) : Module.Finite k V := by
  obtain ⟨n,b,hb⟩ := h
  classical
  refine ⟨⟨Set.range b |>.toFinset, ?_⟩⟩
  rw [Set.coe_toFinset]
  apply top_unique
  intro v _
  obtain ⟨a,rfl⟩ := hb v
  exact sum_mem (P := fun x => x ∈ Submodule.span k (Set.range b))
    (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) _
    (fun i => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))

lemma cz (h : FieldCharZero k) : CharZero k := by
  apply charZero_of_inj_zero
  rintro (_|n) hn
  · rfl
  · exact (h n hn).elim

variable (M : SmithMod k 0 V)

lemma endpoint [Module.Finite k V] (w : ℕ → k) (inj : Function.Injective w)
    (T : V → V) (step : ∀ n v, M.actH v = w n • v → M.actH (T v) = w (n+1) • T v)
    (v : V) (vn : v ≠ 0) (hv : M.actH v = w 0 • v) :
    ∃ n u, u ≠ 0 ∧ M.actH u = w n • u ∧ T u = 0 := by
  by_contra! h
  have aux : ∀ n, ∃ u, u ≠ 0 ∧ M.actH u = w n • u := by
    intro n
    induction n with
    | zero => exact ⟨v,vn,hv⟩
    | succ n ih =>
      obtain ⟨u,un,hu⟩ := ih
      exact ⟨T u,h n u un hu,step n u hu⟩
  let H : Module.End k V := ⟨⟨M.actH, M.actH_add⟩, M.actH_smul⟩
  apply Set.infinite_range_of_injective inj
  apply H.finite_hasEigenvalue.subset
  rintro _ ⟨n,rfl⟩
  obtain ⟨u,un,hu⟩ := aux n
  exact Module.End.hasEigenvalue_of_hasEigenvector
    (x := u) ⟨Module.End.mem_eigenspace_iff.mpr hu,un⟩

lemma ef (hc : HasTrivialCentralChar M) {x : k} {v : V} (hv : M.actH v = x • v) :
    M.actE (M.actF v) = ((x+1)*x*(x-1)) • v := by
  have h := sub_eq_zero.mp (hc v)
  rw [h, hv, M.actH_smul, hv, M.actH_smul, M.actH_smul, hv]
  module

lemma up {x : k} {v : V} (hv : M.actH v = x • v) :
    M.actH (M.actE v) = (x+1) • M.actE v := by
  rw [M.comm_HE,hv,M.actE_smul,add_smul,one_smul]

lemma noOne [CharZero k] [Module.Finite k V] (hc : HasTrivialCentralChar M)
    (v : V) (hv : M.actH v = (1:k) • v) : v = 0 := by
  by_contra vn
  obtain ⟨n,u,un,hu,eu⟩ := endpoint M (fun n => (n:k)+1)
    (fun _ _ h => Nat.cast_injective (add_right_cancel h)) M.actE
    (fun n u h => by simpa using up M h) v vn (by simpa using hv)
  have fz : M.actF 0 = 0 := by simpa using M.actF_smul 0 v
  have h := M.comm_EF u
  rw [eu,fz,sub_zero,ef M hc hu,hu,M.actH_smul,hu] at h
  have hz : (((n:k)+3)*((n:k)+2)*((n:k)+1)) • u = 0 := by
    calc
      _ = (((n:k)+1+1)*((n:k)+1)*((n:k)+1-1)) • u -
          (-((3:k) • (((n:k)+1) • (((n:k)+1) • u))) -
          (3:k) • (((n:k)+1) • u) + (0:k) • u) := by module
      _ = 0 := sub_eq_zero.mpr h
  have hh := (smul_eq_zero.mp hz).resolve_right un
  exact (by exact_mod_cast (show (n+3)*(n+2)*(n+1) ≠ 0 by positivity) :
    ((n:k)+3)*((n:k)+2)*((n:k)+1) ≠ 0) hh

lemma lineIso (hi : IsIrreducible M) (x : k) (v : V) (vn : v ≠ 0)
    (hv : M.actH v = x • v) (ev : M.actE v = 0) (fv : M.actF v = 0)
    (N : SmithMod k 0 k) (hn : ∀ a, N.actH a = x * a)
    (en : ∀ a, N.actE a = 0) (fn : ∀ a, N.actF a = 0) : IsIso M N := by
  let g : k →ₗ[k] V := { toFun := fun a => a • v
                         map_add' := fun a b => add_smul a b v
                         map_smul' := fun a b => mul_smul a b v }
  have sur : Function.Surjective g := by
    have sub : IsSubmod M (fun u => ∃ a : k, a • v = u) := by
      refine ⟨⟨0,zero_smul _ _⟩, ?_, ?_, ?_, ?_, ?_⟩
      · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
        exact ⟨a+b,add_smul _ _ _⟩
      · rintro a _ ⟨b,rfl⟩
        exact ⟨a*b,mul_smul _ _ _⟩
      · rintro _ ⟨a,rfl⟩
        exact ⟨a*x,by rw [M.actH_smul,hv,mul_smul]⟩
      · rintro _ ⟨a,rfl⟩
        exact ⟨0,by rw [M.actE_smul,ev,smul_zero,zero_smul]⟩
      · rintro _ ⟨a,rfl⟩
        exact ⟨0,by rw [M.actF_smul,fv,smul_zero,zero_smul]⟩
    exact (hi.2 _ sub).resolve_left (fun h => vn (h v ⟨1,one_smul _ _⟩))
  let e := LinearEquiv.ofBijective g ⟨fun _ _ h => smul_left_injective k vn h,sur⟩
  refine ⟨e.symm,e,e.apply_symm_apply,e.symm_apply_apply,map_add _,map_smul _,?_,?_,?_⟩
  · intro u
    obtain ⟨a,rfl⟩ := e.surjective u
    rw [e.symm_apply_apply,hn,LinearEquiv.symm_apply_eq]
    change M.actH (a • v) = (x*a) • v
    rw [M.actH_smul,hv,mul_comm,mul_smul]
  · intro u
    obtain ⟨a,rfl⟩ := e.surjective u
    rw [en,LinearEquiv.symm_apply_eq,map_zero]
    change M.actE (a • v) = 0
    rw [M.actE_smul,ev,smul_zero]
  · intro u
    obtain ⟨a,rfl⟩ := e.surjective u
    rw [fn,LinearEquiv.symm_apply_eq,map_zero]
    change M.actF (a • v) = 0
    rw [M.actF_smul,fv,smul_zero]

lemma classify [CharZero k] (hc : HasTrivialCentralChar M) (hi : IsIrreducible M)
    (hd : IsFiniteDim k V) (hw : HasWeightVec M) :
    IsIso M (irrepNeg1 k) ∨ IsIso M (irrepZero k) := by
  let := finite hd
  obtain ⟨x,v,vn,hv⟩ := hw
  obtain ⟨n,u,un,hu,fu⟩ := endpoint M (fun n => x - (n:k))
    (fun _ _ h => Nat.cast_injective (sub_right_injective h)) M.actF
    (fun n u h => by rw [M.comm_HF,h,M.actF_smul,Nat.cast_succ,← sub_sub,sub_smul _ (1:k),one_smul])
    v vn (by simpa using hv)
  have zeroCase : ∀ w, w ≠ 0 → M.actH w = (0:k) • w → M.actF w = 0 →
      IsIso M (irrepZero k) := by
    intro w wn wh wf
    exact lineIso M hi 0 w wn wh (noOne M hc _ (by simpa using up M wh)) wf _
      (fun a => (zero_mul a).symm) (fun _ => rfl) (fun _ => rfl)
  have ez : M.actE 0 = 0 := by simpa using M.actE_smul 0 u
  have he := ef M hc hu
  rw [fu,ez] at he
  have roots := (smul_eq_zero.mp he.symm).resolve_right un
  rw [mul_eq_zero,mul_eq_zero,sub_eq_zero (b := (1:k)),add_eq_zero_iff_eq_neg] at roots
  rcases roots with ((h|h)|h) <;> rw [h] at hu
  · by_cases e : M.actE u = 0
    · exact Or.inl (lineIso M hi (-1) u un hu e fu _ (fun _ => rfl)
        (fun _ => rfl) (fun _ => rfl))
    right
    apply zeroCase _ e (by simpa using up M hu)
    have t := M.comm_EF u
    rw [fu,ez,hu,M.actH_smul,hu] at t
    simpa using t
  · exact Or.inr (zeroCase _ un hu fu)
  · exact (un (noOne M hc _ hu)).elim

def delta (k : Type) [Field k] (n : ℕ) : FinSeq k :=
  ⟨fun i => if i = n then 1 else 0, n+1, fun i h => if_neg (by omega)⟩

lemma dn (n : ℕ) : delta k n ≠ 0 := by
  intro h
  have t := congrArg (fun u : FinSeq k => u.val n) h
  change (if n = n then (1:k) else 0) = 0 at t
  simp at t

lemma shifts (A : SmithMod k 0 (FinSeq k)) (D U : FinSeq k → FinSeq k)
    (q : ℕ → k) (qn : ∀ i, q i ≠ 0)
    (d : ∀ v i, (D v).val i = q i * v.val (i+1))
    (z : ∀ v, (U v).val 0 = 0) (s : ∀ v i, (U v).val (i+1) = v.val i)
    (ord : (D = A.actE ∧ U = A.actF) ∨ (D = A.actF ∧ U = A.actE)) :
    IsIrreducible A := by
  refine ⟨⟨_,dn 0⟩, ?_⟩
  rintro S ⟨sz,sa,sm,_,se,sf⟩
  have both : (∀ v, S v → S (D v)) ∧ (∀ v, S v → S (U v)) := by
    rcases ord with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨se,sf⟩
    · exact ⟨sf,se⟩
  by_cases h : ∀ v, S v → v = 0
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨v,sv,vn⟩ := h
  have base : S (delta k 0) := by
    obtain ⟨n,hn⟩ := v.property
    induction n generalizing v with
    | zero => exact (vn (Subtype.ext (funext fun i => hn i (Nat.zero_le _)))).elim
    | succ n ih =>
      by_cases e : D v = 0
      · have tail : ∀ i, v.val (i+1) = 0 := by
          intro i
          have t := d v i
          rw [e] at t
          exact (mul_eq_zero.mp t.symm).resolve_left (qn i)
        have ne : v.val 0 ≠ 0 := by
          intro t
          apply vn
          apply Subtype.ext
          funext i
          cases i with
          | zero => exact t
          | succ i => exact tail i
        have eq : (v.val 0)⁻¹ • v = delta k 0 := by
          apply Subtype.ext
          funext i
          change (v.val 0)⁻¹ * v.val i = if i = 0 then 1 else 0
          cases i <;> simp [ne,tail]
        rw [← eq]
        exact sm _ _ sv
      · exact ih _ (both.1 _ sv) e (fun i hi => by rw [d,hn _ (by omega),mul_zero])
  intro u
  obtain ⟨n,hn⟩ := u.property
  induction n generalizing u with
  | zero =>
    have eq : u = 0 := Subtype.ext (funext fun i => hn i (Nat.zero_le _))
    exact eq.symm ▸ sz
  | succ n ih =>
    let w : FinSeq k := ⟨fun i => u.val (i+1),n,fun i hi => hn _ (by omega)⟩
    have eq : u.val 0 • delta k 0 + U w = u := by
      apply Subtype.ext
      funext i
      change u.val 0 * (if i = 0 then 1 else 0) + (U w).val i = u.val i
      cases i <;> simp [z,s,w]
    exact eq ▸ sa _ _ (sm _ _ base) (both.2 _ (ih w fun i hi => hn _ (by omega)))

lemma infiniteSeq : ¬ IsFiniteDim k (FinSeq k) := by
  rintro ⟨n,b,h⟩
  choose N hN using fun i => (b i).property
  let m := Finset.univ.sup N
  obtain ⟨a,ha⟩ := h (delta k m)
  have hz : (delta k m).val m = 0 := by
    rw [ha]
    apply sum_mem (P := fun u : FinSeq k => u.val m = 0) rfl
    · intro u v hu hv
      change u.val m + v.val m = 0
      rw [hu,hv,add_zero]
    · intro i
      change a i * (b i).val m = 0
      rw [hN i m (Finset.le_sup (f := N) (Finset.mem_univ i)),mul_zero]
  simp [delta] at hz

lemma simple (A : SmithMod k 0 k) : IsIrreducible A := by
  refine ⟨⟨1,one_ne_zero⟩, ?_⟩
  intro S hs
  by_cases h : ∀ v, S v → v = 0
  · exact Or.inl h
  push Not at h
  obtain ⟨v,hv,vn⟩ := h
  right
  intro u
  simpa [vn] using hs.2.2.1 (u/v) v hv

lemma qpos [CharZero k] (i : ℕ) : cubicQ ((i+2 : ℕ) : k) ≠ 0 := by
  have eq : cubicQ ((i+2 : ℕ) : k) = (((i+3)*(i+2)*(i+1) : ℕ) : k) := by
    unfold cubicQ
    push_cast
    ring
  rw [eq]
  exact_mod_cast (show (i+3)*(i+2)*(i+1) ≠ 0 by positivity)

lemma qneg [CharZero k] (i : ℕ) : cubicQ (-((i+2 : ℕ) : k)) ≠ 0 := by
  rw [show ∀ x : k, cubicQ (-x) = -cubicQ x by intro x; unfold cubicQ; ring]
  exact neg_ne_zero.mpr (qpos i)

lemma outerNe : ¬ IsIso (vermaNeg2 k) (lowestPos1 k) := by
  rintro ⟨f,g,hg,_,_,fs,_,fe,_⟩
  have fz : f 0 = 0 := by simpa using fs 0 0
  have ez : (vermaNeg2 k).actE (delta k 0) = 0 := by
    apply Subtype.ext
    funext i
    change cubicQ (-((i+2 : ℕ) : k)) * (delta k 0).val (i+1) = 0
    simp [delta]
  have t := fe (delta k 0)
  rw [ez,fz] at t
  apply dn (k := k) 0
  apply Function.LeftInverse.injective (show Function.LeftInverse g f from hg)
  rw [fz]
  apply Subtype.ext
  funext i
  exact congrArg (fun u : FinSeq k => u.val (i+1)) t.symm

lemma outerChar :
    HasTrivialCentralChar (vermaNeg2 k) ∧ HasTrivialCentralChar (lowestPos1 k) := by
  constructor
  · intro u
    apply Subtype.ext
    funext i
    let x := -((i+2 : ℕ) : k)
    change cubicQ x * u.val i - (x * (x * (x * u.val i)) - x * u.val i -
      0 * (x * u.val i)) = 0
    unfold cubicQ
    ring
  · intro u
    apply Subtype.ext
    funext i
    cases i with
    | zero =>
      change 0 - (((1:ℕ):k) * (((1:ℕ):k) * (((1:ℕ):k) * u.val 0)) -
        ((1:ℕ):k) * u.val 0 - 0 * (((1:ℕ):k) * u.val 0)) = 0
      simp
    | succ i =>
      let x := ((i+2 : ℕ) : k)
      change cubicQ x * u.val (i+1) - (x * (x * (x * u.val (i+1))) - x * u.val (i+1) -
        0 * (x * u.val (i+1))) = 0
      unfold cubicQ
      ring

end OMA.Aux_mo_48636
open OMA.Aux_mo_48636

theorem OMA.solution : type_of% @OMA.S_mo_48636.main := by
  refine ⟨fun _ _ _ _ _ _ => central, ?_, ?_, ?_⟩
  · intro k _ h
    let := cz h
    refine ⟨?_, ?_, simple _, simple _, ?_, ?_, fun _ _ _ M => classify M⟩
    · intro v
      simp [casimir,irrepNeg1]
    · intro v
      simp [casimir,irrepZero]
    · exact ⟨1,fun _ => 1,fun v => ⟨fun _ => v,by simp [finSum]⟩⟩
    · rintro ⟨f,g,hg,_,_,_,hh,_,_⟩
      have t := (hh 1).trans (hh 0).symm
      have e := Function.LeftInverse.injective (show Function.LeftInverse g f from hg) t
      simp [irrepNeg1] at e
  · refine ⟨(0,1,2),(0,2,1), ?_, ?_, ?_, ?_⟩
    · unfold IsSYT21
      decide
    · unfold IsSYT21
      decide
    · decide
    · rintro ⟨a,b,c⟩
      simp only [IsSYT21,Prod.mk.injEq]
      omega
  · intro k _ h
    let := cz h
    refine ⟨outerChar.1,outerChar.2,?_,?_,infiniteSeq,outerNe⟩
    · exact shifts _ (vermaNeg2 k).actE (vermaNeg2 k).actF _ qneg
        (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (.inl ⟨rfl,rfl⟩)
    · exact shifts _ (lowestPos1 k).actF (lowestPos1 k).actE _ qpos
        (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (.inr ⟨rfl,rfl⟩)
