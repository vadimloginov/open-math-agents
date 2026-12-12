import OMAStatements.S_mo_318881
import Mathlib

-- Problem: mo-318881
-- Upstream: https://mathoverflow.net/questions/318881
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_318881
open Module
section
variable (K : Type) [Field K] {A : Type} [Ring A] [Algebra K A]
  {M : Type} [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
  [Module.Finite K M] {I : Type} (g : M →ₗ[A] (I → A)) (hg : Function.Injective g)
include hg

lemma sep (n : ℕ) (S : Submodule K M) (h : finrank K S ≤ n) :
    ∃ f : M →ₗ[A] (Fin n → A), ∀ x ∈ S, f x = 0 → x = 0 := by
  induction n generalizing S with
  | zero =>
    have hs : S = ⊥ := by
      by_contra hn
      have := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hn)
      omega
    exact ⟨0, fun x hx _ => by simpa [hs] using hx⟩
  | succ n ih =>
    by_cases hs : S = ⊥
    · exact ⟨0, fun x hx _ => by simpa [hs] using hx⟩
    obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs
    obtain ⟨i,hi⟩ : ∃ i, g x i ≠ 0 := by
      by_contra! he
      exact hne (hg (by rw [map_zero]; exact funext he))
    let p : M →ₗ[A] A := (LinearMap.proj i).comp g
    let T := S ⊓ LinearMap.ker (p.restrictScalars K)
    have ht : T < S := ⟨inf_le_left, fun he => hi (he hx).2⟩
    have := Submodule.finrank_lt_finrank_of_lt ht
    obtain ⟨f,hf⟩ := ih T (by omega)
    refine ⟨LinearMap.pi (Fin.cons (α := fun _ => M →ₗ[A] A) p
      (fun j => (LinearMap.proj j).comp f)), fun y hy he => hf y ⟨hy, ?_⟩ ?_⟩
    · change p y = 0
      simpa using congrFun he 0
    · funext j
      simpa using congrFun he j.succ

lemma full : ∃ f : M →ₗ[A] (Fin (finrank K M) → A), Function.Injective f := by
  obtain ⟨f,h⟩ := sep K g hg (finrank K M) ⊤ (by simp)
  exact ⟨f, LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x => h x trivial)⟩
end

open TrivSqZeroExt
abbrev D (K : Type) := DualNumber (DualNumber K)
variable {K : Type} [Field K] {m : ℕ}

def twins (K R : Type) [Field K] [AddCommGroup R] [Module K R] :
    DualNumber R ≃ₗ[K] R × R where
  toFun x := (x.fst,x.snd)
  invFun x := (x.1,x.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pack (a b c : K) : D K := ((0,a),(b,c))

def enc (K : Type) [Field K] (m : ℕ) :
    ((Fin (m+1) → K) × (Fin m → K)) →ₗ[K] (Fin m → D K) where
  toFun z i := pack (z.1 i.castSucc) (z.1 i.succ) (z.2 i)
  map_add' x y := by funext i; exact Prod.ext (Prod.ext (zero_add _).symm rfl) rfl
  map_smul' r x := by funext i; exact Prod.ext (Prod.ext (smul_zero r).symm rfl) rfl

lemma encInj (hm : 1 ≤ m) : Function.Injective (enc K m) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  rintro ⟨u,v⟩ h
  have he (i : Fin m) : pack (u i.castSucc) (u i.succ) (v i) = 0 := congrFun h i
  apply Prod.ext
  · funext j
    by_cases hj : j.val < m
    · exact congrArg (fun a : D K => a.fst.snd) (he ⟨j.val,hj⟩)
    · have eq : j = (⟨m-1,by omega⟩ : Fin m).succ := Fin.ext (by simp; omega)
      rw [eq]
      exact congrArg (fun a : D K => a.snd.fst) (he _)
  · exact funext fun i => congrArg (fun a : D K => a.snd.snd) (he i)

def space (K : Type) [Field K] (m : ℕ) : Submodule (D K) (Fin m → D K) where
  carrier := LinearMap.range (enc K m)
  zero_mem' := (LinearMap.range (enc K m)).zero_mem
  add_mem' := (LinearMap.range (enc K m)).add_mem
  smul_mem' r x hx := by
    obtain ⟨⟨u,v⟩,rfl⟩ := hx
    refine ⟨(fun i => r.fst.fst * u i, fun i => (r * enc K m (u,v) i).snd.snd), ?_⟩
    funext i
    change pack _ _ _ = r * pack (u i.castSucc) (u i.succ) (v i)
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext
    · change 0 = r.fst.fst * 0
      rw [mul_zero]
    · change _ = _ + r.fst.snd * 0
      rw [mul_zero,add_zero]; rfl
    · change _ = _ + r.snd.fst * 0
      rw [mul_zero,add_zero]; rfl
    · rfl

def X (K : Type) [Field K] : D K := (0,1)
def Y (K : Type) [Field K] : D K := ((0,1),0)

lemma xm (a : D K) : X K * a = (0,a.fst) := by
  apply TrivSqZeroExt.ext
  · exact zero_mul _
  · change 0 * a.snd + 1 * a.fst = a.fst
    simp

lemma ym (a : D K) : Y K * a = ((0,a.fst.fst),(0,a.snd.fst)) := by
  have hh (b : DualNumber K) : (TrivSqZeroExt.inr (1 : K) : DualNumber K) * b = (0,b.fst) := by
    apply TrivSqZeroExt.ext
    · exact zero_mul _
    · change 0 * b.snd + 1 * b.fst = b.fst
      simp
  apply TrivSqZeroExt.ext
  · exact hh _
  · change (TrivSqZeroExt.inr (1 : K) : DualNumber K) * a.snd + 0 * a.fst = _
    rw [zero_mul,add_zero,hh]; rfl

def vec (u : Fin (m+1) → K) (v : Fin m → K) : space K m :=
  ⟨enc K m (u,v), ⟨(u,v),rfl⟩⟩

def soc (K : Type) [Field K] (m : ℕ) (v : Fin m → K) : space K m := vec 0 v
abbrev act {R : Type} [Ring R] {V : Type} [AddCommGroup V] [Module R V] (S : Submodule R V) : SMul R S := inferInstance
local instance scalar : SMul (D K) (space K m) := act (space K m)

lemma sx (u : Fin (m+1) → K) (v : Fin m → K) :
    (X K • vec u v : space K m) = soc K m (fun i => u i.castSucc) := by
  apply Subtype.ext
  funext i
  exact xm (pack (u i.castSucc) (u i.succ) (v i))

lemma sy (u : Fin (m+1) → K) (v : Fin m → K) :
    (Y K • vec u v : space K m) = soc K m (fun i => u i.succ) := by
  apply Subtype.ext
  funext i
  exact ym (pack (u i.castSucc) (u i.succ) (v i))

lemma diag (a : Fin (m+1) → Fin (m+1) → K)
    (h : ∀ i j : Fin m, a i.succ j.succ = a i.castSucc j.castSucc)
    (hz : ∀ j : Fin m, a 0 j.succ = 0)
    (hl : ∀ j : Fin m, a (Fin.last m) j.castSucc = 0) :
    ∀ i j, a i j = if j = i then a 0 0 else 0 := by
  have up (i j : Fin (m+1)) (hij : i ≤ j) :
      a i j = if j = i then a 0 0 else 0 := by
    induction i using Fin.induction generalizing j with
    | zero =>
      cases j using Fin.cases with
      | zero => simp
      | succ j => simp [hz]
    | succ i ih =>
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j => rw [h,ih _ (by simpa using hij)]; simp
  have dn (i j : Fin (m+1)) (hij : j < i) : a i j = 0 := by
    induction i using Fin.reverseInduction generalizing j with
    | last =>
      cases j using Fin.lastCases with
      | last => omega
      | cast j => exact hl j
    | cast i ih =>
      cases j using Fin.lastCases with
      | last => exact False.elim ((Fin.le_last _).not_gt hij)
      | cast j => rw [← h]; exact ih _ (by simpa using hij)
  intro i j
  rcases le_or_gt i j with he | he
  · exact up i j he
  · rw [dn i j he, if_neg he.ne]

lemma repr (x : space K m) : ∃ u v, x = vec u v := by
  obtain ⟨⟨u,v⟩,h⟩ := x.property
  exact ⟨u,v,Subtype.ext h.symm⟩

lemma socinj : Function.Injective (soc K m) := by
  intro v w h
  exact funext fun i => congrArg (fun x : space K m => (x.val i).snd.snd) h

lemma soczero : soc K m 0 = 0 := Subtype.ext (map_zero (enc K m))

lemma socadd (v w : Fin m → K) : soc K m (v+w) = soc K m v + soc K m w := by
  apply Subtype.ext
  change enc K m (0,v+w) = enc K m (0,v) + enc K m (0,w)
  rw [← map_add]; simp

def C (c : K) : D K := ((c,0),0)

lemma cm (c : K) (a : D K) : C c * a = c • a := by
  have hh (b : DualNumber K) : (TrivSqZeroExt.inl c : DualNumber K) * b = c • b := by
    apply TrivSqZeroExt.ext
    · rfl
    · change c * b.snd + 0 * b.fst = c * b.snd
      simp
  apply TrivSqZeroExt.ext
  · exact hh _
  · change (TrivSqZeroExt.inl c : DualNumber K) * a.snd + 0 * a.fst = c • a.snd
    rw [zero_mul,add_zero,hh]

lemma socmul (c : K) (v : Fin m → K) : soc K m (c • v) = C c • soc K m v := by
  apply Subtype.ext
  change enc K m (0,c • v) = C c • enc K m (0,v)
  have he : ((0,c • v) : (Fin (m+1) → K) × (Fin m → K)) = c • (0,v) := by simp
  rw [he,map_smul]
  exact funext fun i => (cm c _).symm

def unitV {n : ℕ} (K : Type) [Field K] (i : Fin n) : Fin n → K :=
  fun j => if j = i then 1 else 0

def gen (K : Type) [Field K] (i : Fin (m+1)) : space K m := vec (unitV K i) 0

lemma scalarSoc (e : space K m →ₗ[D K] space K m) :
    ∃ c : K, ∀ v, e (soc K m v) = soc K m (c • v) := by
  choose a b hab using fun i : Fin (m+1) => repr (e (gen K i))
  have hx (i : Fin (m+1)) :
      e (soc K m (fun j => unitV K i j.castSucc)) =
        soc K m (fun j => a i j.castSucc) := by
    rw [← sx _ (0 : Fin m → K),map_smul]
    change X K • e (gen K i) = _
    rw [hab,sx]
  have hy (i : Fin (m+1)) :
      e (soc K m (fun j => unitV K i j.succ)) =
        soc K m (fun j => a i j.succ) := by
    rw [← sy _ (0 : Fin m → K),map_smul]
    change Y K • e (gen K i) = _
    rw [hab,sy]
  have ex (i : Fin m) : e (soc K m (unitV K i)) =
      soc K m (fun j => a i.castSucc j.castSucc) := by
    unfold unitV
    simpa [unitV] using hx i.castSucc
  have ey (i : Fin m) : e (soc K m (unitV K i)) =
      soc K m (fun j => a i.succ j.succ) := by
    unfold unitV
    simpa [unitV] using hy i.succ
  have hd := diag a (fun i j => congrFun (socinj ((ey i).symm.trans (ex i))) j)
    (by
      have hh := hy 0
      have hz : (fun j : Fin m => unitV K 0 j.succ) = 0 := by ext; simp [unitV]
      rw [hz,soczero,map_zero] at hh
      exact fun j => congrFun (socinj (hh.symm.trans soczero.symm)) j)
    (by
      have hh := hx (Fin.last m)
      have hz : (fun j : Fin m => unitV K (Fin.last m) j.castSucc) = 0 := by
        ext j; simp [unitV,Fin.castSucc_ne_last]
      rw [hz,soczero,map_zero] at hh
      exact fun j => congrFun (socinj (hh.symm.trans soczero.symm)) j)
  let c := a 0 0
  have hu (i : Fin m) : e (soc K m (unitV K i)) = soc K m (c • unitV K i) := by
    rw [ex]
    congr 1
    funext j
    rw [hd]; simp [unitV,c]
  let s : (Fin m → K) →+ space K m := ⟨⟨soc K m,soczero⟩,socadd⟩
  refine ⟨c,fun v => ?_⟩
  have hv : v = ∑ i, v i • unitV K i := by
    ext j; simp [Finset.sum_apply,unitV]
  change e (s v) = s (c • v)
  rw [hv,map_sum,map_sum,Finset.smul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change e (soc K m _) = soc K m _
  rw [socmul,map_smul,hu,← socmul,smul_comm]

lemma vanishes (hm : 1 ≤ m) (e : space K m →ₗ[D K] space K m)
    (he : e.comp e = e) (h : ∀ v, e (soc K m v) = 0) : e = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨u,v,rfl⟩ := repr x
  obtain ⟨w,z,hw⟩ := repr (e (vec u v))
  have hx : (fun i : Fin m => w i.castSucc) = 0 := by
    apply socinj (K := K) (m := m)
    rw [← sx w z,← hw,← map_smul,sx,h,soczero]
  have hy : (fun i : Fin m => w i.succ) = 0 := by
    apply socinj (K := K) (m := m)
    rw [← sy w z,← hw,← map_smul,sy,h,soczero]
  have hw0 : w = 0 := by
    funext j
    cases j using Fin.cases with
    | zero => exact congrFun hx ⟨0,hm⟩
    | succ i => exact congrFun hy i
  subst w
  change e (vec u v) = 0
  rw [← he,LinearMap.comp_apply,hw]
  exact h z

lemma indec (hm : 1 ≤ m) (e : space K m →ₗ[D K] space K m)
    (he : e.comp e = e) : e = 0 ∨ e = LinearMap.id := by
  obtain ⟨c,hc⟩ := scalarSoc e
  have hc2 : c * c = c := by
    have hh := DFunLike.congr_fun he (soc K m (fun _ => 1))
    rw [LinearMap.comp_apply,hc,hc] at hh
    simpa using congrFun (socinj hh) ⟨0,hm⟩
  have hor : c = 0 ∨ c = 1 := by
    have hp : c * (c - 1) = 0 := by rw [mul_sub,hc2,mul_one,sub_self]
    simpa [sub_eq_zero] using mul_eq_zero.mp hp
  rcases hor with h | h
  · left
    apply vanishes hm e he
    intro v
    rw [hc,h,zero_smul,soczero]
  · right
    apply Eq.symm
    apply sub_eq_zero.mp
    apply vanishes hm
    · rw [LinearMap.sub_comp,LinearMap.comp_sub,LinearMap.id_comp,LinearMap.id_comp,
        LinearMap.comp_sub,LinearMap.comp_id,he]
      apply LinearMap.ext
      intro x
      simp only [LinearMap.sub_apply,sub_self,sub_zero]
    · intro v
      rw [LinearMap.sub_apply,LinearMap.id_apply,hc,h,one_smul,sub_self]

lemma small {n : ℕ} (f : space K m →ₗ[D K] (Fin n → D K))
    (hf : Function.Injective f) : m ≤ n := by
  let g : (Fin m → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun v i => (f (soc K m v) i).snd.snd
      map_add' := by
        intro v w
        rw [socadd,map_add]
        rfl
      map_smul' := by
        intro c v
        rw [socmul,map_smul]
        funext i
        exact congrArg (fun a : D K => a.snd.snd) (cm c (f (soc K m v) i)) }
  have hg : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro v hv
    apply socinj (K := K) (m := m)
    apply hf
    rw [soczero,map_zero]
    funext i
    let a := f (soc K m v) i
    have kill (r : D K) (hr : r • soc K m v = 0) : r * a = 0 := by
      have hh := congrArg f hr
      rw [map_smul,map_zero] at hh
      exact congrFun hh i
    have hx := kill (X K) (by change X K • vec 0 v = 0; rw [sx]; exact soczero)
    have hy := kill (Y K) (by change Y K • vec 0 v = 0; rw [sy]; exact soczero)
    rw [xm] at hx
    rw [ym] at hy
    change a = 0
    apply TrivSqZeroExt.ext
    · exact congrArg (fun t : D K => t.snd) hx
    · apply TrivSqZeroExt.ext
      · exact congrArg (fun t : D K => t.snd.snd) hy
      · exact congrFun hv i
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hg

end OMA.Aux_mo_318881

open OMA.Aux_mo_318881 Module

theorem OMA.solution : type_of% @OMA.S_mo_318881.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro K _ A _ _ M _ _ _ _ _ I g hg
    refine ⟨?_,full K g hg⟩
    intro S hs
    obtain ⟨f,hf⟩ := sep K g hg _ (S.restrictScalars K) le_rfl
    refine ⟨f,LinearMap.ker_eq_bot.mp ?_⟩
    by_contra hn
    apply hs _ hn
    apply eq_bot_iff.mpr
    intro x hx
    exact hf x hx.2 hx.1
  · intro K _ A _ _ P _ _ _ _ I p s h M hM
    let : Module.Finite K M := hM
    apply full K (s.comp M.subtype)
    apply Function.Injective.comp _ M.subtype_injective
    exact Function.LeftInverse.injective (g := p) (fun x => DFunLike.congr_fun h x)
  · intro K _ A _ _ _ M _ _ _ _ _ J n f hf annM annA
    let g : annM →ₗ[K] (Fin n → annA) :=
      LinearMap.pi fun i => ((LinearMap.proj i).comp
        ((f.restrictScalars K).comp annM.subtype)).codRestrict annA (by
          intro x a ha
          have hh := congrArg f (x.property a ha)
          rw [map_smul,map_zero] at hh
          exact congrFun hh i)
    have hg : Function.Injective g := fun x y he =>
      Subtype.ext (hf (funext fun i => congrArg Subtype.val (congrFun he i)))
    simpa [Module.finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective hg
  · intro K _
    constructor
    · let : Module.Finite K (DualNumber K) := Module.Finite.of_surjective
        (twins K K).symm.toLinearMap (twins K K).symm.surjective
      rw [(twins K (DualNumber K)).finrank_eq,Module.finrank_prod,
        (twins K K).finrank_eq,Module.finrank_prod]
      simp
    intro m hm
    refine ⟨space K m,LinearMap.range (enc K m),rfl,?_,indec hm,?_⟩
    · rw [LinearMap.finrank_range_of_inj (encInj hm),Module.finrank_prod]
      simp
      omega
    · rintro n hn ⟨f,hf⟩
      exact hn.not_ge (small f hf)
