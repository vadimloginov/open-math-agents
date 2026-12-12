import OMAStatements.S_mo_265523
import Mathlib

-- Problem: mo-265523
-- Upstream: https://mathoverflow.net/questions/265523
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_265523
open OMA.S_mo_265523
variable {R E : Type} [CommRing R] [Ring E] [Algebra R E]
  {D : S1DGA R E} (C : S1Connection D) {N : ℕ}

lemma diffZero (f : Fin (N+1) → E) : cartanDiff D N f 0 = D.d (f 0) := by
  simp [cartanDiff]

lemma diffSucc (f : Fin (N+1) → E) (i : Fin N) :
    cartanDiff D N f i.succ = D.d (f i.succ) - D.ι (f i.castSucc) := by
  simp [cartanDiff, Fin.castSucc]
  rfl

lemma square (f : Fin (N+1) → E) (h : ∀ i, f i ∈ invSubmodule D) :
    cartanDiff D N (cartanDiff D N f) = 0 := by
  have aux (i : Fin (N+1)) : D.ι (cartanDiff D N f i) = D.ι (D.d (f i)) := by
    cases i using Fin.cases with
    | zero => rw [diffZero]
    | succ j => rw [diffSucc, map_sub, D.ι_sq, sub_zero]
  ext i
  cases i using Fin.cases with
  | zero => rw [diffZero, diffZero, D.d_sq]; rfl
  | succ j =>
    have hj : D.d (D.ι (f j.castSucc)) + D.ι (D.d (f j.castSucc)) = 0 := h _
    rw [diffSucc, diffSucc, map_sub, D.d_sq, aux, Pi.zero_apply]
    rw [sub_sub, hj, sub_zero]

lemma curv (n : ℕ) :
    D.ε (D.d C.θ ^ n) = D.d C.θ ^ n ∧ D.d (D.d C.θ ^ n) = 0 ∧
    D.ι (D.d C.θ ^ n) = 0 := by
  induction n with
  | zero =>
    have hd := D.d_leibniz 1 1
    have hi := D.ι_leibniz 1 1
    simp [D.ε_one] at hd hi
    simp [D.ε_one, hd, hi]
  | succ n ih =>
    rw [pow_succ, D.ε_mul, D.d_leibniz, D.ι_leibniz]
    simp [ih, D.ε_d, C.ε_θ, D.d_sq, C.ι_curv]

def term (n : ℕ) (x : E) := D.d C.θ ^ n * x - D.d C.θ ^ n * C.θ * D.ι x

lemma horizontal (f : Fin (N+1) → E) : D.ι (chernWeilMap D C N f) = 0 := by
  change D.ι (∑ i, term C i.val (f i)) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  simp [term, D.ι_leibniz, curv C, C.ι_θ, D.ι_sq]

lemma deriv (n : ℕ) (x : E) (hx : x ∈ invSubmodule D) :
    D.d (term C n x) = term C n (D.d x) - term C (n+1) (D.ι x) := by
  have h : D.d (D.ι x) + D.ι (D.d x) = 0 := hx
  simp only [term, map_sub, D.d_leibniz, D.ε_mul, (curv C n).1, (curv C n).2.1,
    C.ε_θ, D.ι_sq, eq_neg_of_add_eq_zero_left h, pow_succ]
  simp only [zero_mul, zero_add, mul_neg, neg_mul, neg_neg, mul_zero, sub_zero]
  abel

lemma chain (hn : D.d C.θ ^ (N+1) = 0) (f : Fin (N+1) → E)
    (h : ∀ i, f i ∈ invSubmodule D) :
    D.d (chernWeilMap D C N f) = chernWeilMap D C N (cartanDiff D N f) := by
  change D.d (∑ i, term C i.val (f i)) = ∑ i : Fin (N+1), term C i.val (cartanDiff D N f i)
  rw [map_sum]
  simp_rw [fun i => deriv C i.val (f i) (h i)]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc
    (fun i : Fin (N+1) => term C (i.val+1) (D.ι (f i))), Fin.sum_univ_succ
    (fun i : Fin (N+1) => term C i.val (cartanDiff D N f i))]
  have last : term C (N+1) (D.ι (f (Fin.last N))) = 0 := by simp [term, hn]
  rw [Fin.val_last, last, add_zero, add_sub_assoc, ← Finset.sum_sub_distrib, diffZero]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [diffSucc]
  simp only [term, Fin.val_succ, Fin.val_castSucc, map_sub, mul_sub]
  abel


lemma general : ∀ (R E : Type) [CommRing R] [Ring E] [Algebra R E]
        (D : S1DGA R E) (C : S1Connection D) (N : ℕ) (A : Submodule R E),
      A ≤ invSubmodule D →
      (∀ a ∈ A, D.d a ∈ A ∧ D.ι a ∈ A) →
      (D.d C.θ) ^ (N + 1) = 0 →
      (∀ f : Fin (N + 1) → E, (∀ k, f k ∈ A) →
        cartanDiff D N (cartanDiff D N f) = 0 ∧
        chernWeilMap D C N f ∈ basicSubmodule D ∧
        D.d (chernWeilMap D C N f) = chernWeilMap D C N (cartanDiff D N f)) ∧
      (∃ HΦ : CartanCohomology D N A →ₗ[R] BasicCohomology D,
        ∀ (f : Fin (N + 1) → E)
          (hf : f ∈ Submodule.pi Set.univ (fun _ => A) ⊓ LinearMap.ker (cartanDiff D N))
          (hΦ : chernWeilMap D C N f ∈ basicSubmodule D ⊓ LinearMap.ker D.d),
          HΦ (Submodule.Quotient.mk ⟨f, hf⟩) =
            Submodule.Quotient.mk ⟨chernWeilMap D C N f, hΦ⟩) := by
  intro R E _ _ _ D C N A hA _ hn
  have good (f : Fin (N+1) → E) (hf : ∀ i, f i ∈ A) :
      chernWeilMap D C N f ∈ basicSubmodule D ∧
      D.d (chernWeilMap D C N f) = chernWeilMap D C N (cartanDiff D N f) := by
    have hc := chain C hn f (fun i => hA (hf i))
    refine ⟨⟨horizontal C f, ?_⟩, hc⟩
    change D.d (D.ι (chernWeilMap D C N f)) + D.ι (D.d (chernWeilMap D C N f)) = 0
    rw [horizontal, map_zero, hc, horizontal, add_zero]
  refine ⟨fun f hf => ⟨square f (fun i => hA (hf i)), good f hf⟩, ?_⟩
  let P : Submodule R (Fin (N+1) → E) := Submodule.pi Set.univ (fun _ => A)
  let Z := P ⊓ LinearMap.ker (cartanDiff D N)
  let W := basicSubmodule D ⊓ LinearMap.ker D.d
  let B := (LinearMap.range ((cartanDiff D N).domRestrict P)).comap Z.subtype
  let T := (LinearMap.range (D.d.domRestrict (basicSubmodule D))).comap W.subtype
  let F : Z →ₗ[R] W := ((chernWeilMap D C N).domRestrict Z).codRestrict W (by
    intro f
    obtain ⟨hb, hc⟩ := good f.val (fun i => f.property.1 i trivial)
    refine ⟨hb, ?_⟩
    change D.d (chernWeilMap D C N f.val) = 0
    rw [hc, show cartanDiff D N f.val = 0 from f.property.2, map_zero])
  have ht : B ≤ T.comap F := by
    intro f hf
    obtain ⟨g, hg⟩ := hf
    obtain ⟨hb, hc⟩ := good g.val (fun i => g.property i trivial)
    refine ⟨⟨_, hb⟩, ?_⟩
    change cartanDiff D N g.val = f.val at hg
    rw [hg] at hc
    exact hc
  exact ⟨B.mapQ T F ht, fun _ _ _ => rfl⟩

section
variable (K B : Type) [Field K] [CommRing B] [Algebra K B]
open TrivSqZeroExt

abbrev T := TrivSqZeroExt B B

def contract : T B →ₗ[K] T B where
  toFun x := ⟨x.snd, 0⟩
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    · exact (add_zero (0 : B)).symm
  map_smul' r x := by
    apply TrivSqZeroExt.ext
    · rfl
    · exact (smul_zero r : r • (0 : B) = 0).symm

def parity : T B →ₗ[K] T B where
  toFun x := ⟨x.fst, -x.snd⟩
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    · change -(x.snd + y.snd) = -x.snd + -y.snd
      abel
  map_smul' r x := by
    apply TrivSqZeroExt.ext
    · rfl
    · exact (smul_neg r x.snd).symm

lemma cf (x : T B) : (contract K B x).fst = x.snd := rfl
lemma cs (x : T B) : (contract K B x).snd = 0 := rfl
lemma pf (x : T B) : (parity K B x).fst = x.fst := rfl
lemma ps (x : T B) : (parity K B x).snd = -x.snd := rfl

def model : S1DGA K (T B) where
  d := 0
  ι := contract K B
  ε := parity K B
  d_sq := by simp
  ι_sq := by intro x; rfl
  ε_invol := by intro x; apply TrivSqZeroExt.ext <;> simp [pf, ps]
  ε_mul := by intros; apply TrivSqZeroExt.ext <;> simp [pf, ps, add_comm]
  ε_one := by apply TrivSqZeroExt.ext <;> simp [pf, ps]
  ε_d := by simp
  ε_ι := by intro x; apply TrivSqZeroExt.ext <;> simp [pf, ps, cf, cs]
  d_leibniz := by simp
  ι_leibniz := by
    intro x y
    apply TrivSqZeroExt.ext <;> simp [pf, ps, cf, cs, smul_eq_mul, mul_comm, add_comm]

def conn : S1Connection (model K B) where
  θ := ⟨0, 1⟩
  ε_θ := by
    apply TrivSqZeroExt.ext
    · exact (neg_zero : -(0 : B) = 0).symm
    · rfl
  ι_θ := rfl
  ι_curv := rfl
end


lemma exampleMap (A : Submodule R E) (hd : D.d = 0)
    (ha : A ≤ LinearMap.ker D.ι) (x : E) (hx : x ∈ A) (hnx : x ≠ 0)
    (Q : Prop → Prop) (hq : Q (LinearMap.ker D.ι ≤ A)) :
    A ≤ invSubmodule D ∧
        (∀ a ∈ A, D.d a ∈ A ∧ D.ι a ∈ A) ∧
        (D.d C.θ) ^ 3 = 0 ∧
        ∃ HΦ : CartanCohomology D 2 A →ₗ[R] BasicCohomology D,
          (∀ (f : Fin 3 → E)
            (hf : f ∈ Submodule.pi Set.univ (fun _ => A) ⊓ LinearMap.ker (cartanDiff D 2))
            (hΦ : chernWeilMap D C 2 f ∈ basicSubmodule D ⊓ LinearMap.ker D.d),
            HΦ (Submodule.Quotient.mk ⟨f, hf⟩) =
              Submodule.Quotient.mk ⟨chernWeilMap D C 2 f, hΦ⟩) ∧
          Q (Function.Surjective HΦ) ∧
          ¬ Function.Injective HΦ := by
  have inv (y : E) : y ∈ invSubmodule D := by
    change D.d (D.ι y) + D.ι (D.d y) = 0
    simp [hd]
  have hi : A ≤ invSubmodule D := fun y _ => inv y
  have hc : ∀ a ∈ A, D.d a ∈ A ∧ D.ι a ∈ A := by
    intro a h
    rw [hd, LinearMap.zero_apply, show D.ι a = 0 from ha h]
    exact ⟨A.zero_mem, A.zero_mem⟩
  have hn : D.d C.θ ^ (2+1) = 0 := by simp [hd]
  obtain ⟨H, hH⟩ := (general R E D C 2 A hi hc hn).2
  refine ⟨hi, hc, hn, H, hH, ?_⟩
  let P : Submodule R (Fin 3 → E) := Submodule.pi Set.univ (fun _ => A)
  let Z := P ⊓ LinearMap.ker (cartanDiff D 2)
  let W := basicSubmodule D ⊓ LinearMap.ker D.d
  have dz (f : Fin 3 → E) (hf : f ∈ P) : cartanDiff D 2 f = 0 := by
    ext i
    cases i using Fin.cases with
    | zero => rw [diffZero, hd]; rfl
    | succ j =>
      rw [diffSucc, hd, show D.ι (f j.castSucc) = 0 from ha (hf _ trivial)]
      simp
  have cyc (f : Fin 3 → E) (hf : f ∈ P) : f ∈ Z := ⟨hf, dz f hf⟩
  have basic (y : E) (hy : y ∈ LinearMap.ker D.ι) : y ∈ W :=
    ⟨⟨hy, inv y⟩, by change D.d y = 0; rw [hd]; rfl⟩
  have ev (f : Fin 3 → E) (hf : f ∈ Z) : chernWeilMap D C 2 f = f 0 := by
    change (∑ i : Fin 3, term C i.val (f i)) = f 0
    rw [Fin.sum_univ_succ]
    have h0 : D.ι (f 0) = 0 := ha (hf.1 _ trivial)
    simp [term, hd, h0]
  have act (f : Fin 3 → E) (hf : f ∈ Z) :
      H (Submodule.Quotient.mk ⟨f, hf⟩) =
        Submodule.Quotient.mk ⟨f 0, basic _ (ha (hf.1 _ trivial))⟩ := by
    have hm : chernWeilMap D C 2 f ∈ W := by
      rw [ev f hf]
      exact basic _ (ha (hf.1 _ trivial))
    rw [hH f hf hm]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (ev f hf))
  have hs : Function.Surjective H ↔ LinearMap.ker D.ι ≤ A := by
    constructor
    · intro sur y hy
      obtain ⟨z, hz⟩ := sur (Submodule.Quotient.mk ⟨y, basic y hy⟩)
      obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rw [act f.val f.property] at hz
      obtain ⟨b, hb⟩ := (Submodule.Quotient.eq _).mp hz
      change D.d b.val = f.val 0 - y at hb
      rw [hd, LinearMap.zero_apply] at hb
      rw [← sub_eq_zero.mp hb.symm]
      exact f.property.1 _ trivial
    · intro le z
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      have hy : (fun _ : Fin 3 => y.val) ∈ Z :=
        cyc _ (fun _ _ => le y.property.1.1)
      exact ⟨_, act _ hy⟩
  refine ⟨by rw [hs]; exact hq, ?_⟩
  intro inj
  let f : Fin 3 → E := fun i => if i = 0 then 0 else x
  have hf : f ∈ Z := by
    apply cyc
    intro i _
    change f i ∈ A
    unfold f
    split
    · exact A.zero_mem
    · exact hx
  have hz : H (Submodule.Quotient.mk ⟨f, hf⟩) = H 0 := by
    rw [act f hf, map_zero]
    rfl
  obtain ⟨g, hg⟩ := (Submodule.Quotient.mk_eq_zero _).mp (inj hz)
  change cartanDiff D 2 g.val = f at hg
  rw [dz _ g.property] at hg
  exact hnx (congrFun hg.symm 1)


lemma proper (K : Type) [Field K] :
    ¬ LinearMap.ker (model K (K × K)).ι ≤
      Submodule.span K ({1} : Set (T (K × K))) := by
  intro h
  let y : T (K × K) := ⟨(0, 1), 0⟩
  have hy : y ∈ LinearMap.ker (model K (K × K)).ι := rfl
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (h hy)
  have h1 : r * 1 = (0 : K) := congrArg (fun z : T (K × K) => z.fst.1) hr
  have h2 : r * 1 = (1 : K) := congrArg (fun z : T (K × K) => z.fst.2) hr
  exact zero_ne_one (h1.symm.trans h2)

end OMA.Aux_mo_265523

open OMA.Aux_mo_265523 in
theorem OMA.solution : type_of% @OMA.S_mo_265523.main := by
  refine ⟨general, ?_, ?_⟩
  · intro K _
    let A := Submodule.span K ({1} : Set (T (K × K)))
    have ha : A ≤ LinearMap.ker (model K (K × K)).ι := by
      apply Submodule.span_le.mpr
      intro y hy
      obtain rfl : y = 1 := hy
      rfl
    exact ⟨T (K × K), inferInstance, inferInstance, model K (K × K), conn K (K × K), A,
      exampleMap (conn K (K × K)) A rfl ha 1 (Submodule.subset_span rfl)
        one_ne_zero Not (proper K)⟩
  · intro K _
    exact ⟨T K, inferInstance, inferInstance, model K K, conn K K, LinearMap.ker (model K K).ι,
      exampleMap (conn K K) _ rfl le_rfl 1 (by rfl) one_ne_zero (fun p => p) le_rfl⟩
