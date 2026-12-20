import OMAStatements.S_mo_397661
import Mathlib

-- Problem: mo-397661
-- Upstream: https://mathoverflow.net/questions/397661
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_397661
open OMA.S_mo_397661 Set Topology Filter
open scoped ContDiff
noncomputable section

def q : Model → KleinBundle := Quotient.mk kleinSetoid

lemma rel (x y : Model) : q x = q y ↔ ∃ m n, y = move m n x :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := kleinSetoid) h⟩

lemma qm (m n : ℤ) (x : Model) : q (move m n x) = q x :=
  ((rel _ _).mpr ⟨m,n,rfl⟩).symm

lemma cm (m n : ℤ) : ContDiff ℂ ∞ (move m n) := by
  unfold move
  fun_prop

lemma oq : IsOpenMap q := by
  intro s hs
  have h : IsQuotientMap q := isQuotientMap_quotient_mk'
  rw [← h.isOpen_preimage]
  have e : q ⁻¹' (q '' s) = ⋃ m, ⋃ n, move m n ⁻¹' s := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨y,hy,he⟩
      obtain ⟨m,n,rfl⟩ := (rel x y).mp he.symm
      exact ⟨m,n,hy⟩
    · rintro ⟨m,n,hm⟩
      exact ⟨_,hm,qm m n x⟩
  rw [e]
  exact isOpen_iUnion fun m => isOpen_iUnion fun n => hs.preimage (cm m n).continuous

lemma haus : T2Space KleinBundle := by
  have h : IsQuotientMap q := isQuotientMap_quotient_mk'
  apply (t2Space_iff_of_isOpenQuotientMap ⟨h.surjective,h.continuous,oq⟩).mpr
  let S (a : ℂ) : Set (Model × Model) :=
    {p | p.2.1 - a * p.1.1 ∈ range ((↑) : ℤ → ℂ) ∧
      p.2.2 - p.1.2 ∈ ((↑) : ℤ → ℂ) '' {n | sign n = a}}
  have cl (a : ℂ) : IsClosed (S a) := by
    have hc := Complex.isClosedEmbedding_intCast
    exact (hc.isClosed_range.preimage
      (show Continuous (fun p : Model × Model => p.2.1 - a * p.1.1) by fun_prop)).inter
      ((hc.isClosedMap _ (isClosed_discrete {n | sign n = a})).preimage
      (show Continuous (fun p : Model × Model => p.2.2 - p.1.2) by fun_prop))
  have back (a : ℂ) (x y : Model) (hs : (x,y) ∈ S a) : q x = q y := by
    obtain ⟨⟨m,hm⟩,n,hn,he⟩ := hs
    change sign n = a at hn
    subst a
    apply (rel _ _).mpr
    exact ⟨m,n,Prod.ext (by simp only [move]; dsimp at hm; linear_combination -hm)
      (by simp only [move]; dsimp at he; linear_combination -he)⟩
  suffices {p : Model × Model | q p.1 = q p.2} = S 1 ∪ S (-1) by
    rw [this]
    exact (cl _).union (cl _)
  ext ⟨x,y⟩
  constructor
  · intro he
    obtain ⟨m,n,rfl⟩ := (rel x y).mp he
    have hs : (x,move m n x) ∈ S (sign n) :=
      ⟨⟨m,by simp [move]⟩,n,rfl,by simp [move]⟩
    have hn : sign n = 1 ∨ sign n = -1 := by
      rw [sign, neg_one_zpow_eq_ite]
      split <;> simp
    rcases hn with e | e
    · left; rwa [← e]
    · right; rwa [← e]
  · exact fun he => Or.elim he (back _ x y) (back _ x y)

lemma small (n : ℤ) (h : ‖(n : ℂ)‖ < 1) : n = 0 := by
  rw [Complex.norm_intCast] at h
  by_contra hn
  exact h.not_ge (by exact_mod_cast Int.one_le_abs hn)

lemma inj (c : Model) : InjOn q (Metric.ball c (1/2)) := by
  intro x hx y hy he
  have d : dist y x < 1 := by
    have := dist_triangle y c x
    rw [dist_comm c x] at this
    linarith [Metric.mem_ball.mp hx, Metric.mem_ball.mp hy]
  obtain ⟨m,n,rfl⟩ := (rel _ _).mp he
  rw [Prod.dist_eq, max_lt_iff] at d
  have hn := small n (by simpa [move,dist_eq_norm] using d.2)
  subst n
  have hm := small m (by simpa [move,sign,dist_eq_norm] using d.1)
  subst m
  simp [move,sign]

def chart (i : KleinBundle) : OpenPartialHomeomorph KleinBundle Model :=
  (OpenPartialHomeomorph.ofContinuousOpen
    ((inj i.out).toPartialEquiv q _) (show Continuous q from continuous_quotient_mk').continuousOn
    oq Metric.isOpen_ball).symm

lemma covers (i : KleinBundle) : i ∈ (chart i).source :=
  ⟨i.out, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1/2), Quotient.out_eq i⟩

lemma transition (i j : KleinBundle) (x : Model)
    (hx : x ∈ overlap (chart i) (chart j)) :
    ∃ m n, (chart j ∘ (chart i).symm) =ᶠ[𝓝 x] move m n := by
  have hj : q x ∈ (chart j).source := hx.2
  have he : q ((chart j) (q x)) = q x := (chart j).left_inv hj
  obtain ⟨m,n,hm⟩ := (rel _ _).mp he.symm
  have ht := (chart j).map_source hj
  rw [hm] at ht
  refine ⟨m,n,?_⟩
  filter_upwards [((cm m n).continuous.continuousAt (x := x))
    ((chart j).open_target.mem_nhds ht)] with y hy
  change chart j (q y) = move m n y
  rw [← qm m n y]
  exact (chart j).right_inv hy

def area (u v : Model) : ℝ :=
  u.1.re * v.1.im - u.1.im * v.1.re + (u.2.re * v.2.im - u.2.im * v.2.re)

def omega : TwoForm where
  toFun u := {
    toFun := area u
    map_add' := by intros; simp [area]; ring
    map_smul' := by intros; simp [area]; ring }
  map_add' := by intros; apply LinearMap.ext; intro v; simp [area]; ring
  map_smul' := by intros; apply LinearMap.ext; intro v; simp [area]; ring

lemma smoothArea : ContDiff ℝ ∞ (fun x : Model × Model × Model => area x.2.1 x.2.2) := by
  unfold area
  change ContDiff ℝ ∞ (fun x : Model × Model × Model =>
    Complex.reCLM x.2.1.1 * Complex.imCLM x.2.2.1 -
    Complex.imCLM x.2.1.1 * Complex.reCLM x.2.2.1 +
    (Complex.reCLM x.2.1.2 * Complex.imCLM x.2.2.2 -
    Complex.imCLM x.2.1.2 * Complex.reCLM x.2.2.2))
  fun_prop

lemma pos (u : Model) (hu : u ≠ 0) : 0 < area u (Complex.I • u) := by
  have he : area u (Complex.I • u) = Complex.normSq u.1 + Complex.normSq u.2 := by
    simp [area,Complex.normSq_apply]
  rw [he]
  by_cases h : u.1 = 0
  · have h' : u.2 ≠ 0 := fun e => hu (Prod.ext h e)
    exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h')
  · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h) (Complex.normSq_nonneg _)

lemma deriv (m n : ℤ) (x u : Model) :
    fderiv ℝ (move m n) x u = (sign n * u.1, u.2) := by
  have h := (((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_smul (sign n)).add_const
    (m : ℂ)).prodMk ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).add_const (n : ℂ))
  exact DFunLike.congr_fun h.fderiv u

def atlas : KahlerAtlas KleinBundle where
  charts := chart
  mem_chart := covers
  holomorphic := by
    intro i j x hx
    obtain ⟨m,n,he⟩ := transition i j x hx
    exact ((cm m n).contDiffAt.congr_of_eventuallyEq he).contDiffWithinAt
  form := fun _ _ => omega
  smooth := fun _ => smoothArea.contDiffOn
  alternating := by
    intro i x hx u
    change area u u = 0
    unfold area
    ring
  hermitian := by
    intro i x hx u v
    change area (Complex.I • u) (Complex.I • v) = area u v
    simp [area]
    ring
  positive := fun _ _ _ => pos
  closed := by
    intros
    simp
  compatible := by
    intro i j x hx u v f
    obtain ⟨m,n,he⟩ := transition i j x hx
    change area (fderiv ℝ (chart j ∘ (chart i).symm) x u)
      (fderiv ℝ (chart j ∘ (chart i).symm) x v) = area u v
    rw [he.fderiv_eq, deriv, deriv, sign, neg_one_zpow_eq_ite]
    split <;> simp [area]

end
end OMA.Aux_mo_397661

open OMA.Aux_mo_397661 in
theorem OMA.solution : type_of% @OMA.S_mo_397661.main := by
  right
  exact ⟨haus, TopologicalSpace.Quotient.secondCountableTopology oq,
    inferInstance, ⟨atlas⟩⟩
