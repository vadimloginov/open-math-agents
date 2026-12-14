import OMAStatements.S_mo_313067
import Mathlib

-- Problem: mo-313067
-- Upstream: https://mathoverflow.net/questions/313067
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_313067
namespace OMA.Aux_mo_313067

section
variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A]
  (P : ℕ → Submodule R A)

lemma upper (n : ℕ) (h : ∀ r (d : Fin r → ℕ) (a : Fin r → A),
    (∀ i, 0 < d i) → (∀ i, a i ∈ P (d i)) → (List.ofFn a).prod ≠ 0 → r ≤ n) :
    cupLength R P ≤ n := by
  apply sSup_le
  rintro _ ⟨r,rfl,d,a,hd,ha,hp⟩
  exact_mod_cast h r d a hd ha hp

lemma lower (r : ℕ) (d : Fin r → ℕ) (a : Fin r → A)
    (hd : ∀ i, 0 < d i) (ha : ∀ i, a i ∈ P (d i)) (hp : (List.ofFn a).prod ≠ 0) :
    (r : ℕ∞) ≤ cupLength R P :=
  le_sSup (s := { n : ℕ∞ | ∃ (s : ℕ), n = (s : ℕ∞) ∧ ∃ (e : Fin s → ℕ) (b : Fin s → A),
    (∀ i, 0 < e i) ∧ (∀ i, b i ∈ P (e i)) ∧ (List.ofFn b).prod ≠ 0 })
    ⟨r,rfl,d,a,hd,ha,hp⟩

lemma bound (n : ℕ) (h : ∀ r (d : Fin r → ℕ) (a : Fin r → A),
    (∀ i, 0 < d i) → (∀ i, a i ∈ P (d i)) → (List.ofFn a).prod ≠ 0 → r < n)
    (hn : 0 < n) : cupLength R P + 1 ≤ n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.cast_succ]
    exact add_le_add_left (upper P n (fun r d a hd ha hp => Nat.le_of_lt_succ (h r d a hd ha hp))) _

variable (unitP : (1 : A) ∈ P 0)
  (mulP : ∀ i j : ℕ, ∀ a ∈ P i, ∀ b ∈ P j, a * b ∈ P (i + j))
include unitP mulP in
lemma degree (Q : ℕ → ℕ → Prop) (base : Q 0 0)
    (step : ∀ r i j : ℕ, i < j → Q r i → P j ≠ ⊥ → Q (r+1) j)
    (r : ℕ) (d : Fin r → ℕ) (a : Fin r → A)
    (hd : ∀ i, 0 < d i) (ha : ∀ i, a i ∈ P (d i)) (hp : (List.ofFn a).prod ≠ 0) :
    ∃ j, r ≤ j ∧ Q r j ∧ (List.ofFn a).prod ∈ P j ∧ P j ≠ ⊥ := by
  suffices ∃ j, r ≤ j ∧ Q r j ∧ (List.ofFn a).prod ∈ P j by
    obtain ⟨j,hj,hq,hm⟩ := this
    exact ⟨j,hj,hq,hm,fun e => hp (by simpa [e] using hm)⟩
  induction r with
  | zero => exact ⟨0,le_rfl,base,by simpa using unitP⟩
  | succ r ih =>
    rw [List.ofFn_succ,List.prod_cons] at hp ⊢
    obtain ⟨j,hj,hq,hm⟩ := ih (fun i => d i.succ) (fun i => a i.succ)
      (fun i => hd _) (fun i => ha _) (right_ne_zero_of_mul hp)
    have ht := mulP _ _ _ (ha 0) _ hm
    have hl := hd 0
    exact ⟨d 0 + j,by omega,step r j _ (by omega) hq (fun e => hp (by simpa [e] using ht)),ht⟩

include unitP mulP in
lemma cap (n : ℕ) (z : ∀ j, n < j → P j = ⊥) : cupLength R P ≤ n := by
  apply upper
  intro r d a hd ha hp
  obtain ⟨j,hj,_,_,hne⟩ := degree P unitP mulP (fun _ _ => True) trivial
    (by intros; trivial) r d a hd ha hp
  exact hj.trans (le_of_not_gt fun h => hne (z j h))
end
lemma bs : ∀ (k : Type*) [Field k] (A : Type*) [Ring A] [Algebra k A]
      (𝒜 : ℕ → Submodule k A) (N : ℕ),
      (1 : A) ∈ 𝒜 0 →
      (∀ i j : ℕ, ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, a * b ∈ 𝒜 (i + j)) →
      (∀ d : ℕ, N < d → 𝒜 d = ⊥) →
      (∀ d : ℕ, d ≤ N → Module.Finite k (𝒜 d)) →
      (1 : A) ≠ 0 →
      cupLength k 𝒜 + 1 ≤ (bettiSum k 𝒜 N : ℕ∞) := by
  intro k _ A _ _ P N u m z f nz
  have pos (j : ℕ) (h : P j ≠ ⊥) : 0 < Module.finrank k (P j) := by
    have := f j (le_of_not_gt fun l => h (z j l))
    obtain ⟨x,hx,hne⟩ := (P j).ne_bot_iff.mp h
    let _ : Nontrivial (P j) := ⟨⟨⟨x,hx⟩,0,fun e => hne (congrArg Subtype.val e)⟩⟩
    exact Module.finrank_pos
  have monoB (i j : ℕ) (h : i ≤ j) :
      bettiSum k P i ≤ bettiSum k P j :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have base : 0 < bettiSum k P 0 := by
    simpa [bettiSum] using pos 0 (fun e => nz (by simpa [e] using u))
  refine bound P _ ?_ (base.trans_le (monoB 0 N (by omega)))
  intro r d a hd ha hp
  have step (s i j : ℕ) (l : i < j) (q : s < bettiSum k P i) (h : P j ≠ ⊥) :
      s+1 < bettiSum k P j := by
    have t : s < ∑ x ∈ Finset.range j, Module.finrank k (P x) :=
      q.trans_le (Finset.sum_le_sum_of_subset (Finset.range_mono l))
    unfold bettiSum
    rw [Finset.sum_range_succ]
    exact Nat.add_lt_add_of_lt_of_le t (pos j h)
  obtain ⟨j,_,hj,_,hne⟩ := degree P u m (fun s i => s < bettiSum k P i)
    base step r d a hd ha hp
  exact hj.trans_le (monoB j N (le_of_not_gt fun h => hne (z j h)))

lemma ls : ∀ (X : Type*) [TopologicalSpace X] [Nonempty X]
      (R : Type*) [CommRing R] (A : Type*) [Ring A] [Algebra R A]
      (𝒜 : ℕ → Submodule R A) (vanish : Set X → Submodule R A),
      (∀ U : Set X, IsOpen U →
        (∃ x₀ : X, ContinuousMap.Homotopic
          ⟨(Subtype.val : U → X), continuous_subtype_val⟩
          (ContinuousMap.const U x₀)) →
        ∀ d : ℕ, 0 < d → 𝒜 d ≤ vanish U) →
      (∀ U V : Set X, ∀ a ∈ vanish U, ∀ b ∈ vanish V, a * b ∈ vanish (U ∪ V)) →
      vanish Set.univ = ⊥ →
      cupLength R 𝒜 + 1 ≤ lsCat X := by
  classical
  intro X _ _ R _ A _ _ P V hv hm hz
  apply le_sInf
  rintro _ ⟨U,hU,ho,hc,rfl⟩
  have pos : 0 < U.card := by
    by_contra! h
    simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)] at hU
    exact Set.univ_nonempty.ne_empty hU.symm
  refine bound P _ ?_ pos
  intro r d a hd ha hp
  by_contra! h
  apply hp
  suffices (List.ofFn a).prod ∈ V (⋃ u ∈ U, u) by simpa [hU,hz] using this
  clear hU hp
  induction r generalizing U with
  | zero => omega
  | succ r ih =>
    obtain ⟨u,hu⟩ := Finset.card_pos.mp pos
    have head := hv u (ho u hu) (hc u hu) _ (hd 0) (ha 0)
    rw [List.ofFn_succ,List.prod_cons]
    by_cases hr : r = 0
    · subst r
      have e : U = {u} := (Finset.eq_of_subset_of_card_le
        (Finset.singleton_subset_iff.mpr hu) (by simpa using h)).symm
      simpa [e] using head
    obtain ⟨W,hw,wp,wl,we⟩ : ∃ W : Finset (Set X), W ⊆ U ∧ 0 < W.card ∧
        W.card ≤ r ∧ insert u W = U := by
      by_cases l : U.card ≤ r
      · exact ⟨U, le_rfl,pos,l,Finset.insert_eq_of_mem hu⟩
      have he := Finset.card_erase_of_mem hu
      exact ⟨U.erase u,Finset.erase_subset _ _,by omega,by omega,Finset.insert_erase hu⟩
    have tail := ih W
      (fun v hv' => ho v (hw hv')) (fun v hv' => hc v (hw hv')) wp (fun i => d i.succ) (fun i => a i.succ)
      (fun i => hd _) (fun i => ha _) wl
    rw [← we,Finset.set_biUnion_insert]
    exact hm _ _ _ head _ tail
open scoped Topology ContinuousMap
lemma sph : ∀ n : ℕ,
      lsCat (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ≤ 2 := by
  classical
  intro n
  let E := EuclideanSpace ℝ (Fin (n+1))
  let S := Metric.sphere (0 : E) 1
  let v : E := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by
    exact (PiLp.norm_single 2 (fun _ : Fin (n+1) => ℝ) 0 1).trans norm_one
  let p : S := ⟨v,by simp [S,hv]⟩
  let q : S := ⟨-v,by simp [S,hv]⟩
  have h : p ≠ q := by
    intro e
    have t : v 0 = -v 0 := congrArg (fun x : S => x.val 0) e
    norm_num [v] at t
  let U : Finset (Set S) := {{p}ᶜ,{q}ᶜ}
  have c : U.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  refine le_trans (sInf_le ?_) (show (U.card : ℕ∞) ≤ 2 by exact_mod_cast c)
  refine ⟨U,?_,?_,?_,rfl⟩
  · ext x
    simp [U]
    grind
  · simp [U,isClosed_singleton.isOpen_compl]
  · intro u hu
    obtain ⟨x,rfl⟩ : ∃ x : S, u = {x}ᶜ := by
      simp only [U,Finset.mem_insert,Finset.mem_singleton] at hu
      exact hu.elim (fun e => ⟨p,e⟩) (fun e => ⟨q,e⟩)
    have hx : ‖x.val‖ = 1 := by simp
    have e := (stereographic hx).toHomeomorphSourceTarget
    rw [stereographic_source,stereographic_target] at e
    let _ : ContractibleSpace (↥({x}ᶜ : Set S)) :=
      (e.trans (Homeomorph.Set.univ _)).contractibleSpace
    obtain ⟨y,hy⟩ := id_nullhomotopic (↥({x}ᶜ : Set S))
    exact ⟨y.val,ContinuousMap.Homotopic.comp (.refl
      (⟨Subtype.val,continuous_subtype_val⟩ : C(↥({x}ᶜ : Set S), S))) hy⟩

section
variable (R : Type*) [CommRing R] (m : ℕ)

lemma shiftPow (d : ℕ) (i j : Fin m) :
    (shiftMat R m ^ d) i j = if i.val + d = j.val then 1 else 0 := by
  induction d generalizing i with
  | zero => simp [Matrix.one_apply,Fin.ext_iff]
  | succ d ih =>
    rw [pow_succ',Matrix.mul_apply]
    by_cases h : i.val + 1 < m
    · let k : Fin m := ⟨i.val+1,h⟩
      rw [Finset.sum_eq_single k]
      · rw [show shiftMat R m i k = 1 by simp [shiftMat,k],one_mul,ih]
        rw [show k.val + d = i.val + (d+1) by dsimp [k]; omega]
      · intro l _ hl
        have ne : i.val + 1 ≠ l.val := fun e => hl (Fin.ext e.symm)
        simp [shiftMat,ne]
      · simp
    · rw [if_neg (by omega)]
      apply Finset.sum_eq_zero
      intro l _
      have ne : i.val + 1 ≠ l.val := by omega
      simp [shiftMat,ne]

lemma shiftNe [Nontrivial R] (d : ℕ) (h : d < m) : shiftMat R m ^ d ≠ 0 := by
  intro e
  have t := shiftPow R m d ⟨0,by omega⟩ ⟨d,h⟩
  simp [e] at t

lemma truncEq (d : ℕ) :
    truncPolyPiece R m d = Submodule.span R {shiftMat R m ^ d} := by
  unfold truncPolyPiece
  split
  · rfl
  · have e : shiftMat R m ^ d = 0 := by
      ext i j
      rw [shiftPow,if_neg (by omega)]
      rfl
    simp [e]

lemma truncCL [Nontrivial R] (n : ℕ) :
    cupLength R (truncPolyPiece R (n+1)) = (n : ℕ∞) := by
  apply le_antisymm
  · apply cap
    · rw [truncEq,pow_zero]
      exact Submodule.mem_span_singleton_self _
    · intro i j a ha b hb
      rw [truncEq,Submodule.mem_span_singleton] at ha hb
      obtain ⟨x,rfl⟩ := ha
      obtain ⟨y,rfl⟩ := hb
      rw [truncEq,Submodule.mem_span_singleton]
      exact ⟨x*y,by rw [pow_add,smul_mul_assoc,mul_smul_comm,mul_smul]⟩
    · intro j hj
      simp [truncPolyPiece,show ¬ j < n+1 by omega]
  · apply lower _ n (fun _ => 1) (fun _ => shiftMat R (n+1))
    · simp
    · intro i
      rw [truncEq,pow_one]
      exact Submodule.mem_span_singleton_self _
    · rw [List.ofFn_const,List.prod_replicate]
      exact shiftNe _ _ _ (by omega)
end
lemma rp : ∀ k : ℕ,
      (1 : Matrix (Fin 2) (Fin 2) ℚ) ∈ rpOddRatPiece k 0 ∧
      (∀ i j : ℕ, ∀ a ∈ rpOddRatPiece k i, ∀ b ∈ rpOddRatPiece k j,
        a * b ∈ rpOddRatPiece k (i + j)) ∧
      bettiSum ℚ (rpOddRatPiece k) (2 * k + 1) = 2 ∧
      cupLength ℚ (rpOddRatPiece k) = 1 ∧
      cupLength (ZMod 2) (truncPolyPiece (ZMod 2) (2 * k + 2)) = (2 * k + 1 : ℕ) ∧
      ∀ (X : Type*) [TopologicalSpace X] [Nonempty X]
        (vanish : Set X → Submodule (ZMod 2) (Matrix (Fin (2 * k + 2)) (Fin (2 * k + 2)) (ZMod 2))),
        (∀ U : Set X, IsOpen U →
          (∃ x₀ : X, ContinuousMap.Homotopic
            ⟨(Subtype.val : U → X), continuous_subtype_val⟩
            (ContinuousMap.const U x₀)) →
          ∀ d : ℕ, 0 < d → truncPolyPiece (ZMod 2) (2 * k + 2) d ≤ vanish U) →
        (∀ U V : Set X, ∀ a ∈ vanish U, ∀ b ∈ vanish V, a * b ∈ vanish (U ∪ V)) →
        vanish Set.univ = ⊥ →
        ((2 * k + 2 : ℕ) : ℕ∞) ≤ lsCat X := by
  intro k
  have u : 1 ∈ rpOddRatPiece k 0 := by
    simp only [rpOddRatPiece,if_true,pow_zero]
    exact Submodule.mem_span_singleton_self _
  have m : ∀ i j : ℕ, ∀ a ∈ rpOddRatPiece k i, ∀ b ∈ rpOddRatPiece k j,
      a*b ∈ rpOddRatPiece k (i+j) := by
    intro i j a ha b hb
    by_cases hi : i = 0
    · subst i
      simp only [rpOddRatPiece,if_true,pow_zero,Submodule.mem_span_singleton] at ha
      obtain ⟨x,rfl⟩ := ha
      rw [smul_mul_assoc,one_mul,zero_add]
      exact Submodule.smul_mem _ _ hb
    by_cases hj : j = 0
    · subst j
      simp only [rpOddRatPiece,if_true,pow_zero,Submodule.mem_span_singleton] at hb
      obtain ⟨x,rfl⟩ := hb
      rw [mul_smul_comm,mul_one,add_zero]
      exact Submodule.smul_mem _ _ ha
    by_cases ti : i = 2*k+1
    swap
    · simp [rpOddRatPiece,hi,ti] at ha
      simp [ha]
    by_cases tj : j = 2*k+1
    swap
    · simp [rpOddRatPiece,hj,tj] at hb
      simp [hb]
    simp only [rpOddRatPiece,if_neg hi,if_neg hj,if_pos ti,if_pos tj,
      Submodule.mem_span_singleton,pow_one] at ha hb
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := hb
    have e : shiftMat ℚ 2 ^ 2 = 0 := by
      ext l t
      rw [shiftPow,if_neg (by omega)]
      rfl
    rw [smul_mul_assoc,mul_smul_comm,← pow_two,e,smul_zero,smul_zero]
    exact Submodule.zero_mem _
  have b : bettiSum ℚ (rpOddRatPiece k) (2*k+1) = 2 := by
    unfold bettiSum
    rw [Finset.sum_range_succ,Finset.sum_eq_single 0]
    · rw [rpOddRatPiece,if_pos rfl,rpOddRatPiece,if_neg (by omega),if_pos rfl,
        finrank_span_singleton (shiftNe ℚ 2 0 (by decide)),
        finrank_span_singleton (shiftNe ℚ 2 1 (by decide))]
    · intro i hi h
      rw [rpOddRatPiece,if_neg h,if_neg (Finset.mem_range.mp hi).ne]
      simp
    · simp
  have c := truncCL (ZMod 2) (2*k+1)
  refine ⟨u,m,b,le_antisymm ?_ ?_,c,?_⟩
  · have t := bs ℚ _ (rpOddRatPiece k) (2*k+1) u m
      (fun i hi => by simp [rpOddRatPiece,show i ≠ 0 by omega,hi.ne']) (by intros; infer_instance)
      one_ne_zero
    rw [b] at t
    apply (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp
    norm_num at t ⊢
    exact t
  · have t := lower (rpOddRatPiece k) 1 (fun _ => 2*k+1) (fun _ => shiftMat ℚ 2)
      (by simp) (by intro i; simp [rpOddRatPiece])
      (by rw [List.ofFn_const,List.prod_replicate]; exact shiftNe _ _ _ (by decide))
    simpa using t
  · intro X _ _ V hv hm hz
    have t := ls X _ _ _ V hv hm hz
    rw [c] at t
    exact_mod_cast t

section
variable (g : ℕ)

def L : (Fin (2*g) → ℚ) →ₗ[ℚ] Matrix (Fin (2*g+2)) (Fin (2*g+2)) ℚ where
  toFun v := surfMat g 0 v 0
  map_add' v w := by
    ext i j
    simp only [Matrix.add_apply,surfMat,Matrix.of_apply,sympVec,Pi.add_apply]
    split_ifs <;> simp [add_comm]
  map_smul' c v := by
    ext i j
    simp only [Matrix.smul_apply,surfMat,Matrix.of_apply,sympVec,Pi.smul_apply,
      RingHom.id_apply]
    split_ifs <;> simp

lemma rowL (v : Fin (2*g) → ℚ) (i : Fin (2*g)) :
    L g v 0 ⟨i.val+1,by omega⟩ = v i := by
  change surfMat g 0 v 0 _ _ = _
  simp [surfMat,i.isLt.ne,show i.val+1 ≤ 2*g by omega]

lemma rangeL : surfPiece g 1 = LinearMap.range (L g) := by
  change Submodule.span ℚ (LinearMap.range (L g) : Set (Matrix (Fin (2*g+2)) (Fin (2*g+2)) ℚ)) = _
  rw [Submodule.span_eq]

lemma ident : surfMat g 1 0 0 = 1 := by
  ext i j
  simp only [surfMat,Matrix.of_apply,Matrix.one_apply,Fin.ext_iff,sympVec,Pi.zero_apply]
  split_ifs <;> first | rfl | omega

abbrev last : Fin (2*g+2) := ⟨2*g+1,by omega⟩

lemma topEntry (i j : Fin (2*g+2)) :
    surfMat g 0 0 1 i j = if i = 0 ∧ j = last g then 1 else 0 := by
  simp only [surfMat,Matrix.of_apply,Fin.ext_iff,Fin.val_zero,last,sympVec,Pi.zero_apply]
  split_ifs <;> first | rfl | omega

def wt (i : Fin (2*g+2)) : ℕ :=
  if i.val = 0 then 0 else if i.val = 2*g+1 then 2 else 1

lemma supportS (d : ℕ) (a : Matrix (Fin (2*g+2)) (Fin (2*g+2)) ℚ)
    (ha : a ∈ surfPiece g d) (i j : Fin (2*g+2)) (h : a i j ≠ 0) :
    wt g i + d = wt g j := by
  match d with
  | 0 =>
    rw [surfPiece,ident,Submodule.mem_span_singleton] at ha
    obtain ⟨x,rfl⟩ := ha
    by_cases e : i = j
    · simp [e]
    · simp [e] at h
  | 1 =>
    rw [rangeL] at ha
    obtain ⟨v,rfl⟩ := ha
    change surfMat g 0 v 0 i j ≠ 0 at h
    simp only [surfMat,Matrix.of_apply] at h
    unfold wt
    split_ifs at h ⊢ <;> first | contradiction | omega
  | 2 =>
    rw [surfPiece,Submodule.mem_span_singleton] at ha
    obtain ⟨x,rfl⟩ := ha
    rw [Matrix.smul_apply,topEntry] at h
    split at h
    · rename_i e
      simp [e.1,e.2,wt,last]
    · simp at h
  | d+3 =>
    rw [surfPiece,Submodule.mem_bot] at ha
    simp [ha] at h

lemma surfMul (i j : ℕ) (a : Matrix (Fin (2*g+2)) (Fin (2*g+2)) ℚ)
    (ha : a ∈ surfPiece g i) (b : Matrix (Fin (2*g+2)) (Fin (2*g+2)) ℚ)
    (hb : b ∈ surfPiece g j) : a*b ∈ surfPiece g (i+j) := by
  by_cases hi : i = 0
  · subst i
    rw [surfPiece,ident,Submodule.mem_span_singleton] at ha
    obtain ⟨x,rfl⟩ := ha
    rw [smul_mul_assoc,one_mul,zero_add]
    exact Submodule.smul_mem _ _ hb
  by_cases hj : j = 0
  · subst j
    rw [surfPiece,ident,Submodule.mem_span_singleton] at hb
    obtain ⟨x,rfl⟩ := hb
    rw [mul_smul_comm,mul_one,add_zero]
    exact Submodule.smul_mem _ _ ha
  have supp (l t : Fin (2*g+2)) (h : (a*b) l t ≠ 0) :
      i+j = 2 ∧ l = 0 ∧ t = last g := by
    rw [Matrix.mul_apply] at h
    obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have e := supportS g i a ha l k (left_ne_zero_of_mul hk)
    have f := supportS g j b hb k t (right_ne_zero_of_mul hk)
    have eq : wt g l + (i+j) = wt g t := by omega
    simp only [wt,Fin.ext_iff,Fin.val_zero,last] at eq ⊢
    split_ifs at eq <;> omega
  by_cases e : i+j = 2
  · rw [e,surfPiece,Submodule.mem_span_singleton]
    refine ⟨(a*b) 0 (last g),?_⟩
    ext l t
    rw [Matrix.smul_apply,topEntry]
    split
    · rename_i ht
      simp [ht.1,ht.2]
    · rename_i ht
      rw [smul_zero]
      exact (Classical.byContradiction fun h => ht (supp l t h).2).symm
  · have z : a*b = 0 := by
      ext l t
      exact Classical.byContradiction fun h => e (supp l t h).1
    rw [z]
    exact Submodule.zero_mem _

lemma pairNe (hg : 1 ≤ g) :
    ∃ a ∈ surfPiece g 1, ∃ b ∈ surfPiece g 1, a*b ≠ 0 := by
  let v : Fin (2*g) → ℚ := fun i => if i.val = 0 then 1 else 0
  let w : Fin (2*g) → ℚ := fun _ => 1
  rw [rangeL]
  refine ⟨L g v,⟨v,rfl⟩,L g w,⟨w,rfl⟩,?_⟩
  let k : Fin (2*g+2) := ⟨1,by omega⟩
  intro e
  have t := congrArg (fun M : Matrix (Fin (2*g+2)) (Fin (2*g+2)) ℚ =>
    M 0 (last g)) e
  change (L g v * L g w) 0 (last g) = 0 at t
  rw [Matrix.mul_apply,Finset.sum_eq_single k] at t
  · have a : L g v 0 k = 1 := rowL g v ⟨0,by omega⟩
    have b : L g w k (last g) = -1 := by
      change surfMat g 0 w 0 k (last g) = _
      simp [surfMat,k,last,sympVec,w,show 1 ≤ 2*g by omega,show 2*g ≠ 0 by omega]
    norm_num [a,b] at t
  · intro l _ hl
    suffices L g v 0 l = 0 by rw [this,zero_mul]
    by_contra hn
    have ht := supportS g 1 (L g v) (by rw [rangeL]; exact ⟨v,rfl⟩) 0 l hn
    change 0 + 1 = (if l.val = 0 then 0 else if l.val = 2*g+1 then 2 else 1) at ht
    have lo : 0 < l.val := by split_ifs at ht <;> omega
    have up : l.val ≤ 2*g := by split_ifs at ht <;> omega
    let i : Fin (2*g) := ⟨l.val-1,by omega⟩
    have el : l = (⟨i.val+1,by dsimp [i]; omega⟩ : Fin (2*g+2)) := by
      apply Fin.ext
      dsimp [i]
      omega
    apply hn
    rw [el,rowL]
    exact if_neg (show i.val ≠ 0 by
      intro e
      apply hl
      apply Fin.ext
      change l.val = 1
      dsimp [i] at e
      omega)
  · simp
end

lemma surf : ∀ g : ℕ, 1 ≤ g →
      (1 : Matrix (Fin (2 * g + 2)) (Fin (2 * g + 2)) ℚ) ∈ surfPiece g 0 ∧
      (∀ i j : ℕ, ∀ a ∈ surfPiece g i, ∀ b ∈ surfPiece g j, a * b ∈ surfPiece g (i + j)) ∧
      bettiSum ℚ (surfPiece g) 2 = 2 + 2 * g ∧
      cupLength ℚ (surfPiece g) = 2 := by
  intro g hg
  have u : 1 ∈ surfPiece g 0 := by
    rw [surfPiece,ident]
    exact Submodule.mem_span_singleton_self _
  refine ⟨u,surfMul g,?_,le_antisymm ?_ ?_⟩
  · have inj : Function.Injective (L g) := by
      intro v w e
      funext i
      rw [← rowL g v i,e,rowL]
    have nz : surfMat g 0 0 1 ≠ 0 := by
      intro e
      have t := topEntry g 0 (last g)
      simp [e] at t
    have d : Module.finrank ℚ (surfPiece g 1) = 2*g := by
      rw [rangeL,LinearMap.finrank_range_of_inj inj]
      simp
    unfold bettiSum
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one,d,
      surfPiece,ident,finrank_span_singleton one_ne_zero,surfPiece,
      finrank_span_singleton nz]
    omega
  · have t := cap _ u (surfMul g) 2 (by
      intro j hj
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ j by omega)
      rw [Nat.add_comm 3 l,surfPiece])
    simpa using t
  · obtain ⟨a,ha,b,hb,h⟩ := pairNe g hg
    have t := lower (surfPiece g) 2 (fun _ => 1) ![a,b] (by simp)
      (by intro i; fin_cases i <;> assumption)
      (by simpa [List.ofFn_succ] using h)
    simpa using t

end OMA.Aux_mo_313067

open OMA.Aux_mo_313067

theorem OMA.solution : type_of% @OMA.S_mo_313067.main := by
  exact ⟨bs,ls,sph,surf,rp⟩
