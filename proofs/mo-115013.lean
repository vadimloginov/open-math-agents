import OMAStatements.S_mo_115013
import Mathlib

-- Problem: mo-115013
-- Upstream: https://mathoverflow.net/questions/115013
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace P115013
open OMA.S_mo_115013

theorem sumFin_eq : ∀ {n : Nat} (f : Fin n → Int), sumFin f = ∑ i, f i
  | 0, f => by simp [sumFin]
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc, sumFin, sumFin_eq]
    rfl

theorem dot_eq {r : Nat} (m u : Fin r → Int) : dotInt m u = ∑ k, m k * u k := sumFin_eq _

theorem dot_zero_left {r : Nat} (u : Fin r → Int) : dotInt (fun _ => 0) u = 0 := by
  simp [dot_eq]

theorem dot_zero_right {r : Nat} (u : Fin r → Int) : dotInt u (fun _ => 0) = 0 := by
  simp [dot_eq]

theorem dot_sub {r : Nat} (a b u : Fin r → Int) :
    dotInt (fun k => a k - b k) u = dotInt a u - dotInt b u := by
  simp only [dot_eq, sub_mul, Finset.sum_sub_distrib]

theorem dot_neg {r : Nat} (a u : Fin r → Int) :
    dotInt (fun k => - a k) u = - dotInt a u := by
  simp only [dot_eq, neg_mul, Finset.sum_neg_distrib]

theorem dot_smul_right {r : Nat} (a u : Fin r → Int) (t : Int) :
    dotInt a (fun k => t * u k) = t * dotInt a u := by
  simp only [dot_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- the element of M with prescribed coordinates on the cone -/
def comb {r : Nat} (F : SmoothFan r) (c : Fin F.numCones) (a : Fin r → Int) : Fin r → Int :=
  fun k => sumFin (fun i : Fin r => F.dualBasis c i k * a i)

theorem dot_comb {r : Nat} (F : SmoothFan r) (c : Fin F.numCones) (a : Fin r → Int) (i : Fin r) :
    dotInt (comb F c a) (F.ray (F.coneRays c i)) = a i := by
  have h : ∀ j, ∑ k, F.dualBasis c j k * F.ray (F.coneRays c i) k = if j = i then 1 else 0 :=
    fun j => by rw [← dot_eq]; exact F.unimodular c j i
  simp only [dot_eq, comb, sumFin_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc _ = ∑ j, a j * ∑ k, F.dualBasis c j k * F.ray (F.coneRays c i) k := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = a i := by simp [h]

theorem comb_dot {r : Nat} (F : SmoothFan r) (c : Fin F.numCones) (m : Fin r → Int) :
    comb F c (fun i => dotInt m (F.ray (F.coneRays c i))) = m := by
  funext k
  have h : ∀ l, ∑ i, F.dualBasis c i k * F.ray (F.coneRays c i) l = if k = l then 1 else 0 :=
    fun l => by rw [← sumFin_eq]; exact F.unimodular_dual c k l
  simp only [comb, dot_eq, sumFin_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc _ = ∑ l, m l * ∑ i, F.dualBasis c i k * F.ray (F.coneRays c i) l := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = m k := by simp [h]

theorem vec_expand {r : Nat} (F : SmoothFan r) (c : Fin F.numCones) (v : Fin r → Int) (l : Fin r) :
    v l = ∑ i, dotInt (F.dualBasis c i) v * F.ray (F.coneRays c i) l := by
  have h : ∀ k, ∑ i, F.dualBasis c i k * F.ray (F.coneRays c i) l = if k = l then 1 else 0 :=
    fun k => by rw [← sumFin_eq]; exact F.unimodular_dual c k l
  simp only [dot_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  symm
  calc _ = ∑ k, v k * ∑ i, F.dualBasis c i k * F.ray (F.coneRays c i) l := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ = v l := by simp [h]

theorem cone_ext {r : Nat} (F : SmoothFan r) (c : Fin F.numCones) (m m' : Fin r → Int)
    (h : ∀ i, dotInt m (F.ray (F.coneRays c i)) = dotInt m' (F.ray (F.coneRays c i))) : m = m' := by
  rw [← comb_dot F c m, ← comb_dot F c m']
  congr 1
  funext i
  exact h i

theorem cone_zero {r : Nat} (F : SmoothFan r) (c : Fin F.numCones) (m : Fin r → Int)
    (h : ∀ i, dotInt m (F.ray (F.coneRays c i)) = 0) : m = fun _ => 0 :=
  cone_ext F c _ _ fun i => by rw [h i, dot_zero_left]

theorem right_zero {r : Nat} (v : Fin r → Int) (h : ∀ m, dotInt m v = 0) : v = fun _ => 0 := by
  funext k
  have := h (fun j => if j = k then 1 else 0)
  simpa [dot_eq] using this

theorem pair_reg {r : Nat} (F : SmoothFan r) (c : Fin F.numCones) (ω : RegForms r) (i : Fin r)
    (α : MultiIdx r) :
    dotInt (fun k => regToLog F c ω k α) (F.ray (F.coneRays c i)) = mulZ i (ω i) α :=
  dot_comb F c (fun i => mulZ i (ω i) α) i

/-- increment -/
def inc {r : Nat} (i : Fin r) (α : MultiIdx r) : MultiIdx r := fun j => if j = i then α j + 1 else α j

theorem mulZ_inc {r : Nat} (i : Fin r) (f : ChartRing r) (α : MultiIdx r) :
    mulZ i f (inc i α) = f α := by
  have h : decAt i (inc i α) = α := by
    funext j
    by_cases hj : j = i <;> simp [decAt, inc, hj]
  have h0 : inc i α i ≠ 0 := by simp [inc]
  rw [mulZ, if_neg h0, h]

theorem inc_dec {r : Nat} (i : Fin r) (α : MultiIdx r) (h : α i ≠ 0) : inc i (decAt i α) = α := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [decAt, inc, if_true]
    omega
  · simp [decAt, inc, hj]

theorem reg_inj {r : Nat} (ω1 ω2 : RegForms r)
    (h : ∀ i α, mulZ i (ω1 i) α = mulZ i (ω2 i) α) : ω1 = ω2 := by
  funext i α
  rw [← mulZ_inc i (ω1 i) α, ← mulZ_inc i (ω2 i) α, h]

theorem reg_exists {r : Nat} (F : SmoothFan r) (c : Fin F.numCones) (η : LogForms r)
    (h : ∀ i α, α i = 0 → dotInt (fun k => η k α) (F.ray (F.coneRays c i)) = 0) :
    ∃ ω, regToLog F c ω = η := by
  refine ⟨fun i α => dotInt (fun k => η k (inc i α)) (F.ray (F.coneRays c i)), ?_⟩
  funext k α
  refine congrFun (cone_ext F c (fun k => regToLog F c _ k α) (fun k => η k α) fun i => ?_) k
  rw [pair_reg]
  by_cases h0 : α i = 0
  · rw [mulZ, if_pos h0, h i α h0]
  · rw [mulZ, if_neg h0]
    simp only [inc_dec i α h0]

theorem part1 {r : Nat} (F : SmoothFan r) (c : Fin F.numCones) :
      (∀ ω1 ω2, regToLog F c ω1 = regToLog F c ω2 → ω1 = ω2) ∧
      (∀ ω, ∀ i, (resMap F c (regToLog F c ω) i).1 = fun _ => 0) ∧
      (∀ η, (∀ i, (resMap F c η i).1 = fun _ => 0) ↔ ∃ ω, regToLog F c ω = η) ∧
      (∀ g : (i : Fin r) → BoundaryRing r i, ∃ η, resMap F c η = g) := by
  have h2 : ∀ ω, ∀ i, (resMap F c (regToLog F c ω) i).1 = fun _ => 0 := by
    intro ω i
    funext α
    change (if α i = 0 then dotInt (fun k => regToLog F c ω k α) (F.ray (F.coneRays c i)) else 0) = 0
    split_ifs with h
    · rw [pair_reg, mulZ, if_pos h]
    · rfl
  refine ⟨?_, h2, ?_, ?_⟩
  · intro ω1 ω2 h
    refine reg_inj _ _ fun i α => ?_
    rw [← pair_reg F c, ← pair_reg F c, h]
  · intro η
    constructor
    · intro h
      refine reg_exists F c η fun i α h0 => ?_
      have h1 : (if α i = 0 then dotInt (fun k => η k α) (F.ray (F.coneRays c i)) else 0) = 0 :=
        congrFun (h i) α
      rwa [if_pos h0] at h1
    · rintro ⟨ω, rfl⟩
      exact h2 ω
  · intro g
    refine ⟨fun k α => comb F c (fun i => (g i).1 α) k, ?_⟩
    funext i
    apply Subtype.ext
    funext α
    change (if α i = 0 then dotInt (comb F c (fun i => (g i).1 α)) (F.ray (F.coneRays c i)) else 0) = _
    rw [dot_comb]
    split_ifs with h
    · rfl
    · exact ((g i).2 α h).symm

theorem linEquiv_equiv {r : Nat} (F : SmoothFan r) : Equivalence (LinEquiv F) where
  refl D := ⟨fun _ => 0, fun ρ => by rw [divMap, dot_zero_left, sub_self]⟩
  symm := by
    rintro D E ⟨m, h⟩
    refine ⟨fun k => - m k, fun ρ => ?_⟩
    have := h ρ
    rw [divMap] at this ⊢
    rw [dot_neg]
    omega
  trans := by
    rintro D E G ⟨m, h⟩ ⟨n, h'⟩
    refine ⟨fun k => m k - (- n k), fun ρ => ?_⟩
    have h1 := h ρ
    have h2 := h' ρ
    rw [divMap] at h1 h2 ⊢
    rw [dot_sub, dot_neg]
    omega

theorem proj_eq {r : Nat} (F : SmoothFan r) (D E : Fin F.numRays → Int) :
    picProj F D = picProj F E ↔ LinEquiv F D E :=
  ⟨fun h => (linEquiv_equiv F).eqvGen_iff.1 (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

theorem proj_zero {r : Nat} (F : SmoothFan r) (D : Fin F.numRays → Int) :
    picProj F D = picZero F ↔ ∃ m, D = divMap F m := by
  rw [picZero, proj_eq]
  constructor
  · intro h
    obtain ⟨m, h⟩ := (linEquiv_equiv F).symm h
    exact ⟨m, funext fun ρ => by rw [← h ρ, sub_zero]⟩
  · rintro ⟨m, rfl⟩
    exact (linEquiv_equiv F).symm ⟨m, fun ρ => sub_zero _⟩

theorem part2 {r : Nat} (F : SmoothFan r) :
      (∀ m1 m2, divMap F m1 = divMap F m2 → m1 = m2) ∧
      (∀ D, picProj F D = picZero F ↔ ∃ m, D = divMap F m) ∧
      (∀ (c : Fin F.numCones),
        (∀ ω1 ω2, eulerIncl F c ω1 = eulerIncl F c ω2 → ω1 = ω2) ∧
        (∀ ω α, eulerProj F c (eulerIncl F c ω) α = picZero F) ∧
        (∀ s, (∀ α, eulerProj F c s α = picZero F) ↔ ∃ ω, eulerIncl F c ω = s) ∧
        (∀ P : MultiIdx r → PicGroup F, ∃ s, eulerProj F c s = P)) ∧
      (IsCentrallySymmetric F → ∀ D, LinEquiv F (canonicalDiv F) D →
        totalDivDeg F D = -(F.numRays : Int)) := by
  refine ⟨?_, proj_zero F, ?_, ?_⟩
  · intro m1 m2 h
    exact cone_ext F ⟨0, F.hasCone⟩ _ _ fun i => congrFun h _
  · intro c
    have h2 : ∀ ω α, eulerProj F c (eulerIncl F c ω) α = picZero F := fun ω α =>
      (proj_zero F _).2 ⟨fun k => regToLog F c ω k α, rfl⟩
    refine ⟨?_, h2, ?_, ?_⟩
    · intro ω1 ω2 h
      refine reg_inj _ _ fun i α => ?_
      rw [← pair_reg F c, ← pair_reg F c]
      exact congrFun (congrFun (congrArg Subtype.val h) (F.coneRays c i)) α
    · intro s
      constructor
      · intro h
        choose m hm using fun α => (proj_zero F _).1 (h α)
        have hm' : ∀ α ρ, s.1 ρ α = dotInt (m α) (F.ray ρ) := fun α ρ => congrFun (hm α) ρ
        obtain ⟨ω, hω⟩ := reg_exists F c (fun k α => m α k) (fun i α h0 => by
          rw [← s.2 i α h0, hm' α])
        refine ⟨ω, Subtype.ext ?_⟩
        funext ρ α
        change dotInt (fun k => regToLog F c ω k α) (F.ray ρ) = _
        rw [hω, hm']
      · rintro ⟨ω, rfl⟩
        exact h2 ω
    · intro P
      choose D hD using fun α => Quot.exists_rep (P α)
      refine ⟨⟨fun ρ α => D α ρ - dotInt (comb F c fun i => D α (F.coneRays c i)) (F.ray ρ), ?_⟩, ?_⟩
      · intro i α _
        simp only [dot_comb, sub_self]
      · funext α
        rw [← hD α]
        refine Quot.sound ⟨comb F c fun i => D α (F.coneRays c i), fun ρ => ?_⟩
        rw [divMap]
        ring
  · rintro ⟨opp, h1, h2⟩ D ⟨m, hm⟩
    have hs : ∑ ρ, dotInt m (F.ray ρ) = 0 := by
      have e : ∑ ρ, dotInt m (F.ray (opp ρ)) = ∑ ρ, dotInt m (F.ray ρ) :=
        Equiv.sum_comp (Function.Involutive.toPerm opp h1) fun ρ => dotInt m (F.ray ρ)
      have e2 : ∀ ρ, dotInt m (F.ray (opp ρ)) = - dotInt m (F.ray ρ) := fun ρ => by
        simp only [dot_eq, h2, mul_neg, Finset.sum_neg_distrib]
      simp only [e2, Finset.sum_neg_distrib] at e
      omega
    have hD : ∀ ρ, D ρ = -1 + dotInt m (F.ray ρ) := fun ρ => by
      have := hm ρ
      rw [divMap, canonicalDiv] at this
      omega
    rw [totalDivDeg, sumFin_eq]
    simp only [hD, Finset.sum_add_distrib, hs]
    simp

theorem cot_neg {r : Nat} (F : SmoothFan r) (ρ : Fin F.numRays) (j : Int) (m : Fin r → Int)
    (h : j ≤ -1) : klyachkoCotang F ρ j m ↔ True := by rw [klyachkoCotang, if_pos h]

theorem cot_zero {r : Nat} (F : SmoothFan r) (ρ : Fin F.numRays) (m : Fin r → Int) :
    klyachkoCotang F ρ 0 m ↔ dotInt m (F.ray ρ) = 0 := by
  rw [klyachkoCotang, if_neg (by omega), if_pos rfl]

theorem cot_pos {r : Nat} (F : SmoothFan r) (ρ : Fin F.numRays) (j : Int) (m : Fin r → Int)
    (h : 1 ≤ j) : klyachkoCotang F ρ j m ↔ m = fun _ => 0 := by
  rw [klyachkoCotang, if_neg (by omega), if_neg (by omega)]

theorem tan_neg {r : Nat} (F : SmoothFan r) (ρ : Fin F.numRays) (j : Int) (m : Fin r → Int)
    (h : j ≤ 0) : klyachkoTang F ρ j m ↔ True := by rw [klyachkoTang, if_pos h]

theorem tan_one {r : Nat} (F : SmoothFan r) (ρ : Fin F.numRays) (v : Fin r → Int) :
    klyachkoTang F ρ 1 v ↔ ∃ t : Int, v = fun k => t * F.ray ρ k := by
  rw [klyachkoTang, if_neg (by omega), if_pos rfl]

theorem tan_pos {r : Nat} (F : SmoothFan r) (ρ : Fin F.numRays) (j : Int) (m : Fin r → Int)
    (h : 2 ≤ j) : klyachkoTang F ρ j m ↔ m = fun _ => 0 := by
  rw [klyachkoTang, if_neg (by omega), if_neg (by omega)]

theorem tri (j : Int) : j ≤ -1 ∨ j = 0 ∨ 1 ≤ j := by omega

theorem part3 {r : Nat} (F : SmoothFan r) :
      (∀ ρ j1 j2 m, j1 ≤ j2 → klyachkoCotang F ρ j2 m → klyachkoCotang F ρ j1 m) ∧
      (∀ c i j m,
        klyachkoCotang F (F.coneRays c i) j m ↔
        (∀ i' : Fin r,
          (j ≥ 1 → dotInt m (F.ray (F.coneRays c i')) = 0) ∧
          (j = 0 → i' = i → dotInt m (F.ray (F.coneRays c i')) = 0))) ∧
      (∀ ρ j m, klyachkoCotang F ρ j m ↔
        ∀ v, klyachkoTang F ρ (1 - j) v → dotInt m v = 0) ∧
      (∀ ρ j v, klyachkoTang F ρ j v ↔
        ∀ m, klyachkoCotang F ρ (1 - j) m → dotInt m v = 0) ∧
      (∀ m v, klyachkoGlobalCotang F m v → v = fun _ => 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ρ j1 j2 m hj h
    rcases tri j1 with h1 | rfl | h1
    · exact (cot_neg F ρ j1 m h1).2 trivial
    · rcases tri j2 with h2 | rfl | h2
      · omega
      · exact h
      · rw [cot_pos F ρ j2 m h2] at h
        rw [cot_zero, h, dot_zero_left]
    · rw [cot_pos F ρ j2 m (by omega)] at h
      rwa [cot_pos F ρ j1 m h1]
  · intro c i j m
    rcases tri j with h1 | rfl | h1
    · rw [cot_neg F _ j m h1]
      exact ⟨fun _ i' => ⟨fun h => by omega, fun h => by omega⟩, fun _ => trivial⟩
    · rw [cot_zero]
      constructor
      · intro h i'
        refine ⟨fun h => by omega, fun _ e => ?_⟩
        rw [e, h]
      · intro h
        exact (h i).2 rfl rfl
    · rw [cot_pos F _ j m h1]
      constructor
      · rintro rfl i'
        exact ⟨fun _ => dot_zero_left _, fun _ _ => dot_zero_left _⟩
      · intro h
        exact cone_zero F c m fun i' => (h i').1 h1
  · intro ρ j m
    rcases tri j with h1 | rfl | h1
    · rw [cot_neg F _ j m h1]
      refine ⟨fun _ v hv => ?_, fun _ => trivial⟩
      rw [tan_pos F ρ _ v (by omega)] at hv
      rw [hv, dot_zero_right]
    · rw [cot_zero, sub_zero]
      constructor
      · intro h v hv
        obtain ⟨t, rfl⟩ := (tan_one F ρ v).1 hv
        rw [dot_smul_right, h, mul_zero]
      · intro h
        exact h _ ((tan_one F ρ _).2 ⟨1, by simp⟩)
    · rw [cot_pos F _ j m h1]
      constructor
      · rintro rfl v _
        exact dot_zero_left _
      · intro h
        exact cone_zero F ⟨0, F.hasCone⟩ m fun i => h _ ((tan_neg F ρ _ _ (by omega)).2 trivial)
  · intro ρ j v
    rcases tri (j - 1) with h1 | h1 | h1
    · rw [tan_neg F ρ j v (by omega)]
      refine ⟨fun _ m hm => ?_, fun _ => trivial⟩
      rw [cot_pos F ρ _ m (by omega)] at hm
      rw [hm, dot_zero_left]
    · obtain rfl : j = 1 := by omega
      rw [tan_one, sub_self]
      constructor
      · rintro ⟨t, rfl⟩ m hm
        rw [cot_zero] at hm
        rw [dot_smul_right, hm, mul_zero]
      · intro h
        obtain ⟨c, i, rfl⟩ := F.ray_in_cone ρ
        refine ⟨dotInt (F.dualBasis c i) v, funext fun l => ?_⟩
        rw [vec_expand F c v l]
        refine Finset.sum_eq_single i (fun i' _ hi => ?_) (fun hi => absurd (Finset.mem_univ i) hi)
        rw [h (F.dualBasis c i') ((cot_zero F _ _).2 (by rw [F.unimodular, if_neg hi])), zero_mul]
    · rw [tan_pos F ρ j v (by omega)]
      constructor
      · rintro rfl m _
        exact dot_zero_right _
      · intro h
        exact right_zero v fun m => h m ((cot_neg F ρ _ m (by omega)).2 trivial)
  · intro m v h
    by_cases hm : ∃ ρ, dotInt m (F.ray ρ) < 0
    · obtain ⟨ρ, hρ⟩ := hm
      exact (cot_pos F ρ _ v (by omega)).1 (h ρ)
    · have h0 : (fun k => - m k) = fun _ => 0 := F.complete _ fun ρ => by
        rw [dot_neg]
        by_contra hc
        exact hm ⟨ρ, by omega⟩
      have hm0 : ∀ ρ, - dotInt m (F.ray ρ) = 0 := fun ρ => by
        rw [← dot_neg, h0, dot_zero_left]
      refine cone_zero F ⟨0, F.hasCone⟩ v fun i => ?_
      have := h (F.coneRays ⟨0, F.hasCone⟩ i)
      rwa [hm0, cot_zero] at this

theorem part3w {r : Nat} (W : WeylFan r) (w : Fin W.weylOrder) (ρ : Fin W.fan.numRays) (j : Int)
      (m : Fin r → Int) :
      klyachkoCotang W.fan (W.actRay w ρ) j (W.actM w m) ↔ klyachkoCotang W.fan ρ j m := by
  rcases tri j with h1 | rfl | h1
  · rw [cot_neg _ _ _ _ h1, cot_neg _ _ _ _ h1]
  · rw [cot_zero, cot_zero, ← W.ray_equiv, W.pairing_inv]
  · rw [cot_pos _ _ _ _ h1, cot_pos _ _ _ _ h1]
    constructor
    · intro h
      exact W.actM_inj w _ _ (h.trans (W.actM_zero w).symm)
    · rintro rfl
      exact W.actM_zero w

theorem part4a : IsCentrallySymmetric weylFanA1.fan ∧
      totalDivDeg weylFanA1.fan (canonicalDiv weylFanA1.fan) = -2 ∧
      ∃ (deg : PicGroup weylFanA1.fan → Int) (inv : Int → PicGroup weylFanA1.fan),
        (∀ p, inv (deg p) = p) ∧ (∀ d, deg (inv d) = d) := by
  refine ⟨⟨fun ρ => (Fin.rev (n := 2) ρ : Fin 2), ?_, ?_⟩, by decide +kernel, ?_⟩
  · change ∀ ρ : Fin 2, Fin.rev (Fin.rev ρ) = ρ
    decide
  · change ∀ (ρ : Fin 2) (k : Fin 1), (if (Fin.rev ρ).1 = 0 then (1 : Int) else -1) = -(if ρ.1 = 0 then (1 : Int) else -1)
    decide
  · have d0 : ∀ m, divMap weylFanA1.fan m (0 : Fin 2) = m 0 := fun m => by
      change 0 + m 0 * 1 = m 0
      ring
    have d1 : ∀ m, divMap weylFanA1.fan m (1 : Fin 2) = - m 0 := fun m => by
      change 0 + m 0 * (-1) = - m 0
      ring
    refine ⟨Quot.lift (fun D => D (0 : Fin 2) + D (1 : Fin 2)) ?_,
      fun d => picProj _ (fun ρ : Fin 2 => if ρ = 0 then d else 0), ?_, ?_⟩
    · rintro D E ⟨m, h⟩
      have h0 := (h (0 : Fin 2)).trans (d0 m)
      have h1 := (h (1 : Fin 2)).trans (d1 m)
      change D (0 : Fin 2) + D (1 : Fin 2) = E (0 : Fin 2) + E (1 : Fin 2)
      omega
    · intro p
      induction p using Quot.ind with
      | mk D =>
        refine Quot.sound ⟨fun _ => - D (1 : Fin 2), ?_⟩
        refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
        · refine Eq.trans ?_ (d0 _).symm
          change D (0 : Fin 2) - (D (0 : Fin 2) + D (1 : Fin 2)) = - D (1 : Fin 2)
          ring
        · refine Eq.trans ?_ (d1 _).symm
          change D (1 : Fin 2) - 0 = - - D (1 : Fin 2)
          ring
    · intro d
      change d + 0 = d
      ring

theorem dot2 (m u : Fin 2 → Int) : dotInt m u = m 0 * u 0 + m 1 * u 1 := by
  rw [dot_eq, Fin.sum_univ_two]

def fanA2 : SmoothFan 2 where
  numRays := 6
  ray := rayA2
  numCones := 6
  hasCone := by decide
  coneRays := coneRaysA2
  dualBasis := dualBasisA2
  unimodular := by decide +kernel
  unimodular_dual := by decide +kernel
  coneRays_inj := by decide +kernel
  ray_in_cone := by decide +kernel
  complete := fun m hm => by
    have h0 := hm 0
    have h1 := hm 1
    have h3 := hm 3
    have h4 := hm 4
    rw [dot2] at h0 h1 h3 h4
    change m 0 * 1 + m 1 * 0 ≤ 0 at h0
    change m 0 * 0 + m 1 * 1 ≤ 0 at h1
    change m 0 * (-1) + m 1 * 0 ≤ 0 at h3
    change m 0 * 0 + m 1 * (-1) ≤ 0 at h4
    funext k
    revert k
    rw [Fin.forall_fin_two]
    constructor <;> omega

theorem forall6 {P : Fin 6 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) : ∀ i, P i := by
  intro i
  fin_cases i <;> assumption

def weylA2 : WeylFan 2 where
  fan := fanA2
  weylOrder := 6
  actN := actNA2
  actM := actMA2
  actRay := actRayA2
  actM_zero := by
    intro w
    funext k
    revert w k
    decide +kernel
  actM_inj := fun w m1 m2 h => by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have key : m1 0 = m2 0 ∧ m1 1 = m2 1 := by
      clear h
      revert w
      refine forall6 ?_ ?_ ?_ ?_ ?_ ?_ <;> intro h0 h1 <;> simp [actMA2] at h0 h1 <;> omega
    funext k
    revert k
    rw [Fin.forall_fin_two]
    exact key
  pairing_inv := fun w m u => by
    rw [dot2, dot2]
    revert w
    refine forall6 ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [actMA2, actNA2] <;> ring
  ray_equiv := by
    intro w ρ
    funext k
    revert w ρ k
    change ∀ (w ρ : Fin 6) (k : Fin 2), actNA2 w (rayA2 ρ) k = rayA2 (actRayA2 w ρ) k
    decide +kernel

theorem divA2 (m : Fin 2 → Int) :
    divMap fanA2 m (0 : Fin 6) = m 0 ∧ divMap fanA2 m (1 : Fin 6) = m 1 ∧
    divMap fanA2 m (2 : Fin 6) = - m 0 + m 1 ∧ divMap fanA2 m (3 : Fin 6) = - m 0 ∧
    divMap fanA2 m (4 : Fin 6) = - m 1 ∧ divMap fanA2 m (5 : Fin 6) = m 0 - m 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine (dot2 _ _).trans ?_
  · change m 0 * 1 + m 1 * 0 = _
    ring
  · change m 0 * 0 + m 1 * 1 = _
    ring
  · change m 0 * (-1) + m 1 * 1 = _
    ring
  · change m 0 * (-1) + m 1 * 0 = _
    ring
  · change m 0 * 0 + m 1 * (-1) = _
    ring
  · change m 0 * 1 + m 1 * (-1) = _
    ring

def toF (D : Fin 6 → Int) : Fin 4 → Int :=
  ![D 2 + D 0 - D 1, D 3 + D 0, D 4 + D 1, D 5 - D 0 + D 1]

def ofF (v : Fin 4 → Int) : Fin 6 → Int := ![0, 0, v 0, v 1, v 2, v 3]

theorem picA2 : ∃ (toZ4 : PicGroup fanA2 → (Fin 4 → Int)) (ofZ4 : (Fin 4 → Int) → PicGroup fanA2),
          (∀ p, ofZ4 (toZ4 p) = p) ∧ (∀ v, toZ4 (ofZ4 v) = v) := by
  refine ⟨Quot.lift toF ?_, fun v => picProj fanA2 (ofF v), ?_, ?_⟩
  · rintro D E ⟨m, h⟩
    obtain ⟨e0, e1, e2, e3, e4, e5⟩ := divA2 m
    have h0 := (h (0 : Fin 6)).trans e0
    have h1 := (h (1 : Fin 6)).trans e1
    have h2 := (h (2 : Fin 6)).trans e2
    have h3 := (h (3 : Fin 6)).trans e3
    have h4 := (h (4 : Fin 6)).trans e4
    have h5 := (h (5 : Fin 6)).trans e5
    have a0 : D (2 : Fin 6) + D (0 : Fin 6) - D (1 : Fin 6) = E (2 : Fin 6) + E (0 : Fin 6) - E (1 : Fin 6) := by omega
    have a1 : D (3 : Fin 6) + D (0 : Fin 6) = E (3 : Fin 6) + E (0 : Fin 6) := by omega
    have a2 : D (4 : Fin 6) + D (1 : Fin 6) = E (4 : Fin 6) + E (1 : Fin 6) := by omega
    have a3 : D (5 : Fin 6) - D (0 : Fin 6) + D (1 : Fin 6) = E (5 : Fin 6) - E (0 : Fin 6) + E (1 : Fin 6) := by omega
    unfold toF
    rw [a0, a1, a2, a3]
  · intro p
    induction p using Quot.ind with
    | mk D =>
      refine Quot.sound ⟨![D (0 : Fin 6), D (1 : Fin 6)], ?_⟩
      obtain ⟨e0, e1, e2, e3, e4, e5⟩ := divA2 ![D (0 : Fin 6), D (1 : Fin 6)]
      refine forall6 ?_ ?_ ?_ ?_ ?_ ?_
      · refine Eq.trans ?_ e0.symm
        change D (0 : Fin 6) - 0 = D (0 : Fin 6)
        ring
      · refine Eq.trans ?_ e1.symm
        change D (1 : Fin 6) - 0 = D (1 : Fin 6)
        ring
      · refine Eq.trans ?_ e2.symm
        change D (2 : Fin 6) - (D (2 : Fin 6) + D (0 : Fin 6) - D (1 : Fin 6)) = - D (0 : Fin 6) + D (1 : Fin 6)
        ring
      · refine Eq.trans ?_ e3.symm
        change D (3 : Fin 6) - (D (3 : Fin 6) + D (0 : Fin 6)) = - D (0 : Fin 6)
        ring
      · refine Eq.trans ?_ e4.symm
        change D (4 : Fin 6) - (D (4 : Fin 6) + D (1 : Fin 6)) = - D (1 : Fin 6)
        ring
      · refine Eq.trans ?_ e5.symm
        change D (5 : Fin 6) - (D (5 : Fin 6) - D (0 : Fin 6) + D (1 : Fin 6)) = D (0 : Fin 6) - D (1 : Fin 6)
        ring
  · intro v
    change toF (ofF v) = v
    funext k
    fin_cases k <;> simp [toF, ofF]

theorem symA2 : IsCentrallySymmetric fanA2 := by
  refine ⟨fun ρ => (⟨(ρ.1 + 3) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6), ?_, ?_⟩
  · change ∀ ρ : Fin 6, (⟨((ρ.1 + 3) % 6 + 3) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = ρ
    decide +kernel
  · change ∀ (ρ : Fin 6) (k : Fin 2), rayA2 (⟨(ρ.1 + 3) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) k = - rayA2 ρ k
    decide +kernel

end P115013

theorem OMA.solution : type_of% @OMA.S_mo_115013.main := by
  refine ⟨fun F c => P115013.part1 F c, fun F => P115013.part2 F, fun F => P115013.part3 F,
    fun W w ρ j m => P115013.part3w W w ρ j m, P115013.part4a, P115013.weylA2, rfl, rfl, rfl,
    fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    P115013.symA2, by decide +kernel, P115013.picA2⟩
