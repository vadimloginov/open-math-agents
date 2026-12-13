import OMAStatements.S_mo_228427
import Mathlib

-- Problem: mo-228427
-- Upstream: https://mathoverflow.net/questions/228427
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_228427
namespace OMA.Aux_mo_228427

variable {n : ℕ}

lemma sf (f : Fin n → ℤ) : sumFin f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    rw [Fin.sum_univ_succ, sumFin, ih]
    rfl

lemma cs (f : Fin n → ℤ) :
    (∑ i, f i)*(∑ i, f i) ≤ (n : ℤ)*(∑ i, f i*f i) := by
  simpa [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℤ)) f

lemma equations (l : PicardVec n) : IsExceptional l ↔
    (∑ i, l.mult i) = 3*l.deg-1 ∧ (∑ i, l.mult i*l.mult i) = l.deg*l.deg+1 := by
  simp only [IsExceptional, inter, antiCanon, sf, mul_one]
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

lemma degree (hn : n ≤ 8) (l : PicardVec n) (h : IsExceptional l) :
    0 ≤ l.deg ∧ l.deg ≤ 6 := by
  obtain ⟨a,b⟩ := (equations l).mp h
  have c := cs l.mult
  rw [a,b] at c
  have hn' : (n : ℤ) ≤ 8 := by omega
  have e (k : ℤ) : 0 ≤ l.deg*l.deg+1 - (2*k+1)*(3*l.deg-1) + n*(k*(k+1)) := by
    rw [← a, ← b, Finset.mul_sum]
    have t : (n : ℤ)*(k*(k+1)) = ∑ _ : Fin n, k*(k+1) := by simp
    rw [t, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro i _
    by_cases u : l.mult i ≤ k
    · nlinarith
    · have : k+1 ≤ l.mult i := by omega
      nlinarith
  have r : (l.deg+1)*(l.deg-7) ≤ 0 := by
    nlinarith [mul_le_mul_of_nonneg_right hn' (show 0 ≤ l.deg*l.deg+1 by nlinarith)]
  constructor
  · by_contra! hneg
    have : l.deg ≤ -1 := by omega
    nlinarith [e (-1)]
  · by_contra! hpos
    have : 7 ≤ l.deg := by omega
    nlinarith [e 2]
def vals : List ℤ := [-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6]
def ds : List ℤ := [0,1,2,3,4,5,6]

def cnt : ℕ → ℤ → ℤ → ℕ
  | 0, s, q => if s = 0 ∧ q = 0 then 1 else 0
  | n+1, s, q =>
    if s*s ≤ ((n : ℤ)+1)*q then
      (vals.map fun a => cnt n (s-a) (q-a*a)).sum
    else 0

def total (n : ℕ) := (ds.map fun d => cnt n (3*d-1) (d*d+1)).sum

lemma uniqueMap {A B : Type} (xs : List ℤ) (ys : ℤ → List A) (f : ℤ → A → B)
    (hx : xs.Nodup) (hy : ∀ a, (ys a).Nodup)
    (hf : ∀ a b x y, f a x = f b y → a = b ∧ x = y) :
    (xs.flatMap fun a => (ys a).map (f a)).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro a _
    exact (hy a).map fun x y h => (hf a a x y h).2
  · apply List.Pairwise.imp _ hx
    intro a b hab
    apply List.disjoint_left.mpr
    intro z h g
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
    obtain ⟨y, _, he⟩ := List.mem_map.mp g
    exact hab (hf a b x y he.symm).1

def prepend (a : ℤ) (f : Fin n → ℤ) : Fin (n+1) → ℤ := Fin.cons a f

def rows : (n : ℕ) → ℤ → ℤ → List (Fin n → ℤ)
  | 0, s, q => if s = 0 ∧ q = 0 then [fun _ => 0] else []
  | n+1, s, q =>
    if s*s ≤ ((n : ℤ)+1)*q then
      vals.flatMap fun a => (rows n (s-a) (q-a*a)).map (prepend a)
    else []

lemma rowsLen (s q : ℤ) : (rows n s q).length = cnt n s q := by
  induction n generalizing s q with
  | zero => rw [rows,cnt]; split <;> rfl
  | succ n ih =>
    rw [rows,cnt]
    split
    · simp only [List.length_flatMap, List.length_map, ih]
    · rfl

lemma rowsUnique (s q : ℤ) : (rows n s q).Nodup := by
  induction n generalizing s q with
  | zero => rw [rows]; split <;> simp
  | succ n ih =>
    rw [rows]
    split
    · refine uniqueMap vals (fun a => rows n (s-a) (q-a*a)) prepend (by decide)
        (fun _ => ih _ _) ?_
      intro a b x y h
      constructor
      · simpa [prepend] using congrFun h 0
      · funext i
        simpa [prepend] using congrFun h i.succ
    · simp

lemma rowsMem (f : Fin n → ℤ) (s q : ℤ) (hq : q ≤ 37) :
    f ∈ rows n s q ↔ (∑ i, f i) = s ∧ (∑ i, f i*f i) = q := by
  induction n generalizing s q with
  | zero =>
    rw [rows]
    have hf : f = fun _ => 0 := Subsingleton.elim _ _
    split <;> simp [hf] <;> omega
  | succ n ih =>
    rw [rows]
    split
    · rw [List.mem_flatMap, Fin.sum_univ_succ, Fin.sum_univ_succ (fun i => f i*f i)]
      constructor
      · rintro ⟨a, _, ha⟩
        obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha
        obtain ⟨u,v⟩ := (ih g _ _ (by nlinarith)).mp hg
        simp only [prepend, Fin.cons_zero, Fin.cons_succ]
        omega
      · rintro ⟨u,v⟩
        have hp : 0 ≤ ∑ i : Fin n, f i.succ*f i.succ :=
          Finset.sum_nonneg fun i _ => mul_self_nonneg _
        have lo : -6 ≤ f 0 := by
          by_contra! h
          have : f 0 ≤ -7 := by omega
          nlinarith
        have hi : f 0 ≤ 6 := by
          by_contra! h
          have : f 0 ≥ 7 := by omega
          nlinarith
        refine ⟨f 0, by simp [vals]; omega, List.mem_map.mpr
          ⟨fun i => f i.succ, (ih _ _ _ (by nlinarith)).mpr ⟨by omega, by omega⟩, ?_⟩⟩
        exact Fin.cons_self_tail f
    · rename_i h
      simp only [List.not_mem_nil, false_iff]
      rintro ⟨u,v⟩
      have g := cs f
      rw [u,v] at g
      exact h (by simpa using g)

lemma card (n k : ℕ) (hn : n ≤ 8) (hk : total n = k) : HasExceptionalCard n k := by
  refine ⟨ds.flatMap (fun d => (rows n (3*d-1) (d*d+1)).map (PicardVec.mk d)), ?_, ?_, ?_⟩
  · exact uniqueMap ds (fun d => rows n (3*d-1) (d*d+1)) PicardVec.mk
      (by decide) (fun _ => rowsUnique _ _) (fun _ _ _ _ h => by cases h; exact ⟨rfl,rfl⟩)
  · intro l
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨d,hd,h⟩
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
      apply (equations _).mpr
      exact (rowsMem f _ _ (by simp [ds] at hd; rcases hd with h|h|h|h|h|h|h <;> subst d <;> norm_num)).mp hf
    · intro h
      obtain ⟨u,v⟩ := degree hn l h
      exact ⟨l.deg, by simp [ds]; omega, List.mem_map.mpr
        ⟨l.mult, (rowsMem _ _ _ (by nlinarith)).mpr ((equations _).mp h), rfl⟩⟩
  · simp only [List.length_flatMap, List.length_map, rowsLen]
    exact hk

lemma extV {x y : PicardVec n} (a : x.deg = y.deg) (b : ∀ i, x.mult i = y.mult i) :
    x = y := by
  cases x
  cases y
  congr
  exact funext b

lemma sym (x y : PicardVec n) : inter x y = inter y x := by
  simp only [inter, mul_comm]

lemma plus (x y z : PicardVec n) :
    inter (addVec x y) z = inter x z + inter y z := by
  simp only [inter, addVec, sf, add_mul, Finset.sum_add_distrib]
  ring

lemma minus (x y z : PicardVec n) :
    inter (subVec x y) z = inter x z - inter y z := by
  simp only [inter, subVec, sf, sub_mul, Finset.sum_sub_distrib]
  ring

lemma scale (c : ℤ) (x y : PicardVec n) :
    inter (smulVec c x) y = c * inter x y := by
  simp only [inter, smulVec, sf, mul_assoc, mul_sub, Finset.mul_sum]

lemma plusR (x y z : PicardVec n) :
    inter x (addVec y z) = inter x y + inter x z := by
  rw [sym, plus, sym y, sym z]

lemma minusR (x y z : PicardVec n) :
    inter x (subVec y z) = inter x y - inter x z := by
  rw [sym, minus, sym y, sym z]

lemma scaleR (x : PicardVec n) (c : ℤ) (y : PicardVec n) :
    inter x (smulVec c y) = c * inter x y := by
  rw [sym, scale, sym y]

lemma canon (n : ℕ) : inter (antiCanon n) (antiCanon n) = 9 - (n : ℤ) := by
  norm_num [inter, antiCanon, sf]

lemma negDef (hn : n ≤ 8) (v : PicardVec n) (h : inter v (antiCanon n) = 0) :
    inter v v ≤ 0 ∧ (inter v v = 0 ↔ v = zeroVec n) := by
  simp only [inter, antiCanon, sf, mul_one] at h ⊢
  have e : (∑ i, v.mult i) = v.deg*3 := by linarith
  have c := cs v.mult
  rw [e] at c
  have p : ∀ i ∈ Finset.univ, 0 ≤ v.mult i*v.mult i := fun i _ => mul_self_nonneg _
  have g := mul_le_mul_of_nonneg_right (show (n : ℤ) ≤ 8 by omega) (Finset.sum_nonneg p)
  refine ⟨by nlinarith, ⟨?_, ?_⟩⟩
  · intro t
    have d : v.deg = 0 := by nlinarith
    rw [d] at t
    have z := (Finset.sum_eq_zero_iff_of_nonneg p).mp (by linarith)
    apply extV d
    intro i
    simpa [zeroVec] using z i (Finset.mem_univ _)
  · rintro rfl
    simp [zeroVec]

lemma projection (hn : n ≤ 8) (l : PicardVec n) (hl : IsExceptional l) :
    inter (projKPerp n l) (antiCanon n) = 0 ∧
    inter (projKPerp n l) (projKPerp n l) = -((9 - (n : ℤ)) * (10 - (n : ℤ))) ∧
    (∀ a : PicardVec n, IsRoot a →
      (9 - (n : ℤ)) * (inter l a * inter l a) ≤ 2 * (10 - (n : ℤ))) := by
  have u : inter (projKPerp n l) (antiCanon n) = 0 := by
    simp only [projKPerp, minus, scale, canon]
    ring
  have v : inter (projKPerp n l) (projKPerp n l) = -((9 - (n : ℤ)) * (10 - (n : ℤ))) := by
    simp only [projKPerp, minus, scale, minusR, scaleR, canon, sym (antiCanon n) l,
      hl.1, hl.2]
    ring
  refine ⟨u,v,?_⟩
  intro a ha
  let p := projKPerp n l
  have w : inter p a = (9 - (n : ℤ))*inter l a := by
    simp [p, projKPerp, minus, scale, sym (antiCanon n) a, ha.1]
  have g := (negDef hn (addVec (smulVec 2 p) (smulVec (inter p a) a))
    (by simp [plus, scale, ha.1, show inter p (antiCanon n) = 0 from u])).1
  change inter p p = _ at v
  simp only [plus, scale, plusR, scaleR, sym a p, v, w, ha.2] at g
  apply le_of_mul_le_mul_left _ (show (0 : ℤ) < 2*(9-n) by omega)
  linarith

end OMA.Aux_mo_228427

open OMA.Aux_mo_228427

theorem OMA.solution : type_of% @OMA.S_mo_228427.main := by
  refine ⟨fun _ => negDef, ?_, fun _ => projection, ?_, ?_, fun _ => degree, ?_⟩
  · intro n a ha
    have iso (x y : PicardVec n) :
        inter (weylRefl a x) (weylRefl a y) = inter x y := by
      simp only [weylRefl, plus, scale, plusR, scaleR, sym a y, ha.2]
      ring
    have fix : weylRefl a (antiCanon n) = antiCanon n := by
      apply extV <;> simp [weylRefl, addVec, smulVec, sym (antiCanon n) a, ha.1]
    have keep (x : PicardVec n) := iso x (antiCanon n)
    simp only [fix] at keep
    refine ⟨?_, iso, fix, fun x h => ⟨(keep x).trans h.1, (iso x x).trans h.2⟩,
      fun x h => ⟨(keep x).trans h.1, (iso x x).trans h.2⟩⟩
    intro x
    have r : inter (weylRefl a x) a = -inter x a := by
      rw [weylRefl, plus, scale, ha.2]
      ring
    rw [weylRefl, r]
    apply extV
    · simp [weylRefl, addVec, smulVec]
    · intro i
      simp [weylRefl, addVec, smulVec]
  · intro n hn l a hl ha
    have h := (projection (by omega) l hl).2.2 a ha
    have t : inter l a * inter l a < 4 := by
      by_contra! h4
      have g := mul_le_mul_of_nonneg_left h4 (show (0 : ℤ) ≤ 9-n by omega)
      linarith
    constructor <;> by_contra! g
    · have : inter l a ≤ -2 := by omega
      nlinarith
    · have : 2 ≤ inter l a := by omega
      nlinarith
  · have z : ¬ IsRoot (zeroVec 8) := by norm_num [IsRoot, inter, zeroVec, sf]
    have f (l : PicardVec 8) (hl : IsExceptional l) : IsRoot (subVec l (antiCanon 8)) := by
      norm_num [IsRoot, minus, minusR, sym (antiCanon 8) l, hl.1, hl.2, canon]
    refine ⟨?_, ?_, z, ?_⟩
    · intro l hl
      refine ⟨f l hl, ?_, by norm_num [minusR, hl.1, hl.2]⟩
      apply extV <;> simp [addVec, subVec]
    · intro a ha
      constructor
      · norm_num [IsExceptional, plus, plusR, sym (antiCanon 8) a, ha.1, ha.2, canon]
      · apply extV <;> simp [addVec, subVec]
    · intro l hl he
      exact z (he ▸ f l hl)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply card <;> decide +kernel
