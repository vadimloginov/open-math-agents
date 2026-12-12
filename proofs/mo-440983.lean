import OMAStatements.S_mo_440983
import Mathlib

-- Problem: mo-440983
-- Upstream: https://mathoverflow.net/questions/440983
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_440983
namespace OMA.Aux_mo_440983

abbrev F := ZMod 2
variable {g : ℕ}
def a (k : Fin g) : Fin (2*g) := ⟨2*k.val, by omega⟩
def b (k : Fin g) : Fin (2*g) := ⟨2*k.val+1, by omega⟩

lemma cover (i : Fin (2*g)) : ∃ k : Fin g, i = a k ∨ i = b k := by
  refine ⟨⟨i.val/2, by omega⟩, ?_⟩
  simp only [a,b,Fin.ext_iff]
  omega

def pairs (g : ℕ) : (Fin (2*g) → F) ≃ (Fin g → F × F) where
  toFun x k := (x (a k), x (b k))
  invFun y i := if i.val % 2 = 0 then (y ⟨i.val/2, by omega⟩).1
    else (y ⟨i.val/2, by omega⟩).2
  left_inv x := by
    funext i
    dsimp only
    split <;> congr 1 <;> apply Fin.ext <;> simp only [a,b] <;> omega
  right_inv y := by
    funext k
    have d : (⟨(2*k.val+1)/2, by omega⟩ : Fin g) = k := Fin.ext (by dsimp; omega)
    simp [a,b,d,Nat.add_mod]

def term (r s : F) (p : F × F) := r*p.1+s*p.2+p.1*p.2

variable {q : (Fin (2*g) → F) → F}
def model (q : (Fin (2*g) → F) → F) (x : Fin (2*g) → F) :=
  ∑ k : Fin g, term (q (stdVec2 (a k))) (q (stdVec2 (b k))) (x (a k), x (b k))

lemma basis (q : (Fin (2*g) → F) → F) (i : Fin (2*g)) :
    model q (stdVec2 i) = q (stdVec2 i) := by
  obtain ⟨k,h⟩ := cover i
  have aa (j : Fin g) : a j = a k ↔ j = k := by simp [a,Fin.ext_iff]
  have bb (j : Fin g) : b j = b k ↔ j = k := by simp [b,Fin.ext_iff]
  have ab (j : Fin g) : a j ≠ b k := by intro he; have ht := congrArg Fin.val he; simp only [a,b] at ht; omega
  have ba (j : Fin g) : b j ≠ a k := by intro he; have ht := congrArg Fin.val he; simp only [a,b] at ht; omega
  rcases h with rfl|rfl <;> simp [model,term,stdVec2,aa,bb,ab,ba]

lemma formula (hq : IsQuadRefinement g q) (x : Fin (2*g) → F) : q x = model q x := by
  let L : (Fin (2*g) → F) →+ F := {
    toFun := fun u => q u - model q u
    map_zero' := by simp [hq.1,model,term]
    map_add' := by
      intro u v
      have m : model q (u+v) = model q u + model q v + sympForm2 g u v := by
        unfold model sympForm2
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        simp only [term, Pi.add_apply,a,b]
        ring
      rw [m, show q (u+v) = _ from hq.2 u v]
      abel }
  suffices L x = 0 from sub_eq_zero.mp this
  have ex : x = ∑ i, x i • stdVec2 i := by
    ext j
    simp [Finset.sum_apply,stdVec2]
  rw [ex,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  have dich : ∀ z : F, z = 0 ∨ z = 1 := by decide
  rcases dich (x i) with h|h
  · simp [h]
  · rw [h,one_smul]
    exact sub_eq_zero.mpr (basis q i).symm

def sign (x : F) := (-1 : ℤ)^x.val
lemma signs {ι : Type} (s : Finset ι) (f : ι → F) :
    sign (∑ i ∈ s, f i) = ∏ i ∈ s, sign (f i) := by
  classical
  have add : ∀ x y, sign (x+y) = sign x * sign y := by decide
  induction s using Finset.induction_on with
  | empty => simp [sign]
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,add,ih]

lemma brown (hq : IsQuadRefinement g q) :
    brownSum g q = sign (arfInv g q) * 2^g := by
  have small : ∀ r s : F, (∑ p : F × F, sign (term r s p)) = sign (r*s)*2 := by
    decide
  let f := fun (k : Fin g) (p : F × F) => sign (term (q (stdVec2 (a k))) (q (stdVec2 (b k))) p)
  calc
    _ = ∑ y : Fin g → F × F, ∏ k, f k (y k) := by
      apply Fintype.sum_equiv (pairs g)
      intro x
      change sign (q x) = _
      rw [formula hq, model, signs]
      rfl
    _ = _ := by
      rw [← Fintype.prod_sum f]
      simp only [f,small,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
        Fintype.card_fin,arfInv,signs]
      rfl

variable {n : ℕ} {A B : Fin n → Fin n → ℤ}

lemma inverse (h : ∀ i j, (∑ k, A i k * B k j) = if i = j then 1 else 0)
    (x : Fin n → ℤ) : matVec A (matVec B x) = x := by
  funext i
  simp only [matVec,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul,h]

lemma column (h : ∀ i j, (∑ k, A i k * B k j) = if i = j then 1 else 0)
    (x : Fin n → ℤ) (j : Fin n) : bilForm A x (fun k => B k j) = x j := by
  unfold bilForm
  simp_rw [mul_right_comm _ (x _) (B _ j), ← Finset.sum_mul,h]
  simp

lemma expansion (hs : IsSymMat A) (w v : Fin n → ℤ) (c : ℤ) :
    quadForm A (fun i => w i + c*v i) - quadForm A w =
      2*c*bilForm A w v + c^2*quadForm A v := by
  have swap : bilForm A v w = bilForm A w v := by
    unfold bilForm
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hs j i]
    ring
  rw [show 2*c*bilForm A w v = c*bilForm A w v + c*bilForm A v w by rw [swap]; ring]
  unfold quadForm bilForm
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma shift (hs : IsSymMat A) {w : Fin n → ℤ} (hw : IsCharacteristic A w)
    (v : Fin n → ℤ) :
    8 ∣ quadForm A (fun i => w i + 2*v i) - quadForm A w := by
  rw [expansion hs]
  have := hw v
  omega

lemma diag (ε w x : Fin n → ℤ) :
    bilForm (diagForm ε) w x = ∑ i, ε i * w i * x i := by
  simp [bilForm,diagForm]

lemma oddSq (z : ℤ) (h : 2 ∣ z - 1) : 8 ∣ 1 - z*z := by
  obtain ⟨k,hk⟩ := h
  have : z = 2*k+1 := by omega
  rw [this]
  rcases Int.even_or_odd k with ⟨l,hl⟩|⟨l,hl⟩
  · rw [hl]
    exact ⟨-2*l^2-l, by ring⟩
  · rw [hl]
    exact ⟨-2*l^2-3*l-1, by ring⟩

end OMA.Aux_mo_440983
open OMA.Aux_mo_440983

theorem OMA.solution : type_of% @OMA.S_mo_440983.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro g q hq
    refine ⟨brown hq, ?_⟩
    intro T U hl hr hz ha hs
    have ht : IsQuadRefinement g (fun x => q (T x)) := by
      refine ⟨by simp only [hz,hq.1], ?_⟩
      intro u v
      simp only [ha,hq.2,hs]
    have eq : brownSum g (fun x => q (T x)) = brownSum g q :=
      Equiv.sum_comp (⟨T,U,hl,hr⟩ : _ ≃ _) (fun x => (-1 : ℤ)^(q x).val)
    rw [brown ht,brown hq] at eq
    have inj : ∀ x y : F, sign x = sign y → x = y := by decide
    exact inj _ _ (mul_right_cancel₀ (by positivity : (2 : ℤ)^g ≠ 0) eq)
  · intro n A hs hu w z hw hz
    obtain ⟨B,hB,_⟩ := hu
    have even (i : Fin n) : 2 ∣ w i - z i := by
      have h := hw (fun k => B k i)
      have d := hz (fun k => B k i)
      rw [column hB] at h d
      omega
    refine ⟨even, ?_⟩
    choose v hv using even
    have e : w = fun i => z i + 2*v i := by
      funext i
      have := hv i
      omega
    rw [e]
    exact shift hs hz v
  · intro n ε he w hw
    rw [quadForm,diag,← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    have h := hw (fun j => if j = i then 1 else 0)
    simp [quadForm,diag] at h
    have ho : 2 ∣ w i - 1 := by
      rcases he i with hi|hi <;> rw [hi] at h <;> omega
    rw [show ε i - ε i * w i * w i = ε i * (1-w i*w i) by ring]
    exact dvd_mul_of_dvd_right (oddSq _ ho) _
  · intro w hw
    have h := hw ![1,0]
    have d := hw ![0,1]
    simp [quadForm,bilForm,hypForm,Fin.sum_univ_two] at h d ⊢
    obtain ⟨x,hx⟩ := h
    obtain ⟨y,hy⟩ := d
    rw [hx,hy]
    exact ⟨x*y, by ring⟩
  · intro n A C P B σ hs hi hp w
    have e (x) : quadForm C (matVec P x) = quadForm A x := hp x x
    refine ⟨⟨?_,?_⟩,e w,by rw [e],?_⟩
    · intro hw x
      rw [← inverse hi x,hp,e]
      exact hw _
    · intro hw x
      have h := hw (matVec P x)
      rw [hp,e] at h
      exact h
    · intro hw v
      refine ⟨shift hs hw v,?_⟩
      have h := expansion hs w v 8
      let k := bilForm A w v + 4*quadForm A v
      have d : σ - quadForm A (fun i => w i + 8*v i) =
          σ - quadForm A w - (2*k)*8 := by
        dsimp [k]
        linarith
      unfold fkArf
      rw [d,Int.sub_mul_ediv_right _ _ (by decide)]
      push_cast
      have two : (2 : ZMod 2) = 0 := by decide
      rw [two,zero_mul,sub_zero]
