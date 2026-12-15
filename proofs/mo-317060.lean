import OMAStatements.S_mo_317060
import Mathlib

-- Problem: mo-317060
-- Upstream: https://mathoverflow.net/questions/317060
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_317060
namespace OMA.Aux_mo_317060

def E : CubicElem := ⟨1,0,0⟩
def W : CubicElem := ⟨0,1,0⟩
def T : CubicElem := ⟨0,0,1⟩

def B (a b c d : ℤ) (x y : CubicElem) := cubicTr a b c d (cubicMul a b c d x y)

lemma comm (a b c d : ℤ) (x y : CubicElem) :
    cubicMul a b c d x y = cubicMul a b c d y x := by
  unfold cubicMul
  congr 1 <;> ring

def D (f : CubicElem → CubicElem → ℤ) (x y z v : CubicElem) :=
  det3 (f E E) (f E z) (f E v) (f x E) (f x z) (f x v) (f y E) (f y z) (f y v)

lemma swap (a b c d : ℤ) (x y z v : CubicElem) :
    D (B a b c d) x y z v = D (B a b c d) z v x y := by
  have h (s t : CubicElem) : B a b c d s t = B a b c d t s :=
    congrArg (cubicTr a b c d) (comm a b c d s t)
  unfold D det3
  rw [h E z, h E v, h x E, h x z, h x v, h y E, h y z, h y v]
  ring

lemma lin (a b c d : ℤ) (x y : CubicElem) :
    B a b c d x y = x.c0 * B a b c d E y + x.c1 * B a b c d W y +
      x.c2 * B a b c d T y := by
  simp [B, E, W, T, cubicTr, cubicMul]
  ring

lemma rows (a b c d : ℤ) (x y z v : CubicElem) :
    D (B a b c d) x y z v =
      (x.c1 * y.c2 - x.c2 * y.c1) * D (B a b c d) W T z v := by
  unfold D det3
  rw [lin a b c d x E, lin a b c d x z, lin a b c d x v,
      lin a b c d y E, lin a b c d y z, lin a b c d y v]
  ring

lemma idx (a b c d u x y : ℤ) :
    cubicElemDisc a b c d ⟨u,x,y⟩ =
      cubicIndex a b c d x y * cubicIndex a b c d x y * cubicDisc a b c d := by
  let s : CubicElem := ⟨u,x,y⟩
  let t := cubicMul a b c d s s
  change D (B a b c d) s t s t = _ * D (B a b c d) W T W T
  have h : s.c1 * t.c2 - s.c2 * t.c1 = -cubicIndex a b c d x y := by
    dsimp [s,t,cubicMul,cubicIndex]
    ring
  rw [rows, swap, rows, h]
  ring

lemma disc (a b c d : ℤ) : cubicDisc a b c d =
        b * b * c * c - 4 * a * c * c * c - 4 * b * b * b * d
        - 27 * a * a * d * d + 18 * a * b * c * d := by
  simp [cubicDisc, det3, cubicTr, cubicMul]
  ring

lemma sf (n : ℤ) (hp : Nat.Prime n.natAbs) (m : ℤ) (h : m*m ∣ n) :
    m = 1 ∨ m = -1 := by
  have hd := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_mul] at hd
  have hu := (Nat.prime_iff.mp hp).squarefree _ hd
  exact Int.natAbs_eq_iff.mp (Nat.isUnit_iff.mp hu)

lemma sq (z : ℤ) (hz : z ≠ 0) : 1 ≤ z*z := by
  have : 0 < z*z := mul_self_pos.mpr hz
  omega

lemma coeff (a b c d p : ℤ) (h : ∀ x y, p ∣ cubicIndex a b c d x y) :
    p ∣ a ∧ p ∣ d ∧ p ∣ b+c ∧ p ∣ b-c := by
  have ha : p ∣ a := by simpa [cubicIndex] using h 1 0
  have hd : p ∣ d := by simpa [cubicIndex] using h 0 1
  refine ⟨ha, hd, ?_, ?_⟩
  · convert dvd_sub (dvd_sub (h 1 1) ha) hd using 1 <;> try rfl
    unfold cubicIndex
    ring
  · convert dvd_add (dvd_add (h (-1) 1) ha) (dvd_neg.mpr hd) using 1 <;> try rfl
    unfold cubicIndex
    ring

lemma parity (a b c d : ℤ) (ha : 2 ∣ a) (hd : 2 ∣ d) (hc : 2 ∣ b+c)
    (x y : ℤ) : 2 ∣ cubicIndex a b c d x y := by
  have evenSq (z : ℤ) : 2 ∣ z*z-z := by
    rcases Int.emod_two_eq_zero_or_one z with h | h
    · exact ⟨z/2 * (z-1), by
        have e : z = 2*(z/2) := by omega
        linear_combination (z-1)*e⟩
    · exact ⟨z/2 * z, by
        have e : z = 2*(z/2)+1 := by omega
        linear_combination z*e⟩
  convert dvd_add (dvd_add (dvd_mul_of_dvd_left ha (x^3)) (dvd_mul_of_dvd_left hd (y^3)))
    (dvd_add (dvd_mul_of_dvd_left hc (x*y))
      (dvd_add (dvd_mul_of_dvd_left (evenSq x) (b*y))
        (dvd_mul_of_dvd_left (evenSq y) (c*x)))) using 1 <;> try rfl
  unfold cubicIndex
  ring

lemma bound (a b c d : ℤ) (ha : 2 ∣ a) (hd : 2 ∣ d) (hc : 2 ∣ b+c)
    (x y : ℤ) (h : cubicIndex a b c d x y ≠ 0) :
    4 ≤ cubicIndex a b c d x y * cubicIndex a b c d x y := by
  obtain ⟨k,hk⟩ := parity a b c d ha hd hc x y
  rw [hk] at h ⊢
  have hh := sq k (by omega)
  nlinarith

end OMA.Aux_mo_317060

open OMA.Aux_mo_317060

theorem OMA.solution : type_of% @OMA.S_mo_317060.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t n
    refine ⟨?_, ?_, sq, rfl⟩
    · simp [quadDisc, det2, quadTr, quadMul]
      ring
    · intro u y
      simp [quadElemDisc, quadDisc, det2, quadTr, quadMul]
      ring
  · intro N
    induction N with
    | zero => intros; rfl
    | succ n ih =>
      intro f h
      rw [sumFin, ih _ (fun i => h i.castSucc), h, Nat.cast_succ]
  · intro a b c d
    refine ⟨OMA.Aux_mo_317060.comm a b c d, ?_, ?_, ?_, disc a b c d, idx a b c d⟩
    · intro x y z
      dsimp [cubicMul]
      congr 1 <;> ring
    · intro x
      simp [cubicMul]
    · intro x y z
      dsimp [cubicMul, cubicAdd]
      congr 1 <;> ring
  · intro a b c d
    refine ⟨⟨?_, fun ⟨ha,hd,hc⟩ => parity a b c d ha hd hc⟩, bound a b c d, ?_⟩
    · intro h
      obtain ⟨ha,hd,hc,_⟩ := coeff a b c d 2 h
      exact ⟨ha,hd,hc⟩
    · intro p hp h
      obtain ⟨ha,hd,hs,ht⟩ := coeff a b c d p h
      refine ⟨ha, hp b ?_, hp c ?_, hd⟩
      · convert dvd_add hs ht using 1 <;> try rfl
        ring
      · convert dvd_sub hs ht using 1 <;> try rfl
        ring
  · rw [disc]
    norm_num
    refine ⟨sf 23 (by norm_num), fun x y => sq _, 1, 0, ?_⟩
    norm_num [cubicIndex]
  · rw [disc]
    norm_num
    refine ⟨sf 503 (by norm_num), bound 2 1 (-1) 2 (by decide) (by decide)
      (by decide), 1, 0, ?_⟩
    norm_num [cubicIndex]
  · intro N
    induction N with
    | zero => intros; norm_num [sumFin]
    | succ n ih =>
      intro f g h k
      have hi := ih (fun i => f i.castSucc) (fun i => g i.castSucc)
        (fun i => h _) (fun i => k _)
      rw [sumFin, sumFin, Nat.cast_succ]
      split
      · next he => have := k _ he; omega
      · have := h ⟨n, Nat.lt_succ_self n⟩
        omega
