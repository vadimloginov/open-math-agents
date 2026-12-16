import OMAStatements.S_mo_223580
import Mathlib

-- Problem: mo-223580
-- Upstream: https://mathoverflow.net/questions/223580
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_223580
open OMA.S_mo_223580
variable {G H : GroupData}

def δ (G : GroupData) (f : G.carrier → Int) (a b : G.carrier) :=
  f b - f (G.mul a b) + f a

lemma adj (f : G.carrier → Int) (z : BarChain2 G) :
    evalChain1 G f (barD2 G z) = evalChain2 G (δ G f) z := by
  induction z with
  | nil => rfl
  | cons t z ih =>
    obtain ⟨k,a,b⟩ := t
    simp only [barD2, evalChain1, evalChain2, ih, δ]
    ring

lemma van {c : G.carrier → G.carrier → Int} (hc : IsCocycle2 G c)
    (w : BarChain3 G) : evalChain2 G c (barD3 G w) = 0 := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    obtain ⟨k,a,b,d⟩ := t
    simp only [barD3, evalChain2, ih]
    linear_combination k * hc a b d

lemma bd {c z} (hc : IsCocycle2 G c) (hz : IsBarBoundary2 G z) :
    evalChain2 G c z = 0 := by
  obtain ⟨w,h⟩ := hz
  exact (h c).trans (van hc w)

lemma cb {c z} (hc : IsCoboundary2 G c) (hz : IsBarCycle2 G z) :
    evalChain2 G c z = 0 := by
  obtain ⟨f,h⟩ := hc
  have he : c = δ G f := funext fun a => funext (h a)
  rw [he, ← adj]
  exact hz f

lemma natEval (φ : GroupHom G H) (c) (z : BarChain2 G) :
    evalChain2 G (pullbackCocycle2 φ c) z = evalChain2 H c (pushChain2 φ z) := by
  induction z with
  | nil => rfl
  | cons t z ih =>
    obtain ⟨k,a,b⟩ := t
    rw [evalChain2, ih]
    rfl

lemma surfAux (G : GroupData) (f : G.carrier → Int) (x : G.carrier) (ps) :
    evalChain2 G (δ G f) (surfaceBarChainAux G x ps) =
      f x - f (commProdAux G x ps) := by
  induction ps generalizing x with
  | nil => simp [surfaceBarChainAux, evalChain2, commProdAux]
  | cons t ps ih =>
    obtain ⟨a,b⟩ := t
    simp only [surfaceBarChainAux, commProdAux, commBarChain, List.cons_append,
      List.nil_append, evalChain2, ih]
    simp only [δ, groupComm, G.mul_inv, G.one_mul]
    ring

lemma surf (G : GroupData) (ps) (h : commProdAux G G.one ps = G.one) :
    IsBarCycle2 G (surfaceBarCycle G ps) := by
  intro f
  rw [adj, surfaceBarCycle, surfAux, h, sub_self]

lemma tor (G : GroupData) (a b) (h : G.mul a b = G.mul b a) :
    IsBarCycle2 G (torusBarCycle G a b) := by
  intro f
  simp only [torusBarCycle, barD2, evalChain1, h]
  ring

lemma scale (c) (m : Int) (z : BarChain2 G) :
    evalChain2 G c (scaleChain2 m z) = m * evalChain2 G c z := by
  induction z with
  | nil => simp [scaleChain2, evalChain2]
  | cons t z ih =>
    obtain ⟨k,a,b⟩ := t
    unfold scaleChain2 at *
    rw [List.map_cons, evalChain2, evalChain2, ih]
    ring

lemma plus (c) (z w : BarChain2 G) :
    evalChain2 G c (addChain2 z w) = evalChain2 G c z + evalChain2 G c w := by
  unfold addChain2
  induction z with
  | nil => simp [evalChain2]
  | cons t z ih =>
    obtain ⟨k,a,b⟩ := t
    rw [List.cons_append, evalChain2, evalChain2, ih, add_assoc]

lemma lin (e s : G.carrier → G.carrier → Int) (m n : Int) (z : BarChain2 G) :
    evalChain2 G (fun x y => m * e x y + n * s x y) z =
    m * evalChain2 G e z + n * evalChain2 G s z := by
  induction z with
  | nil => simp [evalChain2]
  | cons t z ih =>
    obtain ⟨k,a,b⟩ := t
    simp only [evalChain2, ih]
    ring

lemma comb {z w : BarChain2 G} (hz : IsBarCycle2 G z) (hw : IsBarCycle2 G w)
    (m n : Int) : IsBarCycle2 G (addChain2 (scaleChain2 m z) (scaleChain2 n w)) := by
  intro f
  rw [adj, plus, scale, scale, ← adj, ← adj, hz f, hw f]
  ring

lemma independent (a b c d m n : Int) (h : a*d-b*c ≠ 0)
    (u : m*a+n*b = 0) (v : m*c+n*d = 0) : m = 0 ∧ n = 0 := by
  constructor
  · apply (mul_eq_zero.mp (show m*(a*d-b*c) = 0 by linear_combination d*u-b*v)).resolve_right h
  · apply (mul_eq_zero.mp (show n*(a*d-b*c) = 0 by linear_combination a*v-c*u)).resolve_right h

lemma twice (x : Int) : 2 * (x*(x-1)/2) = x*(x-1) := by
  have h : 2 ∣ x*(x-1) := by
    rcases show 2 ∣ x ∨ 2 ∣ x-1 by omega with h|h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right h _
  exact Int.mul_ediv_cancel' h

lemma euler : IsCocycle2 modelGammaGroup modelEulerCocycle := by
  intro a b d
  change ModelGamma at a b d
  simp only [modelEulerCocycle, heisEulerCocycle, modelGammaGroup, modelGammaMul, heis3Mul]
  apply (mul_eq_zero.mp (show (2 : Int) * _ = 0 from ?_)).resolve_left (by decide)
  linear_combination d.fiber.y * twice b.fiber.x -
    d.fiber.y * twice (a.fiber.x + b.fiber.x) + d.fiber.y * twice a.fiber.x

end OMA.Aux_mo_223580
open OMA.S_mo_223580 OMA.Aux_mo_223580

theorem OMA.solution : type_of% @OMA.S_mo_223580.main := by
  refine ⟨?_, ?_, fun G => ⟨surf G, tor G⟩, ?_, ?_, ?_⟩
  · intro G
    refine ⟨?_, fun _ _ => bd, fun _ _ => cb⟩
    intro w f
    rw [adj]
    apply van
    intro a b d
    simp only [δ, G.mul_assoc]
    ring
  · intro G H φ
    refine ⟨?_, ?_, natEval φ⟩
    · intro z hz f
      rw [adj, ← natEval]
      apply cb _ hz
      refine ⟨fun x => f (φ.toFun x), ?_⟩
      intro a b
      simp only [pullbackCocycle2, δ, φ.map_mul]
    · intro c hc a b d
      simp only [pullbackCocycle2, φ.map_mul]
      exact hc _ _ _
  · intro F G S ι ρ s z h hz
    rw [← natEval]
    apply cb _ hz
    refine ⟨fun _ => s S.one S.one, ?_⟩
    intro a b
    simp [pullbackCocycle2, h]
  · intro G e s z w he hs hz hw a b c d det
    constructor
    · intro h
      constructor
      · intro m n hb
        apply independent a b c d m n h
        · simpa only [plus, scale] using bd he hb
        · simpa only [plus, scale] using bd hs hb
      · intro m n hb
        apply independent a c b d m n (by rw [mul_comm c b]; exact h)
        · simpa only [lin] using cb hb hz
        · simpa only [lin] using cb hb hw
    · intro h
      have hh : det * det = 1 := by rcases h with h|h <;> rw [h] <;> norm_num
      refine ⟨_, _, comb hz hw (det*d) (-(det*c)), comb hz hw (-(det*b)) (det*a), ?_, ?_, ?_, ?_⟩
      all_goals rw [plus, scale, scale]
      all_goals unfold det a b c d at hh ⊢
      · linear_combination hh
      · ring
      · ring
      · linear_combination hh
  · have hf := surf modelGammaGroup modelFiberSurfacePairs (by rfl)
    have ht := tor modelGammaGroup modelBaseGenA modelBaseGenB (by rfl)
    refine ⟨⟨⟨⟨1,0,0⟩,0,0⟩, ⟨⟨0,1,0⟩,0,0⟩, ?_⟩, fun _ => rfl, euler, ?_, ?_, ?_⟩
    · intro h
      have := congrArg (fun x : ModelGamma => x.fiber.z) h
      exact absurd (show (1 : Int) = 0 from this) (by decide)
    · intro a b d
      simp only [baseMeyerCocycle, z2Group]
      ring
    · intro p q r s
      refine ⟨?_, ?_, rfl⟩
      · intro h
        exact absurd (show (2 : Int) = 0 from congrArg (fun x : ModelGamma => x.fiber.z) h) (by decide)
      · intro h
        exact absurd (show (-2 : Int) = 0 from congrArg (fun x : ModelGamma => x.fiber.z) h) (by decide)
    · intro z w s
      refine ⟨hf, ht, ?_, ?_, ?_, ?_, _, _, comb hf ht (-1) 0, ht, ?_, ?_, ?_, ?_⟩
      all_goals rfl
