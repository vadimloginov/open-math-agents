import OMAStatements.S_mo_296423
import Mathlib

-- Problem: mo-296423
-- Upstream: https://mathoverflow.net/questions/296423
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_296423
namespace OMA.Aux_mo_296423

variable {S : Type*} [CommRing S] {r : ℕ} (G : StdGradedRing S r)

lemma expand (t : ℕ) :
    ∃ (l : ℕ) (b : Fin l → S), (∀ i, G.homog t (b i)) ∧
      ∀ (d : ℕ) (s : S), G.homog ((d : ℤ) + t) s →
        ∃ c : Fin l → S, (∀ i, G.homog d (c i)) ∧ s = ∑ i, c i * b i := by
  induction t with
  | zero =>
    refine ⟨1, fun _ => 1, fun _ => by simpa using G.homog_one, ?_⟩
    intro d s hs
    exact ⟨fun _ => s, fun _ => by simpa using hs, by simp⟩
  | succ t ih =>
    obtain ⟨l,b,hb,H⟩ := ih
    let e := Fintype.equivFin (Fin (r+1) × Fin l)
    refine ⟨_, fun i => b (e.symm i).2 * G.gen (e.symm i).1, ?_, ?_⟩
    · intro i
      rw [Nat.cast_succ]
      exact G.homog_mul (hb _) (G.gen_deg _)
    intro d s hs
    obtain ⟨a,ha,hs'⟩ := G.gen_deg1 (d+t) s (by simpa [add_assoc] using hs)
    choose c hc he using fun j => H d (a j) (by simpa using ha j)
    refine ⟨fun i => c (e.symm i).1 (e.symm i).2, fun _ => hc _ _, ?_⟩
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, hs']
    simp only [Equiv.symm_apply_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [he j, Finset.sum_mul]
    simp only [mul_assoc]

lemma strict (M : GradedModule G) (h : IsFinGen M) :
    ∃ (k : ℕ) (n : Fin k → ℤ) (f : GradedHom (twistDirectSum G n) M),
      IsGradedSurj f := by
  let _ := M.addCommGroup
  obtain ⟨k,d,b,hb,H⟩ := h
  let f : GradedHom (twistDirectSum G (fun i => -d i)) M :=
    { toFun := fun x => ∑ i, M.smul (x i) (b i)
      map_add := by
        intro x y
        change (∑ i, M.smul (x i + y i) (b i)) = _ + _
        simp only [M.add_smul]
        exact Finset.sum_add_distrib
      map_smul := by
        intro a x
        let F : M.carrier →+ M.carrier := AddMonoidHom.mk' (M.smul a) (M.smul_add a)
        change (∑ i, M.smul (a * x i) (b i)) = F (∑ i, M.smul (x i) (b i))
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => M.mul_smul _ _ _
      map_homog := by
        intro z x hx
        apply Finset.sum_induction _ (M.homog z) (fun _ _ => M.homog_add) (M.homog_zero z)
        intro i _
        simpa using M.homog_smul (hx i) (hb i) }
  refine ⟨k, _, f, ?_⟩
  intro z m hm
  obtain ⟨c,hc,he⟩ := H z m hm
  exact ⟨c, fun i => by simpa [sub_eq_add_neg] using hc i, he.symm⟩

lemma localize {P M : GradedModule G} (f : GradedHom P M) (h : IsEventuallySurj f) :
    IsProjSurj f := by
  obtain ⟨z,H⟩ := h
  intro j d m hm
  have hp (e : ℕ) : G.homog e (G.gen j ^ e) := by
    induction e with
    | zero => simpa using G.homog_one
    | succ e ih =>
      rw [pow_succ, Nat.cast_succ]
      exact G.homog_mul ih (G.gen_deg j)
  refine ⟨(z-d).toNat, H _ (by omega) _ ?_⟩
  rw [add_comm]
  exact M.homog_smul (hp _) hm

lemma uniform {k : ℕ} (n : Fin k → ℤ) (N : ℤ) (hn : ∀ i, N ≤ n i) :
    ∃ (K : ℕ) (g : GradedHom (twistDirectSum G (fun _ : Fin K => N)) (twistDirectSum G n)),
      IsEventuallySurj g ∧ IsProjSurj g := by
  choose l b hb H using fun i => expand G (n i - N).toNat
  let e := Fintype.equivFin (Σ i, Fin (l i))
  let g : GradedHom (twistDirectSum G (fun _ : Fin (Fintype.card (Σ i, Fin (l i))) => N))
      (twistDirectSum G n) :=
    { toFun := fun x i => ∑ j, x (e ⟨i,j⟩) * b i j
      map_add := by
        intro x y
        funext i
        change (∑ j, (x (e ⟨i,j⟩) + y (e ⟨i,j⟩)) * b i j) = _ + _
        simp only [add_mul, Finset.sum_add_distrib]
      map_smul := by
        intro a x
        funext i
        change (∑ j, a * x (e ⟨i,j⟩) * b i j) = a * ∑ j, x (e ⟨i,j⟩) * b i j
        simp only [Finset.mul_sum, mul_assoc]
      map_homog := by
        intro d x hx i
        apply Finset.sum_induction _ (G.homog (d+n i)) (fun _ _ => G.homog_add) (G.homog_zero _)
        intro j _
        have hi := hn i
        have h : G.homog (d+N) (x (e ⟨i,j⟩)) := hx _
        convert G.homog_mul h (hb i j) using 1
        omega }
  suffices h : IsEventuallySurj g from ⟨_, g, h, localize G g h⟩
  refine ⟨-N, ?_⟩
  intro d hd m hm
  choose c hc he using fun i => H i (d+N).toNat (m i) (by
    have hi := hn i
    convert hm i using 1
    omega)
  refine ⟨fun a => c (e.symm a).1 (e.symm a).2, ?_, ?_⟩
  · intro a
    simpa [Int.toNat_of_nonneg (show 0 ≤ d+N by omega)] using hc (e.symm a).1 (e.symm a).2
  · funext i
    dsimp only [g]
    rw [he i]
    apply Finset.sum_congr rfl
    intro j _
    rw [Equiv.symm_apply_apply]

lemma sharp (hne : (1 : S) ≠ 0) (N : ℤ) (K : ℕ)
    (f : GradedHom (twistDirectSum G (fun _ : Fin K => N))
      (twistDirectSum G (fun i : Fin 2 => if i.1 = 0 then (0 : ℤ) else 1))) :
    ¬ IsGradedSurj f := by
  intro h
  let F (i : Fin 2) : (Fin K → S) →+ S :=
    AddMonoidHom.mk' (fun x => f.toFun x i) (fun x y => congrFun (f.map_add x y) i)
  by_cases hn : N < 1
  · obtain ⟨x,hx,he⟩ := h (-1) (fun i => if i.val = 0 then 0 else 1) (by
      intro i
      dsimp only
      split
      · exact G.homog_zero _
      · simpa using G.homog_one)
    have hz : x = (0 : Fin K → S) := by
      funext i
      exact G.homog_neg_eq_zero (show -1 + N < 0 by omega) (hx i)
    have ho : F 1 x = 1 := congrFun he 1
    rw [hz, map_zero] at ho
    exact hne ho.symm
  obtain ⟨x,_,he⟩ := h 0 (fun i => if i.val = 0 then 1 else 0) (by
    intro i
    dsimp only
    split
    · simpa using G.homog_one
    · exact G.homog_zero _)
  let b (i : Fin K) : Fin K → S := fun j => if i = j then 1 else 0
  have hb (i : Fin K) : F 0 (b i) = 0 := by
    have hh : (twistDirectSum G (fun _ : Fin K => N)).homog (-N) (b i) := by
      intro j
      simp only [b, neg_add_cancel]
      split
      · exact G.homog_one
      · exact G.homog_zero _
    exact G.homog_neg_eq_zero (show -N + (0 : ℤ) < 0 by omega) (f.map_homog hh 0)
  have ex : (x : Fin K → S) = ∑ i, x i • b i := by
    funext j
    simp [Finset.sum_apply, b]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  have ho : F 0 x = 1 := congrFun he 0
  apply hne
  rw [← ho, ex, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  calc
    F 0 (x i • b i) = x i * F 0 (b i) := congrFun (f.map_smul (x i) (b i)) 0
    _ = 0 := by rw [hb, mul_zero]

end OMA.Aux_mo_296423

open OMA.Aux_mo_296423

theorem OMA.solution : type_of% @OMA.S_mo_296423.main := by
  intro S inst r G
  refine ⟨strict G, fun _ => uniform G, ?_, sharp G⟩
  intro M h
  obtain ⟨k,n,f,hf⟩ := strict G M h
  obtain ⟨N,hN⟩ := (Set.finite_range n).bddBelow
  obtain ⟨K,g,⟨z,hg⟩,_⟩ := uniform G n N (fun i => hN (Set.mem_range_self i))
  let p : GradedHom (twistDirectSum G (fun _ : Fin K => N)) M :=
    { toFun := fun x => f.toFun (g.toFun x)
      map_add := by intros; rw [g.map_add, f.map_add]
      map_smul := by intros; rw [g.map_smul, f.map_smul]
      map_homog := fun hx => f.map_homog (g.map_homog hx) }
  suffices hp : IsEventuallySurj p from ⟨N,K,p,hp,localize G p hp⟩
  refine ⟨z, ?_⟩
  intro d hd m hm
  obtain ⟨x,hx,rfl⟩ := hf d m hm
  obtain ⟨y,hy,rfl⟩ := hg d hd x hx
  exact ⟨y,hy,rfl⟩
