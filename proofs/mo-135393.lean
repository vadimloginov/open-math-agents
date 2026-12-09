import OMAStatements.S_mo_135393
import Mathlib

-- Problem: mo-135393
-- Upstream: https://mathoverflow.net/questions/135393
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux135393

def Q : Set (ℕ → ℝ) := Set.pi Set.univ (fun _ : ℕ => Set.Icc (0 : ℝ) 1)

lemma convQ : Convex ℝ Q := convex_pi (fun _ _ => convex_Icc 0 1)

lemma seg {S : Set (ℕ → ℝ)} {x y : ℕ → ℝ} (hx : x ∈ Q) (hy : y ∈ Q)
    (h : ∀ z ∈ segment ℝ x y, z ∉ S) : JoinedIn (Q \ S) x y :=
  JoinedIn.of_segment_subset (fun z hz => ⟨convQ.segment_subset hx hy hz, h z hz⟩)

lemma coord {x y z : ℕ → ℝ} {k : ℕ} {v : ℝ} (hz : z ∈ segment ℝ x y) (hx : x k = v)
    (hy : y k = v) : z k = v := by
  obtain ⟨s, t, _, _, hst, rfl⟩ := hz
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx, hy]
  rw [← add_mul, hst, one_mul]

lemma upd {x : ℕ → ℝ} (hx : x ∈ Q) (k : ℕ) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    Function.update x k v ∈ Q := by
  intro n _
  by_cases h : n = k
  · subst h; simpa using hv
  · rw [Function.update_of_ne h]; exact hx n (Set.mem_univ n)

lemma exne (a : ℝ) : ∃ c ∈ Set.Icc (0 : ℝ) 1, c ≠ a := by
  by_cases h : a = 0
  · exact ⟨1, ⟨by norm_num, le_refl _⟩, by rw [h]; norm_num⟩
  · exact ⟨0, ⟨le_refl _, by norm_num⟩, fun h' => h h'.symm⟩

lemma key (S : Set (ℕ → ℝ)) (i j : ℕ) (hij : i ≠ j) (a b : ℝ) (ha : ∀ x ∈ S, x i = a)
    (hb : ∀ x ∈ S, x j = b) : IsPathConnected (Q \ S) := by
  obtain ⟨c, hc, hca⟩ := exne a
  obtain ⟨e, he, heb⟩ := exne b
  have hm : (fun k : ℕ => if k = j then e else 0) ∈ Q := by
    intro n _
    by_cases h : n = j
    · simpa [h] using he
    · simp [h]
  have hmj : (fun k : ℕ => if k = j then e else 0) j = e := by simp
  -- case 1
  have c1 : ∀ x ∈ Q, x i ≠ a → JoinedIn (Q \ S) x (fun k : ℕ => if k = j then e else 0) := by
    intro x hx hxi
    have h1 : JoinedIn (Q \ S) x (Function.update x j e) := by
      refine seg hx (upd hx j he) (fun z hz hzS => hxi ?_)
      rw [← ha z hzS]
      exact (coord hz rfl (Function.update_of_ne hij _ _)).symm
    have h2 : JoinedIn (Q \ S) (Function.update x j e) (fun k : ℕ => if k = j then e else 0) := by
      refine seg (upd hx j he) hm (fun z hz hzS => heb ?_)
      rw [← hb z hzS]
      exact (coord hz (Function.update_self _ _ _) hmj).symm
    exact h1.trans h2
  refine ⟨_, ⟨hm, fun h => heb ((hb _ h).symm.trans hmj).symm⟩, fun x hx => JoinedIn.symm ?_⟩
  by_cases hxi : x i = a
  · have h0 : JoinedIn (Q \ S) x (Function.update x i c) := by
      refine seg hx.1 (upd hx.1 i hc) (fun z hz hzS => ?_)
      obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
      have hzi := ha _ hzS
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_self, hxi] at hzi
      have ht0 : t * (c - a) = 0 := by
        have : s = 1 - t := by linarith
        rw [this] at hzi
        linarith
      rcases mul_eq_zero.mp ht0 with h | h
      · have hs1 : s = 1 := by linarith
        apply hx.2
        rw [h, hs1] at hzS
        simpa using hzS
      · exact hca (by linarith)
    exact h0.trans (c1 _ (upd hx.1 i hc) (by rw [Function.update_self]; exact hca))
  · exact c1 x hx.1 hxi

end OMA.Aux135393

theorem OMA.solution : type_of% @OMA.S_mo_135393.main := by
  intro S i j hij ⟨a, ha⟩ ⟨b, hb⟩
  exact OMA.Aux135393.key S i j hij a b ha hb
