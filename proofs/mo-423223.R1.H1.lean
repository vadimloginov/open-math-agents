import OMAReductions.R_mo_423223_R1
import Mathlib

-- Step mo-423223.R1.H1: hypothesis H1 of reduction mo-423223.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.AuxStep

def om (m : ℕ) (v w : Fin (m * 2)) (a b : Fin 2) : ℂ :=
  if a = b then
    (if a = 0 then (if v.val / 2 = w.val / 2 ∧ v ≠ w then 1 else 0)
     else (if ((v.val % 2 = 1 ∧ w.val = v.val + 1) ∨ (w.val % 2 = 1 ∧ v.val = w.val + 1) ∨
        (v.val = 0 ∧ w.val = m * 2 - 1) ∨ (w.val = 0 ∧ v.val = m * 2 - 1)) then 1 else 0))
  else 0

theorem om_symm (m : ℕ) (v w : Fin (m * 2)) (a b : Fin 2) : om m w v b a = om m v w a b := by
  unfold om
  by_cases h : a = b
  · subst h
    rw [if_pos rfl, if_pos rfl]
    split_ifs <;> first | rfl | (exfalso; simp only [Fin.ext_iff] at *; omega)
  · have h' : ¬ b = a := fun e => h e.symm
    rw [if_neg h, if_neg h']

theorem om_ne (m : ℕ) (v w : Fin (m * 2)) (a b : Fin 2) (h : a ≠ b) : om m v w a b = 0 := by
  unfold om
  rw [if_neg h]

theorem om_cond (m : ℕ) (v w : Fin (m * 2)) (a b : Fin 2) (h : om m v w a b ≠ 0) :
    a = b ∧ (a = 0 → (v.val / 2 = w.val / 2 ∧ v ≠ w)) ∧
      (a = 1 → ((v.val % 2 = 1 ∧ w.val = v.val + 1) ∨ (w.val % 2 = 1 ∧ v.val = w.val + 1) ∨
        (v.val = 0 ∧ w.val = m * 2 - 1) ∨ (w.val = 0 ∧ v.val = m * 2 - 1))) := by
  by_cases hab : a = b
  · subst hab
    unfold om at h
    rw [if_pos rfl] at h
    refine ⟨rfl, fun ha => ?_, fun ha1 => ?_⟩
    · rw [if_pos ha] at h
      by_contra hc
      exact h (if_neg hc)
    · have hn : ¬ a = 0 := by rw [ha1]; decide
      rw [if_neg hn] at h
      by_contra hc
      exact h (if_neg hc)
  · exact absurd (om_ne m v w a b hab) h

theorem f2 : ∀ a : Fin 2, a ≠ 0 → a = 1 := by decide
theorem f2' : ∀ a : Fin 2, a ≠ 1 → a = 0 := by decide

theorem cls_nat (n : ℕ) (hn : 4 ≤ n) (hnn : n % 2 = 0) (X : ℕ → Fin 2) (Q : ℕ → ℕ)
    (hQlt : ∀ k, k < n → Q k < n) (hQQ : ∀ k, k < n → Q (Q k) = k)
    (hX : ∀ k, k < n → X k = X (Q k))
    (h0 : ∀ k, k < n → X k = 0 → (k / 2 = Q k / 2 ∧ k ≠ Q k))
    (h1 : ∀ k, k < n → X k = 1 → ((k % 2 = 1 ∧ Q k = k + 1) ∨ (Q k % 2 = 1 ∧ k = Q k + 1) ∨
        (k = 0 ∧ Q k = n - 1) ∨ (Q k = 0 ∧ k = n - 1))) :
    ∀ i, i < n → ∀ k, k < n → X i = X k := by
  have key : (∀ k, k < n → X k = 0) ∨ (∀ k, k < n → X k = 1) := by
    rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) (X 0) with h | h
    · left
      have S : ∀ t, ∀ k, k = 2 * t → k + 1 < n → X k = 0 ∧ X (k + 1) = 0 ∧ Q k = k + 1 := by
        intro t
        induction t with
        | zero =>
          intro k hk hk1
          have hk0 : k = 0 := by omega
          subst hk0
          have a := h0 0 (by omega) h
          have hq : Q 0 = 1 := by omega
          have hx := hX 0 (by omega)
          rw [hq, h] at hx
          exact ⟨h, hx.symm, hq⟩
        | succ t ih =>
          intro k hk hk1
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
          obtain ⟨a1, a2, a3⟩ := ih j (by omega) (by omega)
          have hqj1 : Q (j + 1) = j := by
            have := hQQ j (by omega)
            rwa [a3] at this
          have hx2 : X (j + 2) = 0 := by
            by_contra hc
            have hc1 := f2 _ hc
            rcases h1 (j + 2) (by omega) hc1 with ⟨p, _⟩ | ⟨p, q⟩ | ⟨p, _⟩ | ⟨p, q⟩
            · omega
            · have hq : Q (j + 2) = j + 1 := by omega
              have := hQQ (j + 2) (by omega)
              rw [hq, hqj1] at this
              omega
            · omega
            · omega
          have hq2 := h0 (j + 2) (by omega) hx2
          have hq : Q (j + 2) = j + 3 := by omega
          refine ⟨hx2, ?_, hq⟩
          have := hX (j + 2) (by omega)
          rw [hq] at this
          rw [show j + 2 + 1 = j + 3 from rfl, ← this]
          exact hx2
      intro k hk
      obtain ⟨a1, a2, _⟩ := S (k / 2) (2 * (k / 2)) rfl (by omega)
      have : k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 := by omega
      rcases this with e | e
      · rw [e]; exact a1
      · rw [e]; exact a2
    · right
      have adv : ∀ s, s % 2 = 1 → s + 1 < n → X s = 1 → Q s = s + 1 := by
        intro s hs hs1 hx
        rcases h1 s (by omega) hx with ⟨_, q⟩ | ⟨p, q⟩ | ⟨p, _⟩ | ⟨p, q⟩ <;> omega
      have hQ0 : Q 0 = n - 1 := by
        rcases h1 0 (by omega) h with ⟨p, _⟩ | ⟨p, q⟩ | ⟨_, q⟩ | ⟨_, q⟩ <;> omega
      have S : ∀ t, 2 * t + 1 < n → X (2 * t + 1) = 1 := by
        intro t
        induction t with
        | zero =>
          intro _
          show X 1 = 1
          by_contra hc
          have hc0 := f2' _ hc
          have a := h0 1 (by omega) hc0
          have hq1 : Q 1 = 0 := by omega
          have := hQQ 1 (by omega)
          rw [hq1, hQ0] at this
          omega
        | succ t ih =>
          intro ht
          have ih' := ih (by omega)
          have hq : Q (2 * t + 1) = 2 * t + 1 + 1 := adv (2 * t + 1) (by omega) (by omega) ih'
          have hx2 : X (2 * t + 1 + 1) = 1 := by
            have := hX (2 * t + 1) (by omega)
            rw [hq] at this
            rw [← this]
            exact ih'
          by_contra hc
          have hc0 := f2' _ hc
          have a := h0 (2 * (t + 1) + 1) (by omega) hc0
          have hqq : Q (2 * (t + 1) + 1) = 2 * t + 1 + 1 := by omega
          have e1 := hQQ (2 * (t + 1) + 1) (by omega)
          rw [hqq] at e1
          have e2 := hQQ (2 * t + 1) (by omega)
          rw [hq] at e2
          omega
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0; exact h
      by_cases hodd : k % 2 = 1
      · have := S (k / 2) (by omega)
        rwa [show 2 * (k / 2) + 1 = k by omega] at this
      · have hsx : X (k - 1) = 1 := by
          have := S ((k - 1) / 2) (by omega)
          rwa [show 2 * ((k - 1) / 2) + 1 = k - 1 by omega] at this
        have hq := adv (k - 1) (by omega) (by omega) hsx
        have h2 := hX (k - 1) (by omega)
        rw [hq, show k - 1 + 1 = k by omega] at h2
        rw [← h2]
        exact hsx
  intro i hi k hk
  rcases key with hz | ho
  · rw [hz i hi, hz k hk]
  · rw [ho i hi, ho k hk]

theorem cls_fin (m : ℕ) (hm : 2 ≤ m) (x : Fin (m * 2) → Fin 2) (P : Fin (m * 2) → Fin (m * 2))
    (hPP : ∀ v, P (P v) = v) (H : ∀ v, om m v (P v) (x v) (x (P v)) ≠ 0) :
    ∀ i k, x i = x k := by
  let X : ℕ → Fin 2 := fun k => if h : k < m * 2 then x ⟨k, h⟩ else 0
  let Q : ℕ → ℕ := fun k => if h : k < m * 2 then (P ⟨k, h⟩).val else 0
  have hXv : ∀ v : Fin (m * 2), X v.val = x v := by intro v; simp [X, v.isLt]
  have hQv : ∀ v : Fin (m * 2), Q v.val = (P v).val := by intro v; simp [Q, v.isLt]
  have hmain := cls_nat (m * 2) (by omega) (by omega) X Q ?_ ?_ ?_ ?_ ?_
  · intro i k
    have := hmain i.val i.isLt k.val k.isLt
    rwa [hXv, hXv] at this
  · intro k hk
    have e2 : Q k = (P ⟨k, hk⟩).val := hQv ⟨k, hk⟩
    rw [e2]; exact (P _).isLt
  · intro k hk
    have e2 : Q k = (P ⟨k, hk⟩).val := hQv ⟨k, hk⟩
    rw [e2, hQv (P ⟨k, hk⟩), hPP]
  · intro k hk
    have e1 : X k = x ⟨k, hk⟩ := hXv ⟨k, hk⟩
    have e2 : Q k = (P ⟨k, hk⟩).val := hQv ⟨k, hk⟩
    have e3 : X (Q k) = x (P ⟨k, hk⟩) := by rw [e2]; exact hXv (P ⟨k, hk⟩)
    rw [e1, e3]
    exact (om_cond m _ _ _ _ (H ⟨k, hk⟩)).1
  · intro k hk hx0
    have e1 : X k = x ⟨k, hk⟩ := hXv ⟨k, hk⟩
    have e2 : Q k = (P ⟨k, hk⟩).val := hQv ⟨k, hk⟩
    rw [e1] at hx0
    have := (om_cond m _ _ _ _ (H ⟨k, hk⟩)).2.1 hx0
    rw [e2]
    exact ⟨this.1, fun h => this.2 (Fin.ext h)⟩
  · intro k hk hx1
    have e1 : X k = x ⟨k, hk⟩ := hXv ⟨k, hk⟩
    have e2 : Q k = (P ⟨k, hk⟩).val := hQv ⟨k, hk⟩
    rw [e1] at hx1
    have := (om_cond m _ _ _ _ (H ⟨k, hk⟩)).2.2 hx1
    rw [e2]
    exact this

def PP (m : ℕ) (σ : Equiv.Perm (Fin (m * 2))) (v : Fin (m * 2)) : Fin (m * 2) :=
  σ (finProdFinEquiv ((finProdFinEquiv.symm (σ.symm v)).1, (finProdFinEquiv.symm (σ.symm v)).2 + 1))

theorem PP_apply (m : ℕ) (σ : Equiv.Perm (Fin (m * 2))) (j : Fin m) (b : Fin 2) :
    PP m σ (σ (finProdFinEquiv (j, b))) = σ (finProdFinEquiv (j, b + 1)) := by
  simp [PP]

theorem PP_inv (m : ℕ) (σ : Equiv.Perm (Fin (m * 2))) (v : Fin (m * 2)) :
    PP m σ (PP m σ v) = v := by
  obtain ⟨p, rfl⟩ : ∃ p : Fin m × Fin 2, v = σ (finProdFinEquiv p) :=
    ⟨finProdFinEquiv.symm (σ.symm v), by simp only [Equiv.apply_symm_apply]⟩
  obtain ⟨j, b⟩ := p
  have h2 : ∀ b : Fin 2, b + 1 + 1 = b := by decide
  rw [PP_apply, PP_apply, h2]

theorem nz_H (m : ℕ) (σ : Equiv.Perm (Fin (m * 2))) (x : Fin (m * 2) → Fin 2)
    (h : ∀ j : Fin m, om m (σ (finProdFinEquiv (j, 0))) (σ (finProdFinEquiv (j, 1)))
      (x (σ (finProdFinEquiv (j, 0)))) (x (σ (finProdFinEquiv (j, 1)))) ≠ 0) :
    ∀ v, om m v (PP m σ v) (x v) (x (PP m σ v)) ≠ 0 := by
  intro v
  obtain ⟨p, rfl⟩ : ∃ p : Fin m × Fin 2, v = σ (finProdFinEquiv p) :=
    ⟨finProdFinEquiv.symm (σ.symm v), by simp only [Equiv.apply_symm_apply]⟩
  obtain ⟨j, b⟩ := p
  rw [PP_apply]
  rcases (by decide : ∀ b : Fin 2, b = 0 ∨ b = 1) b with rfl | rfl
  · have e : (0 : Fin 2) + 1 = 1 := by decide
    rw [e]
    exact h j
  · have e : (1 : Fin 2) + 1 = 0 := by decide
    rw [e, om_symm]
    exact h j

def g0 (m : ℕ) (σ : Equiv.Perm (Fin (m * 2))) : ℂ :=
  ∏ j : Fin m, om m (σ (finProdFinEquiv (j, 0))) (σ (finProdFinEquiv (j, 1))) 0 0

theorem div_eq (m : ℕ) (u : Fin (m * 2)) :
    ((finProdFinEquiv.symm u : Fin m × Fin 2).1 : ℕ) = u.val / 2 := rfl

theorem g0_eq (m : ℕ) (σ : Equiv.Perm (Fin (m * 2))) :
    g0 m σ = if (∀ j : Fin m, (finProdFinEquiv.symm (σ (finProdFinEquiv (j, 0)))).1 =
        (finProdFinEquiv.symm (σ (finProdFinEquiv (j, 1)))).1) then 1 else 0 := by
  unfold g0
  have key : ∀ j : Fin m, om m (σ (finProdFinEquiv (j, 0))) (σ (finProdFinEquiv (j, 1))) 0 0 =
      if (finProdFinEquiv.symm (σ (finProdFinEquiv (j, 0)))).1 =
        (finProdFinEquiv.symm (σ (finProdFinEquiv (j, 1)))).1 then 1 else 0 := by
    intro j
    have hne : σ (finProdFinEquiv (j, 0)) ≠ σ (finProdFinEquiv (j, 1)) := by
      intro h
      have := finProdFinEquiv.injective (σ.injective h)
      simp at this
    unfold om
    rw [if_pos rfl, if_pos rfl]
    refine if_congr ?_ rfl rfl
    rw [Fin.ext_iff, div_eq, div_eq]
    constructor
    · intro h; exact h.1
    · intro h; exact ⟨h, hne⟩
  rw [Finset.prod_congr rfl (fun j _ => key j), Finset.prod_boole]
  by_cases hc : ∀ j : Fin m, (finProdFinEquiv.symm (σ (finProdFinEquiv (j, 0)))).1 =
        (finProdFinEquiv.symm (σ (finProdFinEquiv (j, 1)))).1
  · rw [if_pos hc, if_pos (fun j _ => hc j)]
  · rw [if_neg hc, if_neg (fun h => hc (fun j => h j (Finset.mem_univ j)))]

theorem card_G (m : ℕ) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin m × Fin 2) =>
      ∀ j : Fin m, (π (j, 0)).1 = (π (j, 1)).1)).card = m.factorial * 2 ^ m := by
  let Φ : Equiv.Perm (Fin m) × (Fin m → Fin 2) → Equiv.Perm (Fin m × Fin 2) := fun q =>
    { toFun := fun p => (q.1 p.1, p.2 + q.2 p.1)
      invFun := fun p => (q.1.symm p.1, p.2 - q.2 (q.1.symm p.1))
      left_inv := by intro p; simp
      right_inv := by intro p; simp }
  have hinj : Function.Injective Φ := by
    intro q q' h
    have h1 : ∀ j b, (q.1 j, b + q.2 j) = (q'.1 j, b + q'.2 j) :=
      fun j b => congrArg (fun π => π (j, b)) h
    refine Prod.ext (Equiv.ext fun j => ?_) (funext fun j => ?_)
    · have := congrArg Prod.fst (h1 j 0); simpa using this
    · have := congrArg Prod.snd (h1 j 0); simpa using this
  have himg : (Finset.univ.filter (fun π : Equiv.Perm (Fin m × Fin 2) =>
      ∀ j : Fin m, (π (j, 0)).1 = (π (j, 1)).1)) = Finset.univ.image Φ := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hg
      have hinj0 : Function.Injective (fun j : Fin m => (π (j, 0)).1) := by
        intro j j' hjj
        have hjj : (π (j, 0)).1 = (π (j', 0)).1 := hjj
        by_contra hne
        have a1 : (π (j, 0)).1 = (π (j, 1)).1 := hg j
        have d01 : (π (j, 0)).2 ≠ (π (j, 1)).2 := fun h => by
          have : π (j, 0) = π (j, 1) := Prod.ext a1 h
          have := π.injective this
          simp at this
        have d02 : (π (j, 0)).2 ≠ (π (j', 0)).2 := fun h => by
          have : π (j, 0) = π (j', 0) := Prod.ext hjj h
          have := π.injective this
          simp at this
          exact hne this
        have d12 : (π (j, 1)).2 ≠ (π (j', 0)).2 := fun h => by
          have : π (j, 1) = π (j', 0) := Prod.ext (a1.symm.trans hjj) h
          have := π.injective this
          simp at this
        exact (by decide : ∀ a b c : Fin 2, a ≠ b → a ≠ c → b ≠ c → False) _ _ _ d01 d02 d12
      let τ : Equiv.Perm (Fin m) :=
        Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj0)
      refine ⟨(τ, fun j => (π (j, 0)).2), ?_⟩
      apply Equiv.ext
      rintro ⟨j, b⟩
      rcases (by decide : ∀ b : Fin 2, b = 0 ∨ b = 1) b with rfl | rfl
      · apply Prod.ext
        · show τ j = _
          rfl
        · show 0 + (π (j, 0)).2 = _
          simp
      · have a1 : (π (j, 0)).1 = (π (j, 1)).1 := hg j
        have d01 : (π (j, 1)).2 ≠ (π (j, 0)).2 := fun h => by
          have : π (j, 0) = π (j, 1) := Prod.ext a1 h.symm
          have := π.injective this
          simp at this
        apply Prod.ext
        · show τ j = _
          exact a1
        · show 1 + (π (j, 0)).2 = _
          exact ((by decide : ∀ s t : Fin 2, s ≠ t → s = 1 + t) _ _ d01).symm
    · rintro ⟨q, rfl⟩ j
      rfl
  rw [himg, Finset.card_image_of_injective _ hinj]
  simp [Fintype.card_perm, Fintype.card_fun]

theorem g0_sum (m : ℕ) : ∑ σ : Equiv.Perm (Fin (m * 2)), g0 m σ = ((m.factorial * 2 ^ m : ℕ) : ℂ) := by
  rw [Finset.sum_congr rfl (fun σ _ => g0_eq m σ)]
  have h2 := Fintype.sum_equiv (Equiv.permCongr (finProdFinEquiv (m := m) (n := 2)).symm)
    (fun σ : Equiv.Perm (Fin (m * 2)) => if (∀ j : Fin m,
        (finProdFinEquiv.symm (σ (finProdFinEquiv (j, 0)))).1 =
        (finProdFinEquiv.symm (σ (finProdFinEquiv (j, 1)))).1) then (1 : ℂ) else 0)
    (fun π : Equiv.Perm (Fin m × Fin 2) => if (∀ j : Fin m, (π (j, 0)).1 = (π (j, 1)).1)
      then (1 : ℂ) else 0)
    (by
      intro σ
      exact if_congr (by simp [Equiv.permCongr_apply]) rfl rfl)
  rw [h2, Finset.sum_boole]
  have := card_G m
  exact_mod_cast this

def rot (m : ℕ) : Equiv.Perm (Fin (m * 2)) where
  toFun v := ⟨if v.val + 1 < m * 2 then v.val + 1 else 0, by
    have := v.isLt
    split_ifs <;> omega⟩
  invFun v := ⟨if 0 < v.val then v.val - 1 else m * 2 - 1, by
    have := v.isLt
    split_ifs <;> omega⟩
  left_inv v := by
    have := v.isLt
    apply Fin.ext
    show (if 0 < (if v.val + 1 < m * 2 then v.val + 1 else 0) then
      (if v.val + 1 < m * 2 then v.val + 1 else 0) - 1 else m * 2 - 1) = v.val
    split_ifs <;> omega
  right_inv v := by
    have := v.isLt
    apply Fin.ext
    show (if (if 0 < v.val then v.val - 1 else m * 2 - 1) + 1 < m * 2 then
      (if 0 < v.val then v.val - 1 else m * 2 - 1) + 1 else 0) = v.val
    split_ifs <;> omega

theorem rot_val (m : ℕ) (v : Fin (m * 2)) :
    (rot m v).val = if v.val + 1 < m * 2 then v.val + 1 else 0 := rfl

theorem om11 (m : ℕ) (u w : Fin (m * 2)) : om m u w 1 1 = om m (rot m u) (rot m w) 0 0 := by
  have h10 : ¬ ((1 : Fin 2) = 0) := by decide
  have hu := u.isLt
  have hw := w.isLt
  unfold om
  simp only [h10, if_true, if_false, eq_self_iff_true, ↓reduceIte]
  refine if_congr ?_ rfl rfl
  simp only [rot_val, ne_eq, Fin.ext_iff]
  split_ifs <;> first | omega | (simp only [not_false_eq_true, and_true]; omega)

theorem g1_sum (m : ℕ) : ∑ σ : Equiv.Perm (Fin (m * 2)),
    ∏ j : Fin m, om m (σ (finProdFinEquiv (j, 0))) (σ (finProdFinEquiv (j, 1))) 1 1 =
      ((m.factorial * 2 ^ m : ℕ) : ℂ) := by
  have h : ∀ σ : Equiv.Perm (Fin (m * 2)),
      ∏ j : Fin m, om m (σ (finProdFinEquiv (j, 0))) (σ (finProdFinEquiv (j, 1))) 1 1 =
        g0 m (rot m * σ) := by
    intro σ
    unfold g0
    apply Finset.prod_congr rfl
    intro j _
    rw [om11]
    rfl
  rw [Finset.sum_congr rfl (fun σ _ => h σ)]
  exact (Fintype.sum_equiv (Equiv.mulLeft (rot m)) (fun σ => g0 m (rot m * σ)) (g0 m)
    (fun σ => rfl)).trans (g0_sum m)

theorem nz_const (m : ℕ) (hm : 2 ≤ m) (σ : Equiv.Perm (Fin (m * 2))) (x : Fin (m * 2) → Fin 2)
    (h : ∀ j : Fin m, om m (σ (finProdFinEquiv (j, 0))) (σ (finProdFinEquiv (j, 1)))
      (x (σ (finProdFinEquiv (j, 0)))) (x (σ (finProdFinEquiv (j, 1)))) ≠ 0) :
    ∀ i k, x i = x k :=
  cls_fin m hm x (PP m σ) (fun v => PP_inv m σ v) (nz_H m σ x h)

theorem mono (m : ℕ) (hm : 3 ≤ m) : OMA.S_mo_423223.Monochromatic m 2 (om m) := by
  intro x
  by_cases hx : ∀ i k, x i = x k
  · rw [if_pos hx]
    obtain ⟨a, ha⟩ : ∃ a, ∀ i, x i = a := ⟨x ⟨0, by omega⟩, fun i => hx i _⟩
    simp only [ha]
    rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) a with rfl | rfl
    · exact g0_sum m
    · exact g1_sum m
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro σ _
    by_contra hne
    apply hx
    apply nz_const m (by omega) σ x
    intro j
    exact (Finset.prod_ne_zero_iff.mp hne) j (Finset.mem_univ j)

end OMA.AuxStep

theorem OMA.solution : OMA.R_mo_423223_R1.H1 := by
  intro m hm
  refine ⟨OMA.AuxStep.om m, ⟨fun v w a b => OMA.AuxStep.om_symm m v w a b,
    fun v w a b h => OMA.AuxStep.om_ne m v w a b h⟩, OMA.AuxStep.mono m hm⟩
