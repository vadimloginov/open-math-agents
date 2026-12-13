import OMAStatements.S_mo_389731
import Mathlib

-- Problem: mo-389731
-- Upstream: https://mathoverflow.net/questions/389731
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_389731

theorem OMA.solution : type_of% @OMA.S_mo_389731.main := by
  intro O M _ _ H e c K L R ho hm
  obtain ⟨_, he, _, _, closed, assoc, left, right⟩ := ho
  obtain ⟨grp, _, la, ra, _, cl, cr, ll, lr, rr, lu, ru⟩ := hm
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro k l i j f g hf hg hi hj
    exact ⟨closed k l i f g hf hg hi, Nat.add_le_add hi hj⟩
  · intro k l i j r f g h hf hg hi hj
    rw [assoc k l i j f g h hf hg hi hj, Nat.add_assoc]
  · intro i f
    rw [left, Nat.zero_add]
  · intro k i f hf hi
    rw [right k i f hf hi, Nat.add_zero]
  · intro k l i j r f g x hf hg hi hj
    rw [ll k l i j f g x hf hg hi hj, Nat.add_assoc]
  · intro k l i j r f x g hf hx hi hj
    rw [lr k l i j f x g hf hx hi hj, Nat.add_assoc]
  · intro k l i j r x g h hx hg hi hj
    rw [rr k l i j x g h hx hg hi hj, Nat.add_assoc]
  · intro i x
    rw [lu, Nat.zero_add]
  · intro k i x hx hi
    rw [ru k i x hx hi, Nat.add_zero]
  · rintro D ⟨deg, der⟩
    have h := der 0 0 0 e e he he le_rfl
    rw [left, lu, ru 0 0 _ (deg 0 e he) le_rfl] at h
    exact add_left_cancel ((add_zero (D e)).trans h).symm
  · rintro μ ⟨_, coc⟩ k l m i j f g h hf hg hh hi hj
    have eq := coc k l m i j f g h hf hg hh hi hj
    calc
      _ = μ i f (c j g h) + L i f (μ j g h) -
          (μ (i + j) (c i f g) h + R (i + j) (μ i f g) h) := by abel
      _ = 0 := sub_eq_zero.mpr eq.symm
  · intro η deg
    constructor
    · intro k l i f g hf hg hi
      apply (grp (k + l)).2.1
      · exact (grp (k + l)).2.1 _ _ (cl k l i f _ hf (deg l g hg) hi)
          ((grp (k + l)).2.2 _ (deg _ _ (closed k l i f g hf hg hi)))
      · exact cr k l i _ g (deg k f hf) hg hi
    · intro k l m i j f g h hf hg _ hi hj
      have ln (x : M) : L i f (-x) = -L i f x :=
        map_neg (AddMonoidHom.mk' (L i f) (la i f)) x
      have rn (x : M) : R (i + j) (-x) h = -R (i + j) x h :=
        map_neg (AddMonoidHom.mk' (fun y => R (i + j) y h)
          (fun a b => ra (i + j) a b h)) x
      unfold operadCoboundary
      rw [ra, ra, rn, la, la, ln, assoc k l i j f g h hf hg hi hj,
        ll k l i j f g _ hf hg hi hj, lr k l i j f _ h hf (deg l g hg) hi hj,
        rr k l i j _ g h (deg k f hf) hg hi hj]
      abel
  · intro η deg
    constructor
    · intro hz
      refine ⟨deg, ?_⟩
      intro k l i f g hf hg hi
      have eq := hz k l i f g hf hg hi
      unfold operadCoboundary at eq
      apply sub_eq_zero.mp
      calc
        _ = -(L i f (η g) + -η (c i f g) + R i (η f) g) := by abel
        _ = 0 := by rw [eq, neg_zero]
    · rintro ⟨_, der⟩ k l i f g hf hg hi
      unfold operadCoboundary
      rw [der k l i f g hf hg hi]
      abel
