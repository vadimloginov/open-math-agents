import OMAStatements.S_mo_468373
import Mathlib

-- Problem: mo-468373
-- Upstream: https://mathoverflow.net/questions/468373
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_468373
open OMA.S_mo_468373

variable {a b c : Vec3}

lemma uniqueVec (hd : det3 a b c ≠ 0) {x y : Vec3}
    (h : dot3 x a = dot3 y a) (i : dot3 x b = dot3 y b)
    (j : dot3 x c = dot3 y c) : x = y := by
  unfold dot3 at h i j
  unfold det3 at hd
  apply Prod.ext
  · apply mul_left_cancel₀ hd
    linear_combination (b.2.1*c.2.2-b.2.2*c.2.1)*h +
      (a.2.2*c.2.1-a.2.1*c.2.2)*i + (a.2.1*b.2.2-a.2.2*b.2.1)*j
  apply Prod.ext
  · apply mul_left_cancel₀ hd
    linear_combination (b.2.2*c.1-b.1*c.2.2)*h +
      (a.1*c.2.2-a.2.2*c.1)*i + (a.2.2*b.1-a.1*b.2.2)*j
  · apply mul_left_cancel₀ hd
    linear_combination (b.1*c.2.1-b.2.1*c.1)*h +
      (a.2.1*c.1-a.1*c.2.1)*i + (a.1*b.2.1-a.2.1*b.1)*j

def key (a b c x : Vec3) : Lex (ℤ × Lex (ℤ × ℤ)) :=
  toLex (dot3 x a, toLex (dot3 x b, dot3 x c))

lemma bounds {x y : Vec3} (h : key a b c x ≤ key a b c y) :
    dot3 x a < dot3 y a ∨ dot3 x a = dot3 y a ∧
    (dot3 x b < dot3 y b ∨ dot3 x b = dot3 y b ∧ dot3 x c ≤ dot3 y c) := by
  rw [Prod.Lex.le_iff, Prod.Lex.le_iff] at h
  exact h

lemma dotSub (x y z : Vec3) : dot3 (vecSub x y) z = dot3 x z - dot3 y z := by
  unfold vecSub dot3
  dsimp
  ring

lemma dotNeg (x z : Vec3) : dot3 (vecNeg x) z = -dot3 x z := by
  simp [vecNeg, dot3]
  ring

lemma mulZero (D : IntDomain) (x : D.Carrier) : D.mul x D.zero = D.zero := by
  have e := D.mul_add x D.zero D.zero
  rw [D.zero_add] at e
  generalize D.mul x D.zero = y at *
  calc
    y = D.add y (D.add y (D.neg y)) := by rw [D.add_neg, D.add_comm, D.zero_add]
    _ = D.zero := by rw [← D.add_assoc, ← e, D.add_neg]

lemma allZero (D : IntDomain) (f : Vec3 → D.Carrier) (l : List Vec3)
    (h : ∀ x ∈ l, f x = D.zero) : sumList D f l = D.zero := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [sumList, h a (by simp), D.zero_add]
    exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

lemma single (D : IntDomain) (f : Vec3 → D.Carrier) (l : List Vec3)
    (hn : NoDup l) (x : Vec3) (hx : x ∈ l)
    (h : ∀ y ∈ l, y ≠ x → f y = D.zero) : sumList D f l = f x := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [NoDup] at hn
    rw [sumList]
    by_cases e : a = x
    · subst a
      rw [allZero D f l (fun y hy => h y (by simp [hy]) (by rintro rfl; exact hn.1 hy)),
        D.add_comm, D.zero_add]
    rw [h a (by simp) e, D.zero_add]
    exact ih hn.2 ((List.mem_cons.mp hx).resolve_left (Ne.symm e))
      fun y hy => h y (by simp [hy])

lemma sharp (hd : det3 a b c ≠ 0) (x : Vec3)
    (h : inDualCone a b c x) (i : inDualCone a b c (vecNeg x)) : x = (0,0,0) := by
  unfold inDualCone at h i
  simp only [dotNeg] at i
  have z (v : Vec3) : dot3 (0,0,0) v = 0 := by simp [dot3]
  apply uniqueVec hd <;> rw [z] <;> omega

lemma units (hd : det3 a b c ≠ 0) (D : IntDomain) (f g : MonoidAlgElem D a b c)
    (h : ∀ m, mulCoeff f g m = if m = (0, 0, 0) then D.one else D.zero) :
    (∀ m, m ≠ (0, 0, 0) → f.coeff m = D.zero) ∧
    D.mul (f.coeff (0, 0, 0)) (g.coeff (0, 0, 0)) = D.one := by
  have h0 := h (0,0,0)
  rw [if_pos rfl] at h0
  have hf : f.supp.toFinset.Nonempty := by
    by_contra hn
    apply D.zero_ne_one
    rw [← h0]
    symm
    apply allZero
    exact fun x hx => False.elim (hn ⟨x, List.mem_toFinset.mpr hx⟩)
  have hg : g.supp.toFinset.Nonempty := by
    by_contra hn
    apply D.zero_ne_one
    rw [← h0]
    symm
    apply allZero
    intro x _
    rw [g.supp_zero _ (fun hx => hn ⟨_, List.mem_toFinset.mpr hx⟩), mulZero]
  obtain ⟨x, hx, fx⟩ := Finset.exists_max_image _ (key a b c) hf
  obtain ⟨y, hy, gy⟩ := Finset.exists_max_image _ (key a b c) hg
  simp only [List.mem_toFinset] at hx hy fx gy
  let m : Vec3 := (x.1+y.1, x.2.1+y.2.1, x.2.2+y.2.2)
  have dm (v : Vec3) : dot3 m v = dot3 x v + dot3 y v := by
    simp [m, dot3]
    ring
  have e : mulCoeff f g m = D.mul (f.coeff x) (g.coeff y) := by
    unfold mulCoeff
    rw [single D _ _ f.supp_nodup x hx]
    · have eq : vecSub m x = y := by simp [vecSub, m]
      rw [eq]
    intro t ht ne
    rw [g.supp_zero, mulZero]
    intro ht'
    have i := bounds (fx t ht)
    have j := bounds (gy _ ht')
    simp only [dotSub, dm] at j
    apply ne
    apply uniqueVec hd <;> omega
  have mz : m = (0,0,0) := by
    by_contra hn
    rw [h, if_neg hn] at e
    exact (D.mul_eq_zero _ _ e.symm).elim (f.supp_nonzero _ hx) (g.supp_nonzero _ hy)
  have yn : vecNeg x = y := by
    simp only [m, Prod.mk.injEq] at mz
    apply Prod.ext
    · change -x.1 = y.1
      omega
    apply Prod.ext
    · change -x.2.1 = y.2.1
      omega
    · change -x.2.2 = y.2.2
      omega
  have xz := sharp hd x (f.supp_cone x hx) (yn.symm ▸ g.supp_cone y hy)
  have yz : y = (0,0,0) := by rw [← yn, xz]; simp [vecNeg]
  constructor
  · intro t ne
    apply f.supp_zero
    intro ht
    have i := bounds (fx t ht)
    have j := f.supp_cone t ht
    unfold inDualCone at j
    have z (v : Vec3) : dot3 x v = 0 := by rw [xz]; simp [dot3]
    simp only [z] at i
    apply ne
    rw [← xz]
    apply uniqueVec hd <;> rw [z] <;> omega
  · rw [mz, h0, xz, yz] at e
    exact e.symm

lemma injectiveHom {G H : AbGroup} (f : AbHom G H)
    (ker : ∀ x, f.toFun x = H.zero → x = G.zero)
    (x y : G.Carrier) (e : f.toFun x = f.toFun y) : x = y := by
  have k : G.add x (G.neg y) = G.zero := by
    apply ker
    rw [f.map_add, e, ← f.map_add, G.add_neg, f.map_zero]
  calc
    x = G.add x (G.add (G.neg y) y) := by
      rw [G.add_comm (G.neg y), G.add_neg, G.add_comm, G.zero_add]
    _ = y := by rw [← G.add_assoc, k, G.zero_add]

lemma castZero {G H : AbGroup} (e : G = H) :
    cast (congrArg AbGroup.Carrier e) G.zero = H.zero := by
  cases e
  rfl

lemma composeIso {G H K : AbGroup} (i : AbIso G H) (j : AbIso H K) : AbIso G K := by
  obtain ⟨f, fi, fs⟩ := i
  obtain ⟨g, gi, gs⟩ := j
  refine ⟨⟨fun x => g.toFun (f.toFun x), ?_, ?_⟩, ?_, ?_⟩
  · rw [f.map_zero, g.map_zero]
  · intro x y
    rw [f.map_add, g.map_add]
  · exact fun x y h => fi x y (gi _ _ h)
  · intro z
    obtain ⟨y, rfl⟩ := gs z
    obtain ⟨x, rfl⟩ := fs y
    exact ⟨x, rfl⟩

lemma stepIso (S : CoHomSS) (r : Nat) (p q : Int)
    (ho : ∀ x, (S.d r p q).toFun x = (S.E r (p+r) (q-r+1)).zero)
    (hi : ∀ x, (S.d r (p-r) (q+r-1)).toFun x =
      (S.E r (p-r+r) (q+r-1-r+1)).zero) :
    AbIso (S.E r p q) (S.E (r+1) p q) := by
  let f : AbHom (S.E r p q) (S.E (r+1) p q) :=
    ⟨fun x => S.proj r p q ⟨x, ho x⟩, S.proj_zero r p q,
     fun x y => S.proj_add r p q x y (ho x) (ho y)⟩
  refine ⟨f, injectiveHom f ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy⟩ := S.proj_ker r p q x (ho x) hx
    rw [hi, castZero] at hy
    · exact hy.symm
    congr 1 <;> omega
  · intro z
    obtain ⟨x, _, hx⟩ := S.proj_surj r p q z
    exact ⟨x, hx⟩

end OMA.Aux_mo_468373

open OMA.Aux_mo_468373

theorem OMA.solution : type_of% @OMA.S_mo_468373.main := by
  refine ⟨fun _ _ _ hd => ⟨sharp hd, units hd⟩, ?_, ?_⟩
  · intro B X φ sur z x
    obtain ⟨y, rfl⟩ := sur x
    rw [φ.comm_d, z ((B.d 2 0 (-1)).toFun y)]
    exact (φ.map 2 2 (-2)).map_zero
  intro S strip
  constructor
  · intro d r hr
    induction r, hr using Nat.le_induction with
    | base =>
      exact ⟨⟨id, rfl, fun _ _ => rfl⟩, fun _ _ h => h, fun x => ⟨x, rfl⟩⟩
    | succ r hr ih =>
      apply composeIso ih
      apply stepIso
      · intro x
        exact strip _ _ _ (by omega) _
      · by_cases e : r = 2
        · subst r
          exact d
        intro x
        rw [strip r (2-r) _ (by omega) x]
        exact (S.d _ _ _).map_zero
  · intro z r hr
    induction r, hr using Nat.le_induction with
    | base => exact z
    | succ r _ ih =>
      intro x
      obtain ⟨y, hy, rfl⟩ := S.proj_surj r 3 (-3) x
      have e := ih y
      subst y
      exact S.proj_zero r 3 (-3)
