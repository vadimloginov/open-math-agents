import OMAStatements.S_mo_472444
import Mathlib

-- Problem: mo-472444
-- Upstream: https://mathoverflow.net/questions/472444
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_472444
open OMA.S_mo_472444

lemma cell (x y : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y)
    (h : x + 3*y ≤ 2) : x^2 + 3*y^2 ≤ 4/3 := by
  by_cases t : y ≤ 1/3
  · nlinarith
  · nlinarith [mul_nonneg (show 0 ≤ 2-3*y-x by linarith)
      (show 0 ≤ 2-3*y+x by linarith),
      mul_nonneg (show 0 ≤ y-1/3 by linarith) (show 0 ≤ 2/3-y by linarith)]

lemma cover (X Y : ℝ) : ∃ i j : ℤ,
    (X - (2*i+j))^2 + 3*(Y-j)^2 ≤ 4/3 := by
  let j := ⌊Y⌋
  let i := ⌊(X-j+1)/2⌋
  let x : ℝ := X - (2*i+j)
  let y : ℝ := Y-j
  have a : -1 ≤ x := by unfold x i; linarith [Int.floor_le ((X-j+1)/2)]
  have b : x ≤ 1 := by unfold x i; linarith [Int.lt_floor_add_one ((X-j+1)/2)]
  have c : 0 ≤ y := sub_nonneg.mpr (Int.floor_le Y)
  have d : y ≤ 1 := by unfold y j; linarith [Int.lt_floor_add_one Y]
  by_cases e : |x| + 3*y ≤ 2
  · refine ⟨i,j,?_⟩
    have t := cell |x| y (abs_nonneg _) (abs_le.mpr ⟨a,b⟩) c e
    rwa [sq_abs] at t
  have t := cell (1-|x|) (1-y) (sub_nonneg.mpr (abs_le.mpr ⟨a,b⟩))
    (by linarith [abs_nonneg x]) (by linarith) (by linarith)
  rcases le_total 0 x with s|s
  · rw [abs_of_nonneg s] at t
    refine ⟨i,j+1,?_⟩
    push_cast
    unfold x y at t
    linarith
  · rw [abs_of_nonpos s] at t
    refine ⟨i-1,j+1,?_⟩
    push_cast
    unfold x y at t
    linarith

def shade (i j : ℤ) : Fin 7 := ⟨((i+3*j)%7).toNat, by omega⟩

lemma spacing (i j k l : ℤ) (h : shade i j = shade k l) :
    i = k ∧ j = l ∨ (28:ℝ) ≤ (2*(i-k)+(j-l))^2 + 3*(j-l)^2 := by
  have e := congrArg Fin.val h
  simp only [shade] at e
  let m := (i+3*j)/7 - (k+3*l)/7
  have r : i-k = 7*m-3*(j-l) := by unfold m; omega
  by_cases z : i = k ∧ j = l
  · exact Or.inl z
  right
  have pos : 0 < (2*(i-k)+(j-l))^2 + 3*(j-l)^2 := by
    rcases eq_or_ne j l with u|u
    · have v : 2*(i-k)+(j-l) ≠ 0 := by omega
      nlinarith [sq_pos_of_ne_zero v]
    · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr u)]
  have eq : (2*(i-k)+(j-l))^2 + 3*(j-l)^2 =
      28*(7*m^2-5*m*(j-l)+(j-l)^2) := by rw [r]; ring
  have bound : 28 ≤ (2*(i-k)+(j-l))^2 + 3*(j-l)^2 := by omega
  exact_mod_cast bound

lemma apart (x y u v : ℝ) (a : x^2+3*y^2 ≤ 4/3) (b : u^2+3*v^2 ≤ 4/3) :
    (x-u)^2+3*(y-v)^2 ≤ 16/3 := by
  linarith [sq_nonneg (x+u), sq_nonneg (y+v)]

lemma seven : Nonempty (unitDistGraph.Coloring (Fin 7)) := by
  let X (p : ℝ × ℝ) := 5*p.1/2
  let Y (p : ℝ × ℝ) := 5*Real.sqrt 3*p.2/6
  choose i j h using fun p => cover (X p) (Y p)
  refine ⟨SimpleGraph.Coloring.mk (fun p => shade (i p) (j p)) ?_⟩
  intro p q edge same
  change (p.1-q.1)^2+(p.2-q.2)^2 = 1 at edge
  have dist : (X p-X q)^2+3*(Y p-Y q)^2 = 25/4 := by
    unfold X Y
    linear_combination 25/4 * edge + (25/12*(p.2-q.2)^2) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have t := apart _ _ _ _ (h p) (h q)
  rcases spacing _ _ _ _ same with ⟨a,b⟩|s
  · rw [a,b] at t
    linarith
  · linarith [sq_nonneg (2*(X p-X q) - (2*((i p:ℝ)-i q)+(j p-j q:ℝ))),
      sq_nonneg (2*(Y p-Y q) - (j p-j q:ℝ))]

noncomputable def wing (p : ℝ × ℝ) (s : ℝ) : ℝ × ℝ :=
  (p.1/2-s*p.2/6,p.2/2+s*p.1/6)

lemma diamond (p : ℝ × ℝ) (hp : p.1^2+p.2^2 = 3) (s : ℝ) (hs : s^2 = 3) :
    unitDistGraph.Adj (0,0) (wing p s) ∧ unitDistGraph.Adj (0,0) (wing p (-s)) ∧
    unitDistGraph.Adj p (wing p s) ∧ unitDistGraph.Adj p (wing p (-s)) ∧
    unitDistGraph.Adj (wing p s) (wing p (-s)) := by
  simp only [unitDistGraph, wing]
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals first
    | linear_combination hp/3 + ((p.1^2+p.2^2)/36)*hs
    | linear_combination hp/3 + ((p.1^2+p.2^2)/9)*hs

lemma force (a b c d : Fin 3) (h : a ≠ c) (i : a ≠ d) (j : b ≠ c)
    (k : b ≠ d) (l : c ≠ d) : a = b := by omega

lemma small :
    (∃ f : Fin 3 → ℝ × ℝ, ∀ i j : Fin 3, i ≠ j → unitDistGraph.Adj (f i) (f j)) ∧
    (∃ f : Fin 7 → ℝ × ℝ, ¬ Nonempty ((unitDistGraph.comap f).Coloring (Fin 3))) := by
  let p : ℝ × ℝ := (Real.sqrt 11/2,1/2)
  let q : ℝ × ℝ := (Real.sqrt 11/2,-1/2)
  let s := Real.sqrt 3
  have hs : s^2 = 3 := Real.sq_sqrt (by norm_num)
  have ht := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 11)
  obtain ⟨a,b,c,d,e⟩ := diamond p (by dsimp [p]; linarith) s hs
  obtain ⟨f,g,h,i,j⟩ := diamond q (by dsimp [q]; linarith) s hs
  have r : unitDistGraph.Adj p q := by norm_num [unitDistGraph,p,q]
  constructor
  · refine ⟨![(0,0),wing p s,wing p (-s)], ?_⟩
    intro u v huv
    fin_cases u <;> fin_cases v <;> try exact (huv rfl).elim
    · exact a
    · exact b
    · exact a.symm
    · exact e
    · exact b.symm
    · exact e.symm
  · let F : Fin 7 → ℝ × ℝ := ![(0,0),p,wing p s,wing p (-s),q,wing q s,wing q (-s)]
    refine ⟨F, ?_⟩
    rintro ⟨C⟩
    have t (u v : Fin 7) (z : unitDistGraph.Adj (F u) (F v)) : C u ≠ C v := C.valid z
    have m := force _ _ _ _ (t 0 2 a) (t 0 3 b) (t 1 2 c) (t 1 3 d) (t 2 3 e)
    have n := force _ _ _ _ (t 0 5 f) (t 0 6 g) (t 4 5 h) (t 4 6 i) (t 5 6 j)
    exact t 1 4 r (m.symm.trans n)

lemma gram (x y u v a b : ℝ) (h : x^2+y^2 = 1) (i : u^2+v^2 = 1)
    (j : a^2+b^2 = 1) (k : x*u+y*v = 1/2) (l : x*a+y*b = 1/2)
    (m : u*a+v*b = 1/2) : False := by
  have t : (x^2+y^2)*(u^2+v^2)*(a^2+b^2) + 2*(x*u+y*v)*(x*a+y*b)*(u*a+v*b) =
      (x^2+y^2)*(u*a+v*b)^2 + (u^2+v^2)*(x*a+y*b)^2 + (a^2+b^2)*(x*u+y*v)^2 := by ring
  rw [h,i,j,k,l,m] at t
  norm_num at t

lemma free : unitDistGraph.CliqueFree 4 := by
  classical
  intro S H
  obtain ⟨p,q,r,s,a,b,c,d,e,f,rfl⟩ := Finset.card_eq_four.mp H.card_eq
  have A := H.isClique (by simp) (by simp) a
  have B := H.isClique (by simp) (by simp) b
  have C := H.isClique (by simp) (by simp) c
  have D := H.isClique (by simp) (by simp) d
  have E := H.isClique (by simp) (by simp) e
  have F := H.isClique (by simp) (by simp) f
  simp only [unitDistGraph] at A B C D E F
  exact gram _ _ _ _ _ _ A B C (by linarith) (by linarith) (by linarith)

lemma pull {α β γ : Type} {G : SimpleGraph α} (f : β → α) (C : G.Coloring γ) :
    Nonempty ((G.comap f).Coloring γ) :=
  ⟨SimpleGraph.Coloring.mk (fun v => C (f v)) (fun h => C.valid h)⟩

end OMA.Aux_mo_472444

open OMA.Aux_mo_472444

theorem OMA.solution : type_of% @OMA.S_mo_472444.main := by
  classical
  obtain ⟨tri,F,hF⟩ := small
  obtain ⟨C⟩ := seven
  refine ⟨⟨tri,free⟩, ⟨⟨F,hF⟩,fun ⟨D⟩ => hF (pull F D)⟩,
    ⟨⟨C⟩,fun _ f => pull f C⟩, ?_, ?_⟩
  · intro V G A B k cov edges clique
    rintro ⟨a⟩ ⟨b⟩
    let f : ↥(A ∩ B) → Fin k := fun x => b ⟨x.val,x.property.2⟩
    let g : ↥(A ∩ B) → Fin k := fun x => a ⟨x.val,x.property.1⟩
    have hf : Function.Injective f := by
      intro x y he
      apply Subtype.ext
      by_contra ne
      exact b.valid (v := ⟨x.val,x.property.2⟩) (w := ⟨y.val,y.property.2⟩)
        (clique _ _ x.property y.property ne) he
    have hg : Function.Injective g := by
      intro x y he
      apply Subtype.ext
      by_contra ne
      exact a.valid (v := ⟨x.val,x.property.1⟩) (w := ⟨y.val,y.property.1⟩)
        (clique _ _ x.property y.property ne) he
    let _ := Finite.of_injective f hf
    obtain ⟨σ,hs⟩ := Equiv.Perm.exists_extending_pair f g hf hg
    let col : V → Fin k := fun v =>
      if h : v ∈ A then a ⟨v,h⟩ else σ (b ⟨v,(cov v).resolve_left h⟩)
    have ca (v : V) (h : v ∈ A) : col v = a ⟨v,h⟩ := dif_pos h
    have cb (v : V) (h : v ∈ B) : col v = σ (b ⟨v,h⟩) := by
      by_cases t : v ∈ A
      · rw [ca v t]
        exact (hs ⟨v,t,h⟩).symm
      · exact dif_neg t
    refine ⟨SimpleGraph.Coloring.mk col ?_⟩
    intro u v huv
    rcases edges u v huv with ⟨x,y⟩|⟨x,y⟩
    · rw [ca u x,ca v y]
      exact a.valid huv
    · rw [cb u x,cb v y]
      exact σ.injective.ne (b.valid huv)
  · intro n k G inst v bad
    rintro ⟨a⟩
    let S := Finset.univ.filter (fun u => G.Adj v u)
    let f : ↥S → Fin k := fun u => a ⟨u.val,(Finset.mem_filter.mp u.property).2.ne.symm⟩
    have sur : Function.Surjective f := by
      intro c
      by_contra absent
      apply bad
      let col := fun u => if h : u ≠ v then a ⟨u,h⟩ else c
      have avoid (u) (h : G.Adj v u) : col u ≠ c := by
        unfold col
        rw [dif_pos h.ne.symm]
        exact fun e => absent ⟨⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩,e⟩
      refine ⟨SimpleGraph.Coloring.mk col ?_⟩
      intro x y h
      by_cases hx : x = v
      · subst x
        rw [show col v = c from dif_neg (by simp)]
        exact (avoid y h).symm
      by_cases hy : y = v
      · subst y
        rw [show col v = c from dif_neg (by simp)]
        exact avoid x h.symm
      unfold col
      rw [dif_pos hx,dif_pos hy]
      exact a.valid h
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_surjective f sur
