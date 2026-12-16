import OMAStatements.S_mo_507499
import Mathlib

-- Problem: mo-507499
-- Upstream: https://mathoverflow.net/questions/507499
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_507499
open OMA.S_mo_507499

variable {M : ITTM} {y : Nat → Bool} {A B : StageOrder}

lemma same {a b : Cfg M} (h : a.state = b.state) (k : a.head = b.head)
    (l : ∀ i, a.tape i = true ↔ b.tape i = true) : a = b := by
  have t : a.tape = b.tape := funext fun i => Bool.eq_iff_iff.mpr (l i)
  cases a
  cases b
  simp_all

lemma agree (e : InitSeg A B) {c : A.α → Cfg M} {d : B.α → Cfg M}
    (hc : IsValidComp M y A c) (hd : IsValidComp M y B d) (x : A.α) :
    d (e.toFun x) = c x := by
  have back : ∀ {u v}, B.lt (e.toFun u) (e.toFun v) → A.lt u v := by
    intro u v h
    rcases A.trichotomy u v with h' | rfl | h'
    · exact h'
    · exact (B.irrefl _ h).elim
    · exact (B.irrefl _ (B.trans h (e.strictMono h'))).elim
  have succ : ∀ u v, IsSucc A u v ↔ IsSucc B (e.toFun u) (e.toFun v) := by
    intro u v
    constructor
    · rintro ⟨h,k⟩
      refine ⟨e.strictMono h, ?_⟩
      intro z a b
      obtain ⟨w,rfl⟩ := e.downClosed b
      exact k w (back a) (back b)
    · exact fun h => ⟨back h.1, fun w a b => h.2 _ (e.strictMono a) (e.strictMono b)⟩
  have least (O : StageOrder) (u) : ¬ O.lt u O.zero := by
    rcases O.zero_le u with rfl | h
    · exact O.irrefl _
    · exact fun k => O.irrefl _ (O.trans h k)
  induction x using A.wf.induction with
  | h x ih =>
    rcases A.zero_le x with rfl | hx
    · rcases B.zero_le (e.toFun A.zero) with h | h
      · rw [h, hd.1, hc.1]
      obtain ⟨w,hw⟩ := e.downClosed h
      rw [← hw] at h
      exact (least A w (back h)).elim
    by_cases hs : ∃ u, IsSucc A u x
    · obtain ⟨u,hu⟩ := hs
      rw [hd.2.1 _ _ ((succ u x).mp hu), hc.2.1 _ _ hu, ih u hu.1]
    have la : IsLimit A x := ⟨fun h => least A _ (h ▸ hx : A.lt A.zero A.zero),
      fun u hu => hs ⟨u,hu⟩⟩
    have lb : IsLimit B (e.toFun x) := by
      refine ⟨fun h => least B _ (h ▸ e.strictMono hx : B.lt (e.toFun A.zero) B.zero), ?_⟩
      intro z hz
      obtain ⟨w,rfl⟩ := e.downClosed hz.1
      exact la.2 w ((succ w x).mpr hz)
    obtain ⟨a,b,t⟩ := hc.2.2 x la
    obtain ⟨p,q,r⟩ := hd.2.2 _ lb
    refine same (p.trans a.symm) (q.trans b.symm) fun i => ?_
    rw [r i, t i]
    constructor
    · intro h s g
      obtain ⟨z,k,l,m⟩ := h _ (e.strictMono g)
      obtain ⟨w,rfl⟩ := e.downClosed l
      rw [ih w (back l)] at m
      refine ⟨w, ?_, back l, m⟩
      rcases A.trichotomy s w with j | j | j
      · exact Or.inr j
      · exact Or.inl j
      have n := e.strictMono j
      rcases k with k | k
      · rw [k] at n
        exact (B.irrefl _ n).elim
      · exact (B.irrefl _ (B.trans k n)).elim
    · intro h z g
      obtain ⟨s,rfl⟩ := e.downClosed g
      obtain ⟨w,k,l,m⟩ := h s (back g)
      refine ⟨e.toFun w, k.imp (congrArg _) (fun j => e.strictMono j), e.strictMono l, ?_⟩
      rwa [ih w l]

lemma uniq {c d : A.α → Cfg M} (hc : IsValidComp M y A c)
    (hd : IsValidComp M y A d) (x : A.α) : c x = d x :=
  agree (A := A) (B := A) ⟨id, fun h => h, fun {_ z} _ => ⟨z,rfl⟩⟩ hd hc x

lemma stable {c : A.α → Cfg M} {s : Nat → A.α} {l : A.α}
    (hc : IsValidComp M y A c) (hr : IsStrongRepeat M A c (s 0) (s 1))
    (hp : IsPeriodicBlockSeq A s l) (hb : RepeatsFirstBlock M A c s) :
    c l = c (s 0) ∧ ((∀ u, A.lt u (s 1) → (c u).state ≠ M.qHalt) →
      ∀ u, A.le u l → (c u).state ≠ M.qHalt) := by
  have hl : IsLimit A l := by
    constructor
    · intro h
      have g := hp.2.1 0
      rw [h] at g
      rcases A.zero_le (s 0) with k | k
      · rw [k] at g
        exact A.irrefl _ g
      · exact A.irrefl _ (A.trans k g)
    · intro u hu
      obtain ⟨n,hn⟩ := hp.2.2 u hu.1
      exact hu.2 _ hn (hp.2.1 n)
  have block (u) (a : A.le (s 0) u) (b : A.lt u l) :
      ∃ v, A.le (s 0) v ∧ A.lt v (s 1) ∧
        (c u).tape = (c v).tape ∧ (c u).state = (c v).state := by
    obtain ⟨n,hn⟩ := hp.2.2 u b
    induction n with
    | zero =>
      rcases a with h | h
      · rw [h] at hn
        exact (A.irrefl _ hn).elim
      · exact (A.irrefl _ (A.trans h hn)).elim
    | succ n ih =>
      rcases A.trichotomy u (s n) with h | h | h
      · exact ih h
      · exact (hb n).2 u (.inl h.symm) hn
      · exact (hb n).2 u (.inr h) hn
  obtain ⟨p,q,r⟩ := hc.2.2 l hl
  obtain ⟨a,b,_⟩ := hc.2.2 _ hr.1
  have eq : c l = c (s 0) := by
    refine same (p.trans a.symm) (q.trans b.symm) fun i => ?_
    rw [r i]
    constructor
    · intro h
      obtain ⟨u,k,g,m⟩ := h _ (hp.2.1 0)
      obtain ⟨v,j,d,t,_⟩ := block u k g
      cases z : (c (s 0)).tape i with
      | true => rfl
      | false => rw [t, hr.2.2.2.2 i z v j d] at m; contradiction
    · intro h u g
      obtain ⟨n,k⟩ := hp.2.2 u g
      exact ⟨s n, .inr k, hp.2.1 n, by rwa [(hb n).1]⟩
  refine ⟨eq, ?_⟩
  rintro h u (rfl | g)
  · rw [eq]
    exact h _ hr.2.2.1
  rcases A.trichotomy u (s 0) with k | k | k
  · exact h _ (A.trans k hr.2.2.1)
  · rw [k]
    exact h _ hr.2.2.1
  obtain ⟨v,_,d,_,t⟩ := block u (.inr k) g
  rw [t]
  exact h v d

lemma nextEq {x u v : A.α} (h : IsSucc A x u) (k : IsSucc A x v) : u = v := by
  rcases A.trichotomy u v with g | g | g
  · exact (k.2 _ h.1 g).elim
  · exact g
  · exact (h.2 _ k.1 g).elim

section Flash
open Omega2Plus2

def flash : Omega2Plus2 → Cfg flashMachine
  | pair _ 0 => initCfg flashMachine (fun _ => false)
  | pair _ 1 => ⟨⟨1, by decide⟩, 0, fun i => decide (i = 0)⟩
  | pair _ (_+2) => ⟨⟨2, by decide⟩, 0, fun _ => false⟩
  | top0 => ⟨flashMachine.qLim, 0, fun i => decide (i = 0)⟩
  | top1 => stepCfg flashMachine ⟨flashMachine.qLim, 0, fun i => decide (i = 0)⟩

lemma fs (a b : Nat) : IsSucc omega2Plus2Order (pair a b) (pair a (b+1)) := by
  refine ⟨.inr ⟨rfl, Nat.lt_succ_self _⟩, ?_⟩
  intro u
  cases u <;> simp [omega2Plus2Order, omega2Plus2Lt]; omega

lemma fl (a : Nat) : IsLimit omega2Plus2Order (pair (a+1) 0) := by
  refine ⟨by simp [omega2Plus2Order], ?_⟩
  rintro s ⟨h,k⟩
  cases s with
  | pair i j =>
    apply k _ (fs i j).1
    simp [omega2Plus2Order, omega2Plus2Lt] at h ⊢
    exact h
  | top0 | top1 => exact h

lemma fv : IsValidComp flashMachine (fun _ => false) omega2Plus2Order flash := by
  refine ⟨rfl, ?_, ?_⟩
  · intro s t h
    cases s with
    | pair a b =>
      rw [nextEq h (fs a b)]
      match b with
      | 0 | 1 | _+2 =>
        apply same <;> try rfl
        intro i
        cases i <;> rfl
    | top0 =>
      cases t with
      | top1 => rfl
      | _ => exact h.1.elim
    | top1 => cases t <;> exact h.1.elim
  · intro t h
    cases t with
    | pair a b =>
      cases b with
      | succ b => exact (h.2 _ (fs a b)).elim
      | zero =>
        cases a with
        | zero => exact (h.1 rfl).elim
        | succ a =>
          refine ⟨rfl,rfl,fun i => ⟨fun g => (Bool.false_ne_true g).elim, ?_⟩⟩
          intro g
          obtain ⟨u,k,l,m⟩ := g (pair a 2) (.inl (Nat.lt_succ_self _))
          cases u with
          | pair c d =>
            simp [StageOrder.le, omega2Plus2Order, omega2Plus2Lt] at k l
            have hd : 2 ≤ d := by omega
            match d with
            | 0 | 1 => omega
            | _+2 => exact (Bool.false_ne_true m).elim
          | top0 | top1 => exact l.elim
    | top0 =>
      refine ⟨rfl,rfl,fun i => ⟨?_, ?_⟩⟩
      · intro g s hs
        cases s with
        | pair a b => exact ⟨pair (a+1) 1, .inr (.inl (Nat.lt_succ_self _)), trivial, g⟩
        | top0 | top1 => exact hs.elim
      · intro g
        obtain ⟨u,_,l,m⟩ := g (pair 0 0) trivial
        cases u with
        | pair c d =>
          match d with
          | 1 => exact m
          | 0 | _+2 => exact (Bool.false_ne_true m).elim
        | top0 | top1 => exact l.elim
    | top1 =>
      apply (h.2 top0 ?_).elim
      refine ⟨trivial, ?_⟩
      intro u
      cases u <;> simp [omega2Plus2Order, omega2Plus2Lt]
end Flash

section Search
open OmegaPlus1

def run (z : Nat → Bool) : Nat → Cfg searchMachine
  | 0 => initCfg searchMachine z
  | n+1 => stepCfg searchMachine (run z n)

lemma scan (n : Nat) (h : ∀ i < n, y i ≠ true) :
    run y n = ⟨searchMachine.q0, n, y⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run, ih (fun i hi => h i (by omega))]
    have g := h n (Nat.lt_succ_self _)
    have z : y n = false := by simpa using g
    simp [stepCfg, searchMachine, z, moveHead]
    funext i
    by_cases k : i = n <;> simp [writeTape, k, z]

def fill (n : Nat) (z : Nat → Bool) : Cfg searchMachine :=
  ⟨⟨1, by decide⟩, n, z⟩

lemma filled (m n : Nat) (z : Nat → Bool) (h : run y m = fill n z) (k : Nat) :
    ∃ t, run y (m+k) = fill (n-k) t := by
  induction k with
  | zero => exact ⟨z,h⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    rw [← Nat.add_assoc, run, ht, ← Nat.sub_sub]
    exact ⟨writeTape t (n-k) true, rfl⟩

lemma output : (∀ s : Nat, ∃ u ≥ s, (run y u).tape 0 = true) ↔ ∃ n, y n = true := by
  constructor
  · intro h
    by_contra g
    obtain ⟨u,_,hu⟩ := h 0
    rw [scan u (fun i _ hi => g ⟨i,hi⟩)] at hu
    exact g ⟨0,hu⟩
  · intro h s
    let n := Nat.find h
    have hn : y n = true := Nat.find_spec h
    have start : run y (n+1) = fill (n-1) (writeTape y n true) := by
      rw [run, scan n (fun i hi => Nat.find_min h hi)]
      simp [stepCfg, searchMachine, hn, fill, moveHead]
    obtain ⟨t,ht⟩ := filled _ _ _ start (s+n)
    rw [show n-1-(s+n) = 0 by omega] at ht
    refine ⟨n+1+(s+n)+1, by omega, ?_⟩
    rw [run, ht]
    rfl

lemma ss (n : Nat) : IsSucc omegaPlus1Order (fin n) (fin (n+1)) := by
  refine ⟨Nat.lt_succ_self _, ?_⟩
  intro u
  cases u <;> simp [omegaPlus1Order, omegaPlus1Lt]

lemma search (z : Nat → Bool) :
    ∃ c : OmegaPlus1 → Cfg searchMachine,
      IsValidComp searchMachine z omegaPlus1Order c ∧
      (c top).state = searchMachine.qHalt ∧
      ((c top).tape 0 = true ↔ ∃ n, z n = true) := by
  classical
  let tape := fun i => decide (∀ s : Nat, ∃ u ≥ s, (run z u).tape i = true)
  let c : OmegaPlus1 → Cfg searchMachine
    | fin n => run z n
    | top => ⟨searchMachine.qLim, 0, tape⟩
  refine ⟨c, ⟨rfl, ?_, ?_⟩, rfl, ?_⟩
  · intro s t h
    cases s with
    | fin n => rw [nextEq h (ss n)]; rfl
    | top => exact h.1.elim
  · intro t h
    cases t with
    | fin n =>
      cases n with
      | zero => exact (h.1 rfl).elim
      | succ n => exact (h.2 _ (ss n)).elim
    | top =>
      refine ⟨rfl,rfl,fun i => ?_⟩
      change tape i = true ↔ _
      simp only [tape, decide_eq_true_eq]
      constructor
      · intro g s hs
        cases s with
        | top => exact hs.elim
        | fin n =>
          obtain ⟨u,k,m⟩ := g n
          exact ⟨fin u, (Nat.eq_or_lt_of_le k).imp (congrArg fin) id, trivial, m⟩
      · intro g n
        obtain ⟨u,k,l,m⟩ := g (fin n) trivial
        cases u with
        | top => exact l.elim
        | fin j =>
          refine ⟨j, ?_, m⟩
          simp [StageOrder.le, omegaPlus1Order, omegaPlus1Lt] at k
          omega
  · change tape 0 = true ↔ _
    simp only [tape, decide_eq_true_eq]
    exact output

end Search
end OMA.Aux_mo_507499

open OMA.Aux_mo_507499
theorem OMA.solution : type_of% @OMA.S_mo_507499.main := by
  refine ⟨fun _ _ _ _ _ h k => uniq h k, fun _ _ _ _ e _ _ h k => agree e h k,
    fun _ _ _ _ _ _ h r p b => stable h r p b,
    ⟨flash, fv, fl 0, fl 1, rfl, rfl⟩, ?_, ?_, search⟩
  · rintro M y A t P ⟨c,h⟩
    constructor
    · rintro ⟨d,k,p⟩ f g
      rwa [uniq g k t]
    · exact fun g => ⟨c,h,g c h⟩
  · intro M y A h
    constructor
    · rintro ⟨c,hc,t,ht⟩ d ⟨hd,s,l,r,p,b,g,k⟩
      rw [uniq hc hd t] at ht
      exact (stable hd r p b).2 g t (k t) ht
    · intro g
      rcases h with h | ⟨c,k⟩
      · exact h
      · exact (g c k).elim
