import OMAStatements.S_mo_266843
import Mathlib

-- Problem: mo-266843
-- Upstream: https://mathoverflow.net/questions/266843
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_266843.main := by
  constructor
  · intro R B C D L i j ar mr ab mb ac mc ad md al sm p q f g a b c d
      assoc ident dist _ idD sa smul pa pm qa qm fa fm ga gm compat lift uniq units
      aa am ba ab' ca cm dc cd
      P plus act
    have ai : Function.Injective a := Function.LeftInverse.injective ba
    have ci : Function.Injective c := Function.LeftInverse.injective dc
    have ha (x) : sm x (b j) = b x := ai (by rw [am, ab', idD, ab'])
    have hc (x) : sm x (d j) = d x := ci (by rw [cm, cd, idD, cd])
    obtain ⟨v,w,vw,wv,gv,gw⟩ := units (c (b j)) (a (d j))
      (by rw [← am, hc, dc, ab']) (by rw [← cm, ha, ba, cd])
    let F : R → P := fun r => ⟨(p r, mc (q r) v, sm (f (p r)) (b j)),
      by simp only [am, ab', idD, gm, gv, cm, compat, and_self]⟩
    refine ⟨F, ?_, ?_, ?_, ?_⟩
    · intro r t
      apply Subtype.ext
      simp only [F, plus, pa, qa, dist, fa, sa]
    · intro r t
      apply Subtype.ext
      simp only [F, act, pm, qm, assoc, fm, smul]
    · intro r t h
      apply uniq
      · exact congrArg (fun s : P => s.val.1) h
      · have hh : mc (q r) v = mc (q t) v := congrArg (fun s : P => s.val.2.1) h
        simpa only [assoc, vw, ident] using congrArg (fun x => mc x w) hh
    · rintro ⟨⟨x,y,z⟩,hx,hy⟩
      change f x = a z at hx
      change g y = c z at hy
      obtain ⟨r,hr,ht⟩ := lift x (mc y w) (by rw [gm, gw, hy, ← am, hc, dc, hx])
      exact ⟨r, Subtype.ext (by simp only [F, hr, ht, assoc, wv, ident, hx, ha, ba])⟩
  · intro A z i a m l u az assoc comm ident zero dist inv
      FS T poly addS conv branch addR mulR act₁ act₂ plus act C₁ C₂ glue
    have zl (x) : m z x = z := by rw [comm, zero]
    have il (x) : m i x = x := by rw [comm, ident]
    have cancel (x) : m u (m l x) = x := by rw [← assoc, comm u l, inv, il]
    have cancel' (x) : m l (m u x) = x := by rw [← assoc, inv, il]
    have swap (x y t) : m x (m y t) = m y (m x t) := by
      rw [← assoc, comm x y, assoc]
    let Z : Nat → A := fun _ => z
    let E : Nat → A := fun k => if k = 0 then i else z
    have fz : FS Z := ⟨0, fun _ _ => rfl⟩
    have fe : FS E := ⟨1, fun k hk => if_neg (by omega)⟩
    let S (x : A) (f : Nat → A) := fun k => m x (f k)
    have fs (x f) (h : FS f) : FS (S x f) := by
      obtain ⟨n,hn⟩ := h
      exact ⟨n, fun k hk => by simp only [S, hn k hk, zero]⟩
    have cv (f g : Nat → A) (k) : m l (conv f g k) = conv f (S l g) k := by
      have aux (js : List Nat) (x : A) :
          m l (js.foldl (fun acc j => a acc (m (f j) (g (k-j)))) x) =
          js.foldl (fun acc j => a acc (m (f j) (S l g (k-j)))) (m l x) := by
        induction js generalizing x with
        | nil => rfl
        | cons j js ih => rw [List.foldl_cons, List.foldl_cons, ih, dist, swap l (f j)]
      simpa only [zero] using aux (List.range (k+1)) z
    have br (x f y g) : S l (branch x f y g) = branch x f (m l y) (S l g) := by
      funext k
      cases k <;> simp only [S, branch, dist, swap l x, assoc, cv]
    have det (x y b c : A) (h₁ : m x b = i) (h₂ : m x c = z)
        (h₃ : m y b = z) (h₄ : m y c = i) : i = z := by
      have hh : m (m x b) (m y c) = m (m y b) (m x c) := by
        rw [assoc, swap b y, swap x y, assoc y b, swap b x]
      rwa [h₁, h₂, h₃, h₄, ident, zero] at hh
    let F : T → T × T := fun r => ((m l r.1, S l r.2.1, Z), (r.1, r.2.2, Z))
    refine ⟨⟨F, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro r hr
      refine ⟨⟨fs l _ hr.1, fz⟩, ⟨hr.2, fz⟩, ?_⟩
      intro n
      rw [sub_zero]
      match n with
      | .ofNat 0 => rfl
      | .ofNat (_+1) | .negSucc _ => exact (zero l).symm
    · intro r t
      simp only [F, addR, plus, addS, S, Z, dist, az]
    · intro r t
      simp only [F, mulR, act, act₁, act₂, br, swap l r.1, Z, zero]
    · rintro ⟨x,f,g⟩ ⟨y,h,k⟩ H
      simp only [F, T, Prod.mk.injEq] at H
      have eq : f = h := by
        funext n
        simpa only [S, cancel] using congrArg (m u) (congrFun H.1.2.1 n)
      exact Prod.ext H.2.1 (Prod.ext eq H.2.2.1)
    · rintro ⟨⟨x,f,g⟩,y,h,k⟩ hp hq hg
      have eq (n) := hg n
      simp only [sub_zero] at eq
      have ex : x = m l y := eq 0
      have eg : g = Z := funext fun n => (eq (.ofNat (n+1))).trans (zero l)
      have ek : k = Z := by
        funext n
        have hh : z = m l (k n) := eq (.negSucc n)
        exact (cancel _).symm.trans ((congrArg (m u) hh.symm).trans (zero u))
      refine ⟨(y,S u f,h), ⟨fs u _ hp.1,hq.1⟩, ?_⟩
      simp only [F, S, cancel', ex, eg, ek]
    · rintro ne ⟨e,_,_,ge,gen⟩
      have h₁ : e.1.1 = z := (ge 0).trans (zero l)
      have h₂ : e.2.1 = z := by
        have h : z = m l e.2.1 := by
          have hh := ge (-1)
          rw [sub_self] at hh
          exact hh
        exact (cancel _).symm.trans ((congrArg (m u) h.symm).trans (zero u))
      have gl (f g : Nat → A) : glue (-1) ((z,f,Z),(z,g,Z)) := by
        intro n
        match n with
        | .ofNat 0 | .ofNat (_+1) | .negSucc 0 | .negSucc (_+1) => exact (zero l).symm
      obtain ⟨r,_,hr⟩ := gen _ ⟨fe,fz⟩ ⟨fz,fz⟩ (gl E Z)
      obtain ⟨t,_,ht⟩ := gen _ ⟨fz,fz⟩ ⟨fe,fz⟩ (gl Z E)
      let X (s : T × T) := s.1.2.1 0
      let Y (s : T × T) := s.2.2.1 0
      apply ne
      apply det r.1 t.1 (e.1.2.1 0) (e.2.2.1 0)
      · simpa only [X, act, act₁, branch, h₁, zl, az, zero, E, if_true] using congrArg X hr
      · simpa only [Y, act, act₂, branch, h₂, zl, az, zero, Z] using congrArg Y hr
      · simpa only [X, act, act₁, branch, h₁, zl, az, zero, Z] using congrArg X ht
      · simpa only [Y, act, act₂, branch, h₂, zl, az, zero, E, if_true] using congrArg Y ht
    · rintro ne ⟨e,_,_,_,gen⟩
      have g₁ : glue 1 ((z,Z,S l E),(i,Z,Z)) := by
        intro n
        match n with
        | .ofNat 0 | .negSucc _ => exact (zero l).symm
        | .ofNat 1 => rfl
        | .ofNat (k+2) => rw [show Int.ofNat (k+2) - 1 = Int.ofNat (k+1) by change (↑(k+2 : Nat) : Int) - 1 = ↑(k+1 : Nat); omega]; rfl
      have g₂ : glue 1 ((m l i,Z,Z),(z,Z,E)) := by
        intro n
        match n with
        | .ofNat 0 => rfl
        | .ofNat 1 | .negSucc _ => exact (zero l).symm
        | .ofNat (k+2) => rw [show Int.ofNat (k+2) - 1 = Int.ofNat (k+1) by change (↑(k+2 : Nat) : Int) - 1 = ↑(k+1 : Nat); omega]; exact (zero l).symm
      obtain ⟨r,_,hr⟩ := gen _ ⟨fz,fs l _ fe⟩ ⟨fz,fz⟩ g₁
      obtain ⟨t,_,ht⟩ := gen _ ⟨fz,fz⟩ ⟨fz,fe⟩ g₂
      let X (s : T × T) := s.2.1
      let Y (s : T × T) := s.2.2.2 0
      exact ne (det r.1 t.1 e.2.1 (e.2.2.2 0) (congrArg X hr) (congrArg Y hr)
        (congrArg X ht) (congrArg Y ht))
