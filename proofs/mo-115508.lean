import OMAStatements.S_mo_115508
import Mathlib

-- Problem: mo-115508
-- Upstream: https://mathoverflow.net/questions/115508
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_115508
open OMA.S_mo_115508 Vertex
universe w u v
variable {k : Type w} [CommRing k] {V : ModuleCat.{w} k} (p : V)
 (d : V →ₗ[k] V) (P : ℤ → V →ₗ[k] V)

theorem compDeg (hp : P 0 p = p) :
 ∀ X Y Z n m (f : triangleHom V X Y) (g : triangleHom V Y Z),
 (triangle V p d P).InDegree n f → (triangle V p d P).InDegree m g →
 (triangle V p d P).InDegree (n+m) (triangleComp p X Y Z f g) := by
   intro X Y Z n m f g hf hg
   cases X <;> cases Y <;> cases Z <;>
     simp only [map_zero, DgData.InDegree, triangle, triangleComp, triangleHom, degreeZero] at hf hg ⊢ <;>
     split_ifs at hf hg <;> (try simp only [LinearMap.zero_apply] at hf hg) <;> (try subst n) <;> (try subst m) <;> (try subst f) <;> (try subst g) <;> simp [*]

theorem leib (hd : d p = 0) :
 ∀ X Y Z m (f : triangleHom V X Y) (g : triangleHom V Y Z),
 (triangle V p d P).InDegree m g →
 (triangle V p d P).d X Z (triangleComp p X Y Z f g) =
 triangleComp p X Y Z f ((triangle V p d P).d Y Z g) +
 (if Even m then (1 : k) else -1) • triangleComp p X Y Z ((triangle V p d P).d X Y f) g := by
   intro X Y Z m f g hg
   cases X <;> cases Y <;> cases Z <;>
     simp [DgData.InDegree, triangle, triangleComp, triangleHom, degreeZero, hd] at hg ⊢
   split_ifs at hg <;> (try subst m) <;> simp_all
   rw [← hg]
   simp

theorem basic (hp : P 0 p = p) (hd : d p = 0)
 (orth : ∀ n m x, P n (P m x) = if n = m then P m x else 0)
 (dec : ∀ x, P 0 x + P (-1) x = x)
 (sq : ∀ x, d (d x) = 0)
 (deg : ∀ n x, P n x = x → P (n+1) (d x) = d x) :
 (triangle V p d P).Valid where
 project := by
   intro X Y n m x
   cases X <;> cases Y <;> simp [triangle, degreeZero, orth] <;> split_ifs <;> simp_all
 decompose := by
   intro X Y x
   refine ⟨{0,-1}, ?_⟩
   cases X <;> cases Y <;> simp [triangle, degreeZero, dec]
 d_sq := by
   intro X Y x
   cases X <;> cases Y <;> simp [triangle, sq]
 d_degree := by
   intro X Y n x
   cases X <;> cases Y <;> simp [DgData.InDegree, triangle]
   exact deg n x
 id_degree := by intro X; cases X <;> simp [DgData.InDegree, triangle, degreeZero]
 id_closed := by intro X; cases X <;> simp [triangle]
 id_comp := by
   intro X Y f
   cases X <;> cases Y <;> simp [triangle, triangleComp, triangleId, triangleHom]
 comp_id := by
   intro X Y f
   cases X <;> cases Y <;> simp [triangle, triangleComp, triangleId, triangleHom]
 assoc := by
   intro W X Y Z f g h
   cases W <;> cases X <;> cases Y <;> cases Z <;>
     simp [triangle, triangleComp, triangleHom, smul_smul, mul_comm, mul_left_comm]
 add_comp := by
   intro X Y Z f g h
   cases X <;> cases Y <;> cases Z <;>
     simp [triangle, triangleComp, triangleHom, mul_add, add_smul, smul_add]
 comp_add := by
   intro X Y Z f g h
   cases X <;> cases Y <;> cases Z <;>
     simp [triangle, triangleComp, triangleHom, add_mul, add_smul, smul_add]
 smul_comp := by
   intro X Y Z r f g
   cases X <;> cases Y <;> cases Z <;>
     simp [triangle, triangleComp, triangleHom, smul_smul, mul_comm, mul_left_comm]
 comp_smul := by
   intro X Y Z r f g
   cases X <;> cases Y <;> cases Z <;>
     simp [triangle, triangleComp, triangleHom, smul_smul, mul_comm, mul_left_comm]
 comp_degree := compDeg p d P hp
 leibniz := leib p d P hd

theorem validC : (chain k).Valid := by
  apply basic
  · simp [degreeZero]
  · simp
  · intro n m x
    simp [degreeZero]
    split_ifs <;> simp_all
  · simp [degreeZero]
  · simp
  · simp

theorem validR : (resolution k).Valid := by
  apply basic
  · rfl
  · rfl
  · intro n m x
    simp [resProj]
    split_ifs <;> simp_all
  · intro x
    simp [resProj]
  · intro x
    rfl
  · intro n x hx
    rw [← hx]
    simp [resProj, resD]
    split_ifs <;> first | rfl | simp_all <;> intros <;> rfl

variable {W : ModuleCat.{w} k} (q : W) (e : W →ₗ[k] W) (Q : ℤ → W →ₗ[k] W)

def betweenHom (L : V →ₗ[k] W) : (X Y : Vertex) →
    triangleHom V X Y →ₗ[k] triangleHom W X Y
 | .zero, .two => L
 | .zero, .zero | .one, .one | .two, .two | .zero, .one | .one, .two => LinearMap.id
 | .one, .zero | .two, .zero | .two, .one => 0

def between (L : V →ₗ[k] W) (lp : L p = q) (ld : ∀ x, L (d x) = e (L x))
    (lP : ∀ n x, L (P n x) = Q n (L x)) :
    DgMap (triangle V p d P) (triangle W q e Q) where
 obj := id
 hom := betweenHom L
 map_id := by intro X; cases X <;> rfl
 map_comp := by
   intro X Y Z f g
   cases X <;> cases Y <;> cases Z <;>
     simp [triangle, triangleComp, triangleHom, betweenHom, lp]
 map_d := by
   intro X Y f
   cases X <;> cases Y <;> simp [triangle, betweenHom, ld]
 map_proj := by
   intro X Y n f
   cases X <;> cases Y <;> simp [triangle, betweenHom, lP]

def aug : DgMap (resolution k) (chain k) :=
  between _ _ _ _ _ _ (LinearMap.fst k k (k × k)) rfl (by intro x; rfl)
    (by intro n x; simp [degreeZero, resProj]; split_ifs <;> rfl)

def incL : k →ₗ[k] ResHom k where
  toFun x := (x,0,0)
  map_add' := by simp
  map_smul' := by simp

def inc : DgMap (chain k) (resolution k) :=
  between _ _ _ _ _ _ incL rfl (by intro x; rfl)
    (by intro n x; simp [degreeZero, resProj, incL]; split_ifs <;> rfl)

def contractL : ResHom k →ₗ[k] ResHom k where
  toFun x := (0,0,x.2.1)
  map_add' := by simp
  map_smul' := by simp

def contract : ∀ X Y, (resolution k).Hom X Y →ₗ[k] (resolution k).Hom X Y
 | .zero, .two => contractL
 | _, _ => 0

theorem retract : HomRetract (chain k) (resolution k) aug inc := by
  refine ⟨fun _ => rfl, ?_, contract, ?_, ?_⟩
  · intro X Y x
    cases X <;> cases Y <;> rfl
  · intro X Y n x hx
    rw [← show (resolution k).proj X Y n x = x from hx]
    cases X <;> cases Y <;> simp [DgData.InDegree, contract, resolution, triangle, contractL, resProj]
    split_ifs <;> first | rfl | omega
  · intro X Y x
    cases X <;> cases Y <;>
      simp [aug, inc, between, betweenHom, incL, contract, contractL, resolution, chain,
        triangle, triangleHom, resD]
    all_goals try exact sub_self x
    change (x : k × k × k) - (x.1,0,0) = (0,x.2)
    obtain ⟨a,b,c⟩ := x
    simp

variable {B : DgData.{w,u,v} k}

def readMap (F : DgMap (resolution k) B) : CoherentDiagram B where
 X := F.obj
 a := F.hom _ _ arrowA
 b := F.hom _ _ arrowB
 c := F.hom _ _ arrowC
 h := F.hom _ _ arrowH
 deg_a := by unfold DgData.InDegree; rw [← F.map_proj]; rfl
 deg_b := by unfold DgData.InDegree; rw [← F.map_proj]; rfl
 deg_c := by unfold DgData.InDegree; rw [← F.map_proj]; rfl
 deg_h := by unfold DgData.InDegree; rw [← F.map_proj]; rfl
 closed_a := by rw [← F.map_d]; exact map_zero _
 closed_b := by rw [← F.map_d]; exact map_zero _
 closed_c := by rw [← F.map_d]; exact map_zero _
 dh := by
   rw [← F.map_d, ← F.map_comp, ← map_sub]
   apply congrArg
   simp [resolution, triangle, triangleComp, arrowA, arrowB, arrowC, arrowH, resD]

variable (D : CoherentDiagram B)

def spanL {M : ModuleCat.{v} k} (a : M) : k →ₗ[k] M where
 toFun x := x • a
 map_add' := by simp [add_smul]
 map_smul' := by simp [mul_smul]

def longL : ResHom k →ₗ[k] B.Hom (D.X .zero) (D.X .two) where
 toFun x := x.1 • B.comp D.a D.b + x.2.1 • (B.comp D.a D.b - D.c) + x.2.2 • D.h
 map_add' := by intros; simp [add_smul]; abel
 map_smul' := by intros; simp [smul_add, mul_smul]

def extendHom : ∀ X Y, (resolution k).Hom X Y →ₗ[k] B.Hom (D.X X) (D.X Y) := by
  intro X Y
  cases X <;> cases Y
  · exact spanL (B.idn _)
  · exact spanL D.a
  · exact longL D
  · exact 0
  · exact spanL (B.idn _)
  · exact spanL D.b
  · exact 0
  · exact 0
  · exact spanL (B.idn _)

variable (ok : B.Valid)
include ok

theorem zleft {X Y Z : B.Obj} (g : B.Hom Y Z) : B.comp (0 : B.Hom X Y) g = 0 := by
  simpa using ok.smul_comp X Y Z 0 0 g

theorem zright {X Y Z : B.Obj} (f : B.Hom X Y) : B.comp f (0 : B.Hom Y Z) = 0 := by
  simpa using ok.comp_smul X Y Z 0 f 0

theorem projEq {X Y : B.Obj} {m : ℤ} {x : B.Hom X Y} (hx : B.InDegree m x) (n : ℤ) :
    B.proj X Y n x = if n = m then x else 0 := by
  simpa [show B.proj X Y m x = x from hx] using ok.project X Y n m x

theorem prodDeg : B.InDegree 0 (B.comp D.a D.b) :=
  ok.comp_degree _ _ _ 0 0 _ _ D.deg_a D.deg_b

theorem prodClosed : B.d _ _ (B.comp D.a D.b) = 0 := by
  rw [ok.leibniz _ _ _ _ _ _ D.deg_b, D.closed_a, D.closed_b, zleft ok, zright ok]
  simp

theorem extCompzero : ∀ Y Z (f : (resolution k).Hom zero Y) (g : (resolution k).Hom Y Z),
    extendHom D zero Z ((resolution k).comp f g) =
    B.comp (extendHom D zero Y f) (extendHom D Y Z g) := by
  intro Y Z f g
  cases Y <;> cases Z <;>
    dsimp only [extendHom, resolution, triangle, triangleComp] <;>
    simp [spanL,
      ok.smul_comp, ok.comp_smul, ok.id_comp, ok.comp_id, zright ok,
      smul_smul, mul_comm]
  simp [longL]

theorem extCompone : ∀ Y Z (f : (resolution k).Hom one Y) (g : (resolution k).Hom Y Z),
    extendHom D one Z ((resolution k).comp f g) =
    B.comp (extendHom D one Y f) (extendHom D Y Z g) := by
  intro Y Z f g
  cases Y <;> cases Z <;>
    dsimp only [extendHom, resolution, triangle, triangleComp] <;>
    simp [spanL,
      ok.smul_comp, ok.comp_smul, ok.id_comp, ok.comp_id, zleft ok, zright ok,
      smul_smul, mul_comm]


theorem extComptwo : ∀ Y Z (f : (resolution k).Hom two Y) (g : (resolution k).Hom Y Z),
    extendHom D two Z ((resolution k).comp f g) =
    B.comp (extendHom D two Y f) (extendHom D Y Z g) := by
  intro Y Z f g
  cases Y <;> cases Z <;>
    dsimp only [extendHom, resolution, triangle, triangleComp] <;>
    simp [spanL,
      ok.smul_comp, ok.comp_smul, ok.id_comp, ok.comp_id, zleft ok,
      smul_smul, mul_comm]


theorem extD : ∀ X Y (f : (resolution k).Hom X Y),
    extendHom D X Y ((resolution k).d X Y f) = B.d _ _ (extendHom D X Y f) := by

   intro X Y f
   cases X <;> cases Y <;>
     simp [resolution, triangle, extendHom, spanL, longL, resD, ok.id_closed,
       D.closed_a, D.closed_b, D.closed_c, D.dh, prodClosed D ok]

theorem extP : ∀ X Y n (f : (resolution k).Hom X Y),
    extendHom D X Y ((resolution k).proj X Y n f) = B.proj _ _ n (extendHom D X Y f) := by

   intro X Y n f
   cases X <;> cases Y <;>
     simp [resolution, triangle, extendHom, spanL, longL, degreeZero, resProj,
       projEq ok (ok.id_degree _), projEq ok D.deg_a, projEq ok D.deg_b,
       projEq ok D.deg_c, projEq ok D.deg_h, projEq ok (prodDeg D ok)] <;>
     split_ifs <;> simp
   omega

def extend (okB : B.Valid) : DgMap (resolution k) B where
 obj := D.X
 hom := extendHom D
 map_id := by
   intro X
   cases X <;> simp [resolution, triangle, triangleId, extendHom, spanL]
 map_comp := by
   intro X
   cases X
   · exact extCompzero D okB
   · exact extCompone D okB
   · exact extComptwo D okB
 map_d := extD D okB
 map_proj := extP D okB

omit ok in
theorem recoverLong (F : DgMap (resolution k) B) (x : ResHom k) :
    longL (readMap F) x = F.hom .zero .two x := by
  change x.1 • B.comp (F.hom _ _ arrowA) (F.hom _ _ arrowB) +
    x.2.1 • (B.comp (F.hom _ _ arrowA) (F.hom _ _ arrowB) - F.hom _ _ arrowC) +
    x.2.2 • F.hom _ _ arrowH = _
  rw [← F.map_comp, ← map_sub, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
  apply congrArg
  obtain ⟨a,b,c⟩ := x
  simp [resolution, triangle, triangleComp, arrowA, arrowB, arrowC, arrowH]

omit ok in
theorem spanRecover {M : ModuleCat.{v} k} (L : k →ₗ[k] M) (x : k) :
    spanL (L 1) x = L x := by
  change x • L 1 = _
  rw [← map_smul]
  simp

omit ok in
theorem sameMap (F G : DgMap (resolution k) B) (h : F.obj = G.obj)
    (hh : HEq F.hom G.hom) : F = G := by
  cases F
  cases G
  cases h
  cases eq_of_heq hh
  rfl

theorem recover (F : DgMap (resolution k) B) : extend (readMap F) ok = F := by
  have he : extendHom (readMap F) = F.hom := by
    funext X Y
    apply LinearMap.ext
    intro x
    cases X <;> cases Y
    all_goals try exact recoverLong F x
    all_goals try exact (map_zero (F.hom .one .zero)).symm
    all_goals try exact (map_zero (F.hom .two .zero)).symm
    all_goals try exact (map_zero (F.hom .two .one)).symm
    all_goals
      first
      | exact spanRecover (F.hom .zero .one) x
      | exact spanRecover (F.hom .one .two) x
      | simp only [extendHom, readMap, ← F.map_id]
        apply spanRecover
  exact sameMap _ _ rfl (heq_of_eq he)

theorem rebuild : readMap (extend D ok) = D := by
  have ha : spanL D.a 1 = D.a := one_smul k D.a
  have hb : spanL D.b 1 = D.b := one_smul k D.b
  have hc : longL D (1,-1,0) = D.c := by simp [longL, sub_eq_add_neg, add_assoc]
  have hh : longL D (0,0,1) = D.h := by simp [longL]
  cases D
  simp only [readMap, extend, extendHom, arrowA, arrowB, arrowC, arrowH] at *
  simp
  exact ⟨ha,hb,hc,hh⟩

end OMA.Aux_mo_115508

open OMA.Aux_mo_115508

theorem OMA.solution : type_of% @OMA.S_mo_115508.main := by
  intro k inst
  refine ⟨validC, validR, ⟨aug, inc, fun _ => rfl, fun _ => rfl,
    HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, retract⟩, ?_⟩
  intro B ok
  refine ⟨⟨readMap, fun D => extend D ok, recover ok, fun D => rebuild D ok⟩, ?_⟩
  intro F
  exact ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
