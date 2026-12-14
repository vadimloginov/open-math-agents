import OMAStatements.S_mo_218560
import Mathlib

-- Problem: mo-218560
-- Upstream: https://mathoverflow.net/questions/218560
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_218560
open OMA.S_mo_218560

-- Each force lemma determines one sign from the other two in a noABA constraint.
-- In the case analysis below, b indices number four-subsets in lexicographic
-- order starting at one. Only subsets containing label 8 are needed.
theorem branch {x : Bool} (f : x = true → False) (g : x = false → False) : False :=
  by cases x <;> first | exact g rfl | exact f rfl

theorem force0 {x y z : Bool} (p : noABA x y z)
    (h0 : x = true) (h2 : z = true) : y = true := by
  revert p
  subst_vars
  cases y <;> simp [noABA]

theorem force1 {x y z : Bool} (p : noABA (!x) y (!z))
    (h0 : x = true) (h1 : y = true) : z = false := by
  revert p
  subst_vars
  cases z <;> simp [noABA]

theorem force2 {x y z : Bool} (p : noABA (!x) y (!z))
    (h0 : x = true) (h2 : z = true) : y = false := by
  revert p
  subst_vars
  cases y <;> simp [noABA]

theorem force3 {x y z : Bool} (p : noABA x y z)
    (h1 : y = true) (h2 : z = false) : x = true := by
  revert p
  subst_vars
  cases x <;> simp [noABA]

theorem force4 {x y z : Bool} (p : noABA x y z)
    (h0 : x = true) (h1 : y = false) : z = false := by
  revert p
  subst_vars
  cases z <;> simp [noABA]

theorem force5 {x y z : Bool} (p : noABA (!x) (!y) (!z))
    (h1 : y = false) (h2 : z = true) : x = false := by
  revert p
  subst_vars
  cases x <;> simp [noABA]

theorem force6 {x y z : Bool} (p : noABA (!x) (!y) (!z))
    (h0 : x = true) (h2 : z = true) : y = true := by
  revert p
  subst_vars
  cases y <;> simp [noABA]

theorem force7 {x y z : Bool} (p : noABA (!x) (!y) (!z))
    (h1 : y = true) (h2 : z = false) : x = true := by
  revert p
  subst_vars
  cases x <;> simp [noABA]

theorem force8 {x y z : Bool} (p : noABA x y z)
    (h0 : x = false) (h1 : y = true) : z = true := by
  revert p
  subst_vars
  cases z <;> simp [noABA]

theorem force9 {x y z : Bool} (p : noABA x y z)
    (h1 : y = false) (h2 : z = true) : x = false := by
  revert p
  subst_vars
  cases x <;> simp [noABA]

theorem force10 {x y z : Bool} (p : noABA x (!y) (!z))
    (h0 : x = true) (h2 : z = false) : y = false := by
  revert p
  subst_vars
  cases y <;> simp [noABA]

theorem force11 {x y z : Bool} (p : noABA (!x) (!y) (!z))
    (h0 : x = false) (h1 : y = true) : z = true := by
  revert p
  subst_vars
  cases z <;> simp [noABA]

theorem force12 {x y z : Bool} (p : noABA x y z)
    (h0 : x = false) (h2 : z = false) : y = false := by
  revert p
  subst_vars
  cases y <;> simp [noABA]

theorem force13 {x y z : Bool} (p : noABA (!x) (!y) z)
    (h1 : y = true) (h2 : z = true) : x = true := by
  revert p
  subst_vars
  cases x <;> simp [noABA]

theorem force14 {x y z : Bool} (p : noABA (!x) (!y) (!z))
    (h0 : x = true) (h1 : y = false) : z = false := by
  revert p
  subst_vars
  cases z <;> simp [noABA]

theorem force15 {x y z : Bool} (p : noABA (!x) (!y) z)
    (h0 : x = true) (h2 : z = false) : y = true := by
  revert p
  subst_vars
  cases y <;> simp [noABA]

theorem force16 {x y z : Bool} (p : noABA x (!y) (!z))
    (h0 : x = true) (h1 : y = true) : z = true := by
  revert p
  subst_vars
  cases z <;> simp [noABA]

theorem force17 {x y z : Bool} (p : noABA (!x) y (!z))
    (h1 : y = true) (h2 : z = true) : x = false := by
  revert p
  subst_vars
  cases x <;> simp [noABA]

theorem force18 {x y z : Bool} (p : noABA (!x) (!y) z)
    (h0 : x = false) (h1 : y = true) : z = false := by
  revert p
  subst_vars
  cases z <;> simp [noABA]

theorem force19 {x y z : Bool} (p : noABA x (!y) (!z))
    (h0 : x = false) (h2 : z = true) : y = true := by
  revert p
  subst_vars
  cases y <;> simp [noABA]

theorem force20 {x y z : Bool} (p : noABA (!x) (!y) (!z))
    (h0 : x = false) (h2 : z = false) : y = false := by
  revert p
  subst_vars
  cases y <;> simp [noABA]

theorem force21 {x y z : Bool} (p : noABA (!x) (!y) z)
    (h1 : y = false) (h2 : z = false) : x = false := by
  revert p
  subst_vars
  cases x <;> simp [noABA]

theorem force22 {x y z : Bool} (p : noABA (!x) y (!z))
    (h1 : y = false) (h2 : z = false) : x = true := by
  revert p
  subst_vars
  cases x <;> simp [noABA]

theorem force23 {x y z : Bool} (p : noABA x (!y) (!z))
    (h1 : y = true) (h2 : z = false) : x = false := by
  revert p
  subst_vars
  cases x <;> simp [noABA]

theorem force24 {x y z : Bool} (p : noABA x (!y) (!z))
    (h0 : x = false) (h1 : y = false) : z = false := by
  revert p
  subst_vars
  cases z <;> simp [noABA]

theorem force25 {x y z : Bool} (p : noABA (!x) (!y) z)
    (h0 : x = false) (h2 : z = true) : y = false := by
  revert p
  subst_vars
  cases y <;> simp [noABA]

theorem step0 {b6 b11 b18 b20 b21 b26 b30 b33 b35 b40 b43 b45 b46 b49 b51 b54 b55 b56 b61 b71 b78 b81 b95 b98 b100 b101 b106 b107 b109 b110 b111 b114 b116 b117 b119 b120 b121 b123 b124 b125 b126 : Bool}
    (p2 : noABA (!b98) (!b43) (!b33))
    (p3 : noABA b21 b71 b81)
    (p4 : noABA (!b100) b45 (!b26))
    (p5 : noABA b35 b45 b54)
    (p9 : noABA b107 b117 b125)
    (p10 : noABA b6 b61 b71)
    (p11 : noABA b21 b46 b56)
    (p12 : noABA b81 b120 b121)
    (p14 : noABA b71 (!b21) (!b6))
    (p15 : noABA (!b125) (!b111) b106)
    (p19 : noABA b95 b114 b117)
    (p22 : noABA b6 b11 b20)
    (p23 : noABA b6 b18 b21)
    (p25 : noABA b35 b100 b111)
    (p26 : noABA b43 b78 b119)
    (p29 : noABA b30 b40 b49)
    (p30 : noABA b20 b35 b54)
    (p32 : noABA b6 b26 b35)
    (p33 : noABA (!b51) (!b35) (!b30))
    (p34 : noABA b46 b117 b121)
    (p36 : noABA b26 b100 b101)
    (p42 : noABA b117 (!b101) (!b95))
    (p43 : noABA (!b121) (!b56) b46)
    (p44 : noABA b18 b20 b21)
    (p47 : noABA (!b116) (!b106) (!b100))
    (p48 : noABA (!b124) b117 (!b114))
    (p50 : noABA b55 b120 b126)
    (p52 : noABA (!b110) (!b55) (!b33))
    (p53 : noABA b101 b107 b110)
    (p55 : noABA b78 b98 b120)
    (p59 : noABA b11 b45 b46)
    (p61 : noABA (!b116) (!b51) (!b40))
    (p62 : noABA b51 b123 b125)
    (p63 : noABA (!b126) (!b110) (!b109))
    (e78 : b78 = false)
    (e61 : b61 = false)
    (e49 : b49 = false)
    (e54 : b54 = true)
    (e98 : b98 = true)
    (e100 : b100 = true)
    (e109 : b109 = true)
    (e119 : b119 = true)
    (e123 : b123 = true)
    (e124 : b124 = true)
    : False := by
  have e43 := force9 p26 e78 e119
  have e33 := force14 p2 e98 e43
  have e120 := force8 p55 e78 e98
  exact branch (x := b35)
    (fun e35 => (by
      have e45 := force0 p5 e35 e54
      have e26 := force1 p4 e100 e45
      have e6 := force9 p32 e26 e35
      have e101 := force8 p36 e26 e100
      exact branch (x := b110)
        (fun e110 => (by
          exact branch (x := b117)
            (fun e117 => (by
              have e95 := force16 p42 e117 e101
              have e114 := force0 p19 e95 e117
              exact Bool.noConfusion (e124.symm.trans (force17 p48 e117 e114))))
            (fun e117 => (by
              exact branch (x := b121)
                (fun e121 => (by
                  have e46 := force9 p34 e117 e121
                  have e56 := force15 p43 e121 e46
                  have e21 := force9 p11 e46 e56
                  have e18 := force12 p23 e6 e21
                  have e20 := force12 p44 e18 e21
                  have e11 := force12 p22 e6 e20
                  exact Bool.noConfusion (e11.symm.trans (force3 p59 e45 e46))))
                (fun e121 => (by
                  have e81 := force3 p12 e120 e121
                  exact branch (x := b71)
                    (fun e71 => (by
                      have e21 := force10 p14 e71 e6
                      have e18 := force12 p23 e6 e21
                      have e20 := force12 p44 e18 e21
                      have e11 := force12 p22 e6 e20
                      have e46 := force8 p59 e11 e45
                      have e56 := force8 p11 e21 e46
                      exact Bool.noConfusion (e121.symm.trans (force13 p43 e56 e46))))
                    (fun e71 => (by
                      have e21 := force9 p3 e71 e81
                      have e18 := force12 p23 e6 e21
                      have e20 := force12 p44 e18 e21
                      have e11 := force12 p22 e6 e20
                      have e46 := force8 p59 e11 e45
                      have e56 := force8 p11 e21 e46
                      exact Bool.noConfusion (e121.symm.trans (force13 p43 e56 e46))))))))))
        (fun e110 => (by
          have e55 := force20 p52 e110 e33
          have e126 := force8 p50 e55 e120
          exact Bool.noConfusion (e126.symm.trans (force5 p63 e110 e109))))))
    (fun e35 => (by
      have e111 := force8 p25 e35 e100
      have e20 := force9 p30 e35 e54
      exact branch (x := b26)
        (fun e26 => (by
          have e6 := force3 p32 e26 e35
          have e71 := force4 p10 e6 e61
          have e21 := force19 p14 e71 e6
          have e18 := force0 p23 e6 e21
          exact Bool.noConfusion (e18.symm.trans (force9 p44 e20 e21))))
        (fun e26 => (by
          have e101 := force8 p36 e26 e100
          exact branch (x := b117)
            (fun e117 => (by
              have e95 := force16 p42 e117 e101
              have e114 := force0 p19 e95 e117
              exact Bool.noConfusion (e124.symm.trans (force17 p48 e117 e114))))
            (fun e117 => (by
              exact branch (x := b125)
                (fun e125 => (by
                  have e107 := force9 p9 e117 e125
                  have e110 := force4 p53 e101 e107
                  have e55 := force20 p52 e110 e33
                  have e126 := force8 p50 e55 e120
                  exact Bool.noConfusion (e126.symm.trans (force5 p63 e110 e109))))
                (fun e125 => (by
                  have e106 := force18 p15 e125 e111
                  have e116 := force5 p47 e106 e100
                  have e51 := force3 p62 e123 e125
                  have e30 := force14 p33 e51 e35
                  have e40 := force12 p29 e30 e49
                  exact Bool.noConfusion (e116.symm.trans (force7 p61 e51 e40))))))))))

theorem step1 {b6 b11 b18 b20 b21 b26 b30 b33 b35 b36 b40 b43 b45 b46 b49 b51 b54 b55 b56 b61 b68 b71 b78 b81 b95 b98 b100 b101 b106 b107 b109 b110 b111 b114 b116 b117 b119 b120 b121 b123 b124 b125 b126 : Bool}
    (p2 : noABA (!b98) (!b43) (!b33))
    (p3 : noABA b21 b71 b81)
    (p4 : noABA (!b100) b45 (!b26))
    (p5 : noABA b35 b45 b54)
    (p6 : noABA b36 b71 b101)
    (p7 : noABA (!b78) (!b68) (!b61))
    (p9 : noABA b107 b117 b125)
    (p10 : noABA b6 b61 b71)
    (p11 : noABA b21 b46 b56)
    (p12 : noABA b81 b120 b121)
    (p13 : noABA b61 b68 b71)
    (p14 : noABA b71 (!b21) (!b6))
    (p15 : noABA (!b125) (!b111) b106)
    (p19 : noABA b95 b114 b117)
    (p20 : noABA (!b121) (!b111) b101)
    (p21 : noABA (!b98) b68 (!b61))
    (p22 : noABA b6 b11 b20)
    (p23 : noABA b6 b18 b21)
    (p25 : noABA b35 b100 b111)
    (p26 : noABA b43 b78 b119)
    (p29 : noABA b30 b40 b49)
    (p30 : noABA b20 b35 b54)
    (p31 : noABA b61 b98 b100)
    (p32 : noABA b6 b26 b35)
    (p33 : noABA (!b51) (!b35) (!b30))
    (p34 : noABA b46 b117 b121)
    (p36 : noABA b26 b100 b101)
    (p39 : noABA b26 b43 b45)
    (p40 : noABA b11 b61 b78)
    (p41 : noABA b21 b36 b46)
    (p42 : noABA b117 (!b101) (!b95))
    (p43 : noABA (!b121) (!b56) b46)
    (p44 : noABA b18 b20 b21)
    (p47 : noABA (!b116) (!b106) (!b100))
    (p48 : noABA (!b124) b117 (!b114))
    (p50 : noABA b55 b120 b126)
    (p52 : noABA (!b110) (!b55) (!b33))
    (p53 : noABA b101 b107 b110)
    (p55 : noABA b78 b98 b120)
    (p58 : noABA (!b121) (!b120) (!b119))
    (p59 : noABA b11 b45 b46)
    (p61 : noABA (!b116) (!b51) (!b40))
    (p62 : noABA b51 b123 b125)
    (p63 : noABA (!b126) (!b110) (!b109))
    (e68 : b68 = false)
    (e49 : b49 = false)
    (e54 : b54 = true)
    (e109 : b109 = true)
    (e119 : b119 = true)
    (e123 : b123 = true)
    (e124 : b124 = true)
    : False := by
  exact branch (x := b61)
    (fun e61 => (by
      have e78 := force5 p7 e68 e61
      have e71 := force4 p13 e61 e68
      have e6 := force3 p10 e61 e71
      have e21 := force19 p14 e71 e6
      have e18 := force0 p23 e6 e21
      have e43 := force9 p26 e78 e119
      have e20 := force0 p44 e18 e21
      have e35 := force0 p30 e20 e54
      have e45 := force0 p5 e35 e54
      have e26 := force0 p32 e6 e35
      exact Bool.noConfusion (e26.symm.trans (force9 p39 e43 e45))))
    (fun e61 => (by
      have e98 := force22 p21 e68 e61
      have e100 := force8 p31 e61 e98
      exact branch (x := b78)
        (fun e78 => (by
          have e11 := force9 p40 e61 e78
          exact branch (x := b35)
            (fun e35 => (by
              have e45 := force0 p5 e35 e54
              have e26 := force1 p4 e100 e45
              have e6 := force9 p32 e26 e35
              have e101 := force8 p36 e26 e100
              have e46 := force8 p59 e11 e45
              exact branch (x := b21)
                (fun e21 => (by
                  have e71 := force23 p14 e21 e6
                  have e36 := force9 p6 e71 e101
                  exact Bool.noConfusion (e21.symm.trans (force9 p41 e36 e46))))
                (fun e21 => (by
                  have e56 := force8 p11 e21 e46
                  have e121 := force13 p43 e56 e46
                  have e117 := force0 p34 e46 e121
                  have e95 := force16 p42 e117 e101
                  have e114 := force0 p19 e95 e117
                  exact Bool.noConfusion (e124.symm.trans (force17 p48 e117 e114))))))
            (fun e35 => (by
              have e111 := force8 p25 e35 e100
              have e20 := force9 p30 e35 e54
              exact branch (x := b26)
                (fun e26 => (by
                  have e6 := force3 p32 e26 e35
                  have e71 := force4 p10 e6 e61
                  have e21 := force19 p14 e71 e6
                  have e18 := force0 p23 e6 e21
                  exact Bool.noConfusion (e18.symm.trans (force9 p44 e20 e21))))
                (fun e26 => (by
                  have e101 := force8 p36 e26 e100
                  have e121 := force13 p20 e111 e101
                  have e120 := force6 p58 e121 e119
                  exact branch (x := b117)
                    (fun e117 => (by
                      have e95 := force16 p42 e117 e101
                      have e114 := force0 p19 e95 e117
                      exact Bool.noConfusion (e124.symm.trans (force17 p48 e117 e114))))
                    (fun e117 => (by
                      have e46 := force9 p34 e117 e121
                      have e45 := force12 p59 e11 e46
                      have e43 := force12 p39 e26 e45
                      have e33 := force14 p2 e98 e43
                      exact branch (x := b125)
                        (fun e125 => (by
                          have e107 := force9 p9 e117 e125
                          have e110 := force4 p53 e101 e107
                          have e55 := force20 p52 e110 e33
                          have e126 := force8 p50 e55 e120
                          exact Bool.noConfusion (e126.symm.trans (force5 p63 e110 e109))))
                        (fun e125 => (by
                          have e106 := force18 p15 e125 e111
                          have e116 := force5 p47 e106 e100
                          have e51 := force3 p62 e123 e125
                          have e30 := force14 p33 e51 e35
                          have e40 := force12 p29 e30 e49
                          exact Bool.noConfusion (e116.symm.trans (force7 p61 e51 e40))))))))))))
        (fun e78 => step0 p2 p3 p4 p5 p9 p10 p11 p12 p14 p15 p19 p22 p23 p25 p26 p29 p30 p32 p33 p34 p36 p42 p43 p44 p47 p48 p50 p52 p53 p55 p59 p61 p62 p63 e78 e61 e49 e54 e98 e100 e109 e119 e123 e124)))

theorem force26 {x y z : Bool} (p : noABA (!x) (!y) z)
    (h0 : x = true) (h1 : y = false) : z = true := by
  revert p
  subst_vars
  cases z <;> simp [noABA]

theorem force27 {x y z : Bool} (p : noABA x (!y) (!z))
    (h1 : y = false) (h2 : z = true) : x = true := by
  revert p
  subst_vars
  cases x <;> simp [noABA]

theorem step2 {b6 b11 b15 b18 b20 b21 b26 b30 b33 b35 b36 b43 b45 b46 b51 b54 b55 b56 b61 b65 b68 b71 b78 b84 b86 b87 b89 b90 b91 b95 b98 b100 b101 b109 b110 b111 b114 b117 b119 b120 b121 b123 b124 b125 b126 : Bool}
    (p0 : noABA (!b123) b86 (!b84))
    (p2 : noABA (!b98) (!b43) (!b33))
    (p4 : noABA (!b100) b45 (!b26))
    (p6 : noABA b36 b71 b101)
    (p8 : noABA (!b84) (!b68) (!b65))
    (p10 : noABA b6 b61 b71)
    (p11 : noABA b21 b46 b56)
    (p13 : noABA b61 b68 b71)
    (p14 : noABA b71 (!b21) (!b6))
    (p16 : noABA b36 b71 b110)
    (p17 : noABA b18 b84 b90)
    (p18 : noABA b15 b86 b87)
    (p19 : noABA b95 b114 b117)
    (p20 : noABA (!b121) (!b111) b101)
    (p21 : noABA (!b98) b68 (!b61))
    (p22 : noABA b6 b11 b20)
    (p23 : noABA b6 b18 b21)
    (p24 : noABA b15 b84 b86)
    (p25 : noABA b35 b100 b111)
    (p27 : noABA b68 b98 b109)
    (p28 : noABA b43 b114 b120)
    (p30 : noABA b20 b35 b54)
    (p31 : noABA b61 b98 b100)
    (p32 : noABA b6 b26 b35)
    (p33 : noABA (!b51) (!b35) (!b30))
    (p34 : noABA b46 b117 b121)
    (p35 : noABA (!b90) (!b87) (!b84))
    (p36 : noABA b26 b100 b101)
    (p37 : noABA (!b65) (!b30) (!b6))
    (p41 : noABA b21 b36 b46)
    (p42 : noABA b117 (!b101) (!b95))
    (p43 : noABA (!b121) (!b56) b46)
    (p44 : noABA b18 b20 b21)
    (p45 : noABA b68 b78 b89)
    (p48 : noABA (!b124) b117 (!b114))
    (p49 : noABA b89 b119 b123)
    (p50 : noABA b55 b120 b126)
    (p51 : noABA b65 b84 b87)
    (p52 : noABA (!b110) (!b55) (!b33))
    (p55 : noABA b78 b98 b120)
    (p56 : noABA (!b125) (!b91) b87)
    (p57 : noABA b91 b121 b125)
    (p58 : noABA (!b121) (!b120) (!b119))
    (p59 : noABA b11 b45 b46)
    (p60 : noABA b84 b123 b124)
    (p63 : noABA (!b126) (!b110) (!b109))
    (e54 : b54 = false)
    (e51 : b51 = false)
    (e35 : b35 = true)
    (e123 : b123 = true)
    (e125 : b125 = true)
    : False := by
  have e20 := force3 p30 e35 e54
  have e30 := force11 p33 e51 e35
  exact branch (x := b6)
    (fun e6 => (by
      have e11 := force0 p22 e6 e20
      have e26 := force0 p32 e6 e35
      exact branch (x := b21)
        (fun e21 => (by
          have e18 := force0 p23 e6 e21
          exact branch (x := b84)
            (fun e84 => (by
              have e86 := force2 p0 e123 e84
              have e15 := force3 p24 e84 e86
              have e87 := force4 p18 e15 e86
              have e65 := force3 p51 e84 e87
              have e68 := force6 p8 e84 e65
              have e91 := force15 p56 e125 e87
              have e121 := force0 p57 e91 e125
              exact branch (x := b61)
                (fun e61 => (by
                  have e98 := force17 p21 e68 e61
                  have e100 := force4 p31 e61 e98
                  have e111 := force4 p25 e35 e100
                  have e101 := force26 p20 e121 e111
                  exact Bool.noConfusion (e26.symm.trans (force9 p36 e100 e101))))
                (fun e61 => (by
                  have e71 := force4 p10 e6 e61
                  exact Bool.noConfusion (e61.symm.trans (force3 p13 e68 e71))))))
            (fun e84 => (by
              have e90 := force4 p17 e18 e84
              have e87 := force20 p35 e90 e84
              have e91 := force15 p56 e125 e87
              have e121 := force0 p57 e91 e125
              have e124 := force8 p60 e84 e123
              exact branch (x := b46)
                (fun e46 => (by
                  have e117 := force0 p34 e46 e121
                  have e114 := force1 p48 e124 e117
                  have e95 := force9 p19 e114 e117
                  have e101 := force10 p42 e117 e95
                  have e111 := force15 p20 e121 e101
                  have e100 := force0 p25 e35 e111
                  have e45 := force2 p4 e100 e26
                  exact Bool.noConfusion (e11.symm.trans (force9 p59 e45 e46))))
                (fun e46 => (by
                  have e56 := force4 p11 e21 e46
                  exact Bool.noConfusion (e121.symm.trans (force21 p43 e56 e46))))))))
        (fun e21 => (by
          have e71 := force27 p14 e21 e6
          have e61 := force0 p10 e6 e71
          have e68 := force0 p13 e61 e71
          have e98 := force17 p21 e68 e61
          have e100 := force4 p31 e61 e98
          have e111 := force4 p25 e35 e100
          have e101 := force4 p36 e26 e100
          have e36 := force3 p6 e71 e101
          have e121 := force21 p20 e111 e101
          have e46 := force8 p41 e21 e36
          have e56 := force8 p11 e21 e46
          exact Bool.noConfusion (e121.symm.trans (force13 p43 e56 e46))))))
    (fun e6 => (by
      have e65 := force7 p37 e30 e6
      exact branch (x := b84)
        (fun e84 => (by
          have e86 := force2 p0 e123 e84
          have e68 := force6 p8 e84 e65
          have e15 := force3 p24 e84 e86
          have e87 := force4 p18 e15 e86
          have e90 := force5 p35 e87 e84
          have e18 := force3 p17 e84 e90
          have e21 := force8 p23 e6 e18
          have e71 := force23 p14 e21 e6
          have e61 := force12 p10 e6 e71
          exact Bool.noConfusion (e61.symm.trans (force3 p13 e68 e71))))
        (fun e84 => (by
          have e87 := force4 p51 e65 e84
          have e91 := force15 p56 e125 e87
          have e121 := force0 p57 e91 e125
          have e124 := force8 p60 e84 e123
          exact branch (x := b21)
            (fun e21 => (by
              have e71 := force23 p14 e21 e6
              have e61 := force12 p10 e6 e71
              have e68 := force12 p13 e61 e71
              have e98 := force22 p21 e68 e61
              have e109 := force8 p27 e68 e98
              exact branch (x := b46)
                (fun e46 => (by
                  have e117 := force0 p34 e46 e121
                  have e36 := force0 p41 e21 e46
                  have e110 := force4 p16 e36 e71
                  have e114 := force1 p48 e124 e117
                  have e126 := force5 p63 e110 e109
                  exact branch (x := b120)
                    (fun e120 => (by
                      have e43 := force9 p28 e114 e120
                      have e33 := force14 p2 e98 e43
                      have e55 := force3 p50 e120 e126
                      exact Bool.noConfusion (e110.symm.trans (force7 p52 e55 e33))))
                    (fun e120 => (by
                      have e78 := force3 p55 e98 e120
                      have e89 := force8 p45 e68 e78
                      have e119 := force0 p49 e89 e123
                      exact Bool.noConfusion (e121.symm.trans (force5 p58 e120 e119))))))
                (fun e46 => (by
                  have e56 := force4 p11 e21 e46
                  exact Bool.noConfusion (e121.symm.trans (force21 p43 e56 e46))))))
            (fun e21 => (by
              have e18 := force12 p23 e6 e21
              exact Bool.noConfusion (e18.symm.trans (force3 p44 e20 e21))))))))

theorem step3 {b6 b11 b15 b18 b20 b21 b26 b35 b36 b45 b46 b56 b61 b65 b68 b71 b78 b81 b84 b86 b87 b90 b91 b95 b98 b100 b101 b114 b117 b120 b121 b123 b124 b125 : Bool}
    (p0 : noABA (!b123) b86 (!b84))
    (p3 : noABA b21 b71 b81)
    (p6 : noABA b36 b71 b101)
    (p8 : noABA (!b84) (!b68) (!b65))
    (p10 : noABA b6 b61 b71)
    (p11 : noABA b21 b46 b56)
    (p12 : noABA b81 b120 b121)
    (p13 : noABA b61 b68 b71)
    (p14 : noABA b71 (!b21) (!b6))
    (p17 : noABA b18 b84 b90)
    (p18 : noABA b15 b86 b87)
    (p19 : noABA b95 b114 b117)
    (p21 : noABA (!b98) b68 (!b61))
    (p22 : noABA b6 b11 b20)
    (p23 : noABA b6 b18 b21)
    (p24 : noABA b15 b84 b86)
    (p31 : noABA b61 b98 b100)
    (p32 : noABA b6 b26 b35)
    (p34 : noABA b46 b117 b121)
    (p35 : noABA (!b90) (!b87) (!b84))
    (p36 : noABA b26 b100 b101)
    (p40 : noABA b11 b61 b78)
    (p41 : noABA b21 b36 b46)
    (p42 : noABA b117 (!b101) (!b95))
    (p43 : noABA (!b121) (!b56) b46)
    (p44 : noABA b18 b20 b21)
    (p48 : noABA (!b124) b117 (!b114))
    (p51 : noABA b65 b84 b87)
    (p55 : noABA b78 b98 b120)
    (p56 : noABA (!b125) (!b91) b87)
    (p57 : noABA b91 b121 b125)
    (p59 : noABA b11 b45 b46)
    (p60 : noABA b84 b123 b124)
    (e45 : b45 = false)
    (e35 : b35 = false)
    (e26 : b26 = true)
    (e123 : b123 = true)
    (e125 : b125 = true)
    : False := by
  have e6 := force3 p32 e26 e35
  exact branch (x := b84)
    (fun e84 => (by
      have e86 := force2 p0 e123 e84
      have e15 := force3 p24 e84 e86
      have e87 := force4 p18 e15 e86
      have e90 := force5 p35 e87 e84
      have e18 := force3 p17 e84 e90
      have e65 := force3 p51 e84 e87
      have e68 := force6 p8 e84 e65
      have e91 := force15 p56 e125 e87
      have e121 := force0 p57 e91 e125
      exact branch (x := b61)
        (fun e61 => (by
          have e98 := force17 p21 e68 e61
          have e100 := force4 p31 e61 e98
          have e101 := force4 p36 e26 e100
          exact branch (x := b117)
            (fun e117 => (by
              exact branch (x := b120)
                (fun e120 => (by
                  have e78 := force9 p55 e98 e120
                  have e11 := force3 p40 e61 e78
                  have e46 := force4 p59 e11 e45
                  have e56 := force15 p43 e121 e46
                  have e21 := force9 p11 e46 e56
                  have e71 := force27 p14 e21 e6
                  have e36 := force3 p6 e71 e101
                  exact Bool.noConfusion (e21.symm.trans (force3 p41 e36 e46))))
                (fun e120 => (by
                  have e81 := force9 p12 e120 e121
                  exact branch (x := b21)
                    (fun e21 => (by
                      have e20 := force0 p44 e18 e21
                      have e11 := force0 p22 e6 e20
                      have e46 := force4 p59 e11 e45
                      have e56 := force4 p11 e21 e46
                      exact Bool.noConfusion (e121.symm.trans (force21 p43 e56 e46))))
                    (fun e21 => (by
                      have e71 := force12 p3 e21 e81
                      exact Bool.noConfusion (e71.symm.trans (force27 p14 e21 e6))))))))
            (fun e117 => (by
              have e46 := force9 p34 e117 e121
              have e56 := force15 p43 e121 e46
              have e21 := force9 p11 e46 e56
              have e71 := force27 p14 e21 e6
              have e36 := force3 p6 e71 e101
              exact Bool.noConfusion (e21.symm.trans (force3 p41 e36 e46))))))
        (fun e61 => (by
          have e71 := force4 p10 e6 e61
          exact Bool.noConfusion (e61.symm.trans (force3 p13 e68 e71))))))
    (fun e84 => (by
      have e124 := force8 p60 e84 e123
      exact branch (x := b87)
        (fun e87 => (by
          have e90 := force7 p35 e87 e84
          have e18 := force9 p17 e84 e90
          have e21 := force4 p23 e6 e18
          have e71 := force27 p14 e21 e6
          have e61 := force0 p10 e6 e71
          have e68 := force0 p13 e61 e71
          have e65 := force11 p8 e84 e68
          exact Bool.noConfusion (e65.symm.trans (force9 p51 e84 e87))))
        (fun e87 => (by
          have e91 := force15 p56 e125 e87
          have e121 := force0 p57 e91 e125
          exact branch (x := b117)
            (fun e117 => (by
              have e114 := force1 p48 e124 e117
              have e95 := force9 p19 e114 e117
              have e101 := force10 p42 e117 e95
              exact branch (x := b71)
                (fun e71 => (by
                  have e36 := force3 p6 e71 e101
                  have e61 := force0 p10 e6 e71
                  have e68 := force0 p13 e61 e71
                  have e98 := force17 p21 e68 e61
                  exact branch (x := b120)
                    (fun e120 => (by
                      have e78 := force9 p55 e98 e120
                      have e11 := force3 p40 e61 e78
                      have e46 := force4 p59 e11 e45
                      have e21 := force3 p41 e36 e46
                      have e56 := force4 p11 e21 e46
                      exact Bool.noConfusion (e121.symm.trans (force21 p43 e56 e46))))
                    (fun e120 => (by
                      have e81 := force9 p12 e120 e121
                      have e21 := force3 p3 e71 e81
                      have e18 := force0 p23 e6 e21
                      have e20 := force0 p44 e18 e21
                      have e11 := force0 p22 e6 e20
                      have e46 := force4 p59 e11 e45
                      have e56 := force4 p11 e21 e46
                      exact Bool.noConfusion (e121.symm.trans (force21 p43 e56 e46))))))
                (fun e71 => (by
                  have e21 := force19 p14 e71 e6
                  have e18 := force0 p23 e6 e21
                  have e20 := force0 p44 e18 e21
                  have e11 := force0 p22 e6 e20
                  have e46 := force4 p59 e11 e45
                  have e56 := force4 p11 e21 e46
                  exact Bool.noConfusion (e121.symm.trans (force21 p43 e56 e46))))))
            (fun e117 => (by
              have e46 := force9 p34 e117 e121
              have e56 := force15 p43 e121 e46
              have e21 := force9 p11 e46 e56
              have e71 := force27 p14 e21 e6
              have e61 := force0 p10 e6 e71
              have e68 := force0 p13 e61 e71
              have e98 := force17 p21 e68 e61
              have e100 := force4 p31 e61 e98
              have e101 := force4 p36 e26 e100
              have e36 := force3 p6 e71 e101
              exact Bool.noConfusion (e21.symm.trans (force3 p41 e36 e46))))))))

theorem step4 {b6 b11 b15 b18 b20 b21 b26 b30 b33 b35 b36 b40 b43 b45 b46 b49 b51 b54 b55 b56 b61 b65 b68 b71 b78 b81 b84 b86 b87 b89 b90 b91 b95 b98 b100 b101 b106 b107 b109 b110 b111 b114 b116 b117 b119 b120 b121 b123 b124 b125 b126 : Bool}
    (p0 : noABA (!b123) b86 (!b84))
    (p1 : noABA (!b123) (!b54) (!b51))
    (p2 : noABA (!b98) (!b43) (!b33))
    (p3 : noABA b21 b71 b81)
    (p4 : noABA (!b100) b45 (!b26))
    (p5 : noABA b35 b45 b54)
    (p6 : noABA b36 b71 b101)
    (p7 : noABA (!b78) (!b68) (!b61))
    (p8 : noABA (!b84) (!b68) (!b65))
    (p9 : noABA b107 b117 b125)
    (p10 : noABA b6 b61 b71)
    (p11 : noABA b21 b46 b56)
    (p12 : noABA b81 b120 b121)
    (p13 : noABA b61 b68 b71)
    (p14 : noABA b71 (!b21) (!b6))
    (p15 : noABA (!b125) (!b111) b106)
    (p16 : noABA b36 b71 b110)
    (p17 : noABA b18 b84 b90)
    (p18 : noABA b15 b86 b87)
    (p19 : noABA b95 b114 b117)
    (p20 : noABA (!b121) (!b111) b101)
    (p21 : noABA (!b98) b68 (!b61))
    (p22 : noABA b6 b11 b20)
    (p23 : noABA b6 b18 b21)
    (p24 : noABA b15 b84 b86)
    (p25 : noABA b35 b100 b111)
    (p26 : noABA b43 b78 b119)
    (p27 : noABA b68 b98 b109)
    (p28 : noABA b43 b114 b120)
    (p29 : noABA b30 b40 b49)
    (p30 : noABA b20 b35 b54)
    (p31 : noABA b61 b98 b100)
    (p32 : noABA b6 b26 b35)
    (p33 : noABA (!b51) (!b35) (!b30))
    (p34 : noABA b46 b117 b121)
    (p35 : noABA (!b90) (!b87) (!b84))
    (p36 : noABA b26 b100 b101)
    (p37 : noABA (!b65) (!b30) (!b6))
    (p38 : noABA b54 b109 b123)
    (p39 : noABA b26 b43 b45)
    (p40 : noABA b11 b61 b78)
    (p41 : noABA b21 b36 b46)
    (p42 : noABA b117 (!b101) (!b95))
    (p43 : noABA (!b121) (!b56) b46)
    (p44 : noABA b18 b20 b21)
    (p45 : noABA b68 b78 b89)
    (p46 : noABA b54 b119 b123)
    (p47 : noABA (!b116) (!b106) (!b100))
    (p48 : noABA (!b124) b117 (!b114))
    (p49 : noABA b89 b119 b123)
    (p50 : noABA b55 b120 b126)
    (p51 : noABA b65 b84 b87)
    (p52 : noABA (!b110) (!b55) (!b33))
    (p53 : noABA b101 b107 b110)
    (p54 : noABA (!b123) b54 (!b49))
    (p55 : noABA b78 b98 b120)
    (p56 : noABA (!b125) (!b91) b87)
    (p57 : noABA b91 b121 b125)
    (p58 : noABA (!b121) (!b120) (!b119))
    (p59 : noABA b11 b45 b46)
    (p60 : noABA b84 b123 b124)
    (p61 : noABA (!b116) (!b51) (!b40))
    (p62 : noABA b51 b123 b125)
    (p63 : noABA (!b126) (!b110) (!b109))
    (e123 : b123 = true)
    : False := by
  exact branch (x := b54)
    (fun e54 => (by
      have e109 := force0 p38 e54 e123
      have e119 := force0 p46 e54 e123
      have e49 := force1 p54 e123 e54
      exact branch (x := b84)
        (fun e84 => (by
          have e86 := force2 p0 e123 e84
          have e15 := force3 p24 e84 e86
          have e87 := force4 p18 e15 e86
          have e90 := force5 p35 e87 e84
          have e18 := force3 p17 e84 e90
          have e65 := force3 p51 e84 e87
          have e68 := force6 p8 e84 e65
          have e98 := force0 p27 e68 e109
          have e61 := force1 p21 e98 e68
          have e71 := force8 p13 e61 e68
          have e6 := force9 p10 e61 e71
          have e21 := force10 p14 e71 e6
          exact Bool.noConfusion (e6.symm.trans (force3 p23 e18 e21))))
        (fun e84 => (by
          have e124 := force8 p60 e84 e123
          exact branch (x := b68)
            (fun e68 => (by
              have e98 := force0 p27 e68 e109
              have e61 := force1 p21 e98 e68
              have e78 := force7 p7 e68 e61
              have e71 := force8 p13 e61 e68
              have e6 := force9 p10 e61 e71
              have e21 := force10 p14 e71 e6
              have e100 := force8 p31 e61 e98
              have e11 := force9 p40 e61 e78
              exact branch (x := b46)
                (fun e46 => (by
                  have e56 := force8 p11 e21 e46
                  have e121 := force13 p43 e56 e46
                  have e117 := force0 p34 e46 e121
                  have e114 := force1 p48 e124 e117
                  have e95 := force9 p19 e114 e117
                  have e101 := force10 p42 e117 e95
                  have e26 := force3 p36 e100 e101
                  have e45 := force2 p4 e100 e26
                  have e35 := force9 p5 e45 e54
                  exact Bool.noConfusion (e6.symm.trans (force3 p32 e26 e35))))
                (fun e46 => (by
                  have e36 := force12 p41 e21 e46
                  have e101 := force8 p6 e36 e71
                  have e110 := force8 p16 e36 e71
                  have e107 := force0 p53 e101 e110
                  have e45 := force12 p59 e11 e46
                  have e35 := force9 p5 e45 e54
                  have e111 := force8 p25 e35 e100
                  exact branch (x := b125)
                    (fun e125 => (by
                      have e117 := force0 p9 e107 e125
                      have e95 := force16 p42 e117 e101
                      have e114 := force0 p19 e95 e117
                      exact Bool.noConfusion (e124.symm.trans (force17 p48 e117 e114))))
                    (fun e125 => (by
                      have e106 := force18 p15 e125 e111
                      have e116 := force5 p47 e106 e100
                      have e51 := force3 p62 e123 e125
                      have e30 := force14 p33 e51 e35
                      have e40 := force12 p29 e30 e49
                      exact Bool.noConfusion (e116.symm.trans (force7 p61 e51 e40))))))))
            (fun e68 => step1 p2 p3 p4 p5 p6 p7 p9 p10 p11 p12 p13 p14 p15 p19 p20 p21 p22 p23 p25 p26 p29 p30 p31 p32 p33 p34 p36 p39 p40 p41 p42 p43 p44 p47 p48 p50 p52 p53 p55 p58 p59 p61 p62 p63 e68 e49 e54 e109 e119 e123 e124)))))
    (fun e54 => (by
      have e51 := force14 p1 e123 e54
      have e125 := force8 p62 e51 e123
      exact branch (x := b35)
        (fun e35 => step2 p0 p2 p4 p6 p8 p10 p11 p13 p14 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p27 p28 p30 p31 p32 p33 p34 p35 p36 p37 p41 p42 p43 p44 p45 p48 p49 p50 p51 p52 p55 p56 p57 p58 p59 p60 p63 e54 e51 e35 e123 e125)
        (fun e35 => (by
          have e45 := force12 p5 e35 e54
          exact branch (x := b26)
            (fun e26 => step3 p0 p3 p6 p8 p10 p11 p12 p13 p14 p17 p18 p19 p21 p22 p23 p24 p31 p32 p34 p35 p36 p40 p41 p42 p43 p44 p48 p51 p55 p56 p57 p59 p60 e45 e35 e26 e123 e125)
            (fun e26 => (by
              have e100 := force22 p4 e45 e26
              have e111 := force8 p25 e35 e100
              have e101 := force8 p36 e26 e100
              have e121 := force13 p20 e111 e101
              have e43 := force12 p39 e26 e45
              exact branch (x := b117)
                (fun e117 => (by
                  have e95 := force16 p42 e117 e101
                  have e114 := force0 p19 e95 e117
                  have e124 := force17 p48 e117 e114
                  have e84 := force3 p60 e123 e124
                  have e86 := force2 p0 e123 e84
                  have e15 := force3 p24 e84 e86
                  have e87 := force4 p18 e15 e86
                  have e90 := force5 p35 e87 e84
                  have e18 := force3 p17 e84 e90
                  have e65 := force3 p51 e84 e87
                  have e68 := force6 p8 e84 e65
                  exact branch (x := b98)
                    (fun e98 => (by
                      have e61 := force1 p21 e98 e68
                      have e71 := force8 p13 e61 e68
                      have e6 := force9 p10 e61 e71
                      have e21 := force10 p14 e71 e6
                      exact Bool.noConfusion (e6.symm.trans (force3 p23 e18 e21))))
                    (fun e98 => (by
                      have e61 := force9 p31 e98 e100
                      have e71 := force8 p13 e61 e68
                      have e6 := force9 p10 e61 e71
                      have e21 := force10 p14 e71 e6
                      exact Bool.noConfusion (e6.symm.trans (force3 p23 e18 e21))))))
                (fun e117 => (by
                  have e107 := force9 p9 e117 e125
                  have e46 := force9 p34 e117 e121
                  have e56 := force15 p43 e121 e46
                  have e21 := force9 p11 e46 e56
                  have e36 := force12 p41 e21 e46
                  have e110 := force4 p53 e101 e107
                  have e71 := force12 p16 e36 e110
                  have e6 := force24 p14 e71 e21
                  have e61 := force12 p10 e6 e71
                  have e68 := force12 p13 e61 e71
                  have e98 := force22 p21 e68 e61
                  have e33 := force14 p2 e98 e43
                  have e109 := force8 p27 e68 e98
                  have e55 := force20 p52 e110 e33
                  have e126 := force5 p63 e110 e109
                  have e120 := force12 p50 e55 e126
                  have e78 := force3 p55 e98 e120
                  have e119 := force8 p26 e43 e78
                  exact Bool.noConfusion (e121.symm.trans (force5 p58 e120 e119))))))))))

theorem force28 {x y z : Bool} (p : noABA (!x) y (!z))
    (h0 : x = false) (h2 : z = false) : y = true := by
  revert p
  subst_vars
  cases y <;> simp [noABA]

theorem force29 {x y z : Bool} (p : noABA (!x) y (!z))
    (h0 : x = false) (h1 : y = false) : z = true := by
  revert p
  subst_vars
  cases z <;> simp [noABA]

theorem step5 {b6 b11 b15 b18 b20 b21 b26 b35 b36 b45 b46 b56 b61 b65 b68 b71 b78 b81 b84 b86 b87 b90 b91 b95 b98 b100 b101 b114 b117 b120 b121 b123 b124 b125 : Bool}
    (p0 : noABA (!b123) b86 (!b84))
    (p3 : noABA b21 b71 b81)
    (p6 : noABA b36 b71 b101)
    (p8 : noABA (!b84) (!b68) (!b65))
    (p10 : noABA b6 b61 b71)
    (p11 : noABA b21 b46 b56)
    (p12 : noABA b81 b120 b121)
    (p13 : noABA b61 b68 b71)
    (p14 : noABA b71 (!b21) (!b6))
    (p17 : noABA b18 b84 b90)
    (p18 : noABA b15 b86 b87)
    (p19 : noABA b95 b114 b117)
    (p21 : noABA (!b98) b68 (!b61))
    (p22 : noABA b6 b11 b20)
    (p23 : noABA b6 b18 b21)
    (p24 : noABA b15 b84 b86)
    (p31 : noABA b61 b98 b100)
    (p32 : noABA b6 b26 b35)
    (p34 : noABA b46 b117 b121)
    (p35 : noABA (!b90) (!b87) (!b84))
    (p36 : noABA b26 b100 b101)
    (p40 : noABA b11 b61 b78)
    (p41 : noABA b21 b36 b46)
    (p42 : noABA b117 (!b101) (!b95))
    (p43 : noABA (!b121) (!b56) b46)
    (p44 : noABA b18 b20 b21)
    (p48 : noABA (!b124) b117 (!b114))
    (p51 : noABA b65 b84 b87)
    (p55 : noABA b78 b98 b120)
    (p56 : noABA (!b125) (!b91) b87)
    (p57 : noABA b91 b121 b125)
    (p59 : noABA b11 b45 b46)
    (p60 : noABA b84 b123 b124)
    (e125 : b125 = false)
    (e123 : b123 = false)
    (e26 : b26 = false)
    (e35 : b35 = true)
    (e45 : b45 = true)
    : False := by
  have e6 := force9 p32 e26 e35
  exact branch (x := b84)
    (fun e84 => (by
      have e124 := force4 p60 e84 e123
      exact branch (x := b87)
        (fun e87 => (by
          have e91 := force25 p56 e125 e87
          have e121 := force12 p57 e91 e125
          exact branch (x := b117)
            (fun e117 => (by
              have e46 := force3 p34 e117 e121
              have e56 := force25 p43 e121 e46
              have e21 := force3 p11 e46 e56
              have e71 := force23 p14 e21 e6
              have e61 := force12 p10 e6 e71
              have e68 := force12 p13 e61 e71
              have e98 := force22 p21 e68 e61
              have e100 := force8 p31 e61 e98
              have e101 := force8 p36 e26 e100
              have e36 := force9 p6 e71 e101
              exact Bool.noConfusion (e21.symm.trans (force9 p41 e36 e46))))
            (fun e117 => (by
              have e114 := force29 p48 e124 e117
              have e95 := force3 p19 e114 e117
              have e101 := force19 p42 e117 e95
              exact branch (x := b71)
                (fun e71 => (by
                  have e21 := force10 p14 e71 e6
                  have e18 := force12 p23 e6 e21
                  have e20 := force12 p44 e18 e21
                  have e11 := force12 p22 e6 e20
                  have e46 := force8 p59 e11 e45
                  have e56 := force8 p11 e21 e46
                  exact Bool.noConfusion (e121.symm.trans (force13 p43 e56 e46))))
                (fun e71 => (by
                  have e36 := force9 p6 e71 e101
                  have e61 := force12 p10 e6 e71
                  have e68 := force12 p13 e61 e71
                  have e98 := force22 p21 e68 e61
                  exact branch (x := b120)
                    (fun e120 => (by
                      have e81 := force3 p12 e120 e121
                      have e21 := force9 p3 e71 e81
                      have e18 := force12 p23 e6 e21
                      have e20 := force12 p44 e18 e21
                      have e11 := force12 p22 e6 e20
                      have e46 := force8 p59 e11 e45
                      have e56 := force8 p11 e21 e46
                      exact Bool.noConfusion (e121.symm.trans (force13 p43 e56 e46))))
                    (fun e120 => (by
                      have e78 := force3 p55 e98 e120
                      have e11 := force9 p40 e61 e78
                      have e46 := force8 p59 e11 e45
                      have e21 := force9 p41 e36 e46
                      have e56 := force8 p11 e21 e46
                      exact Bool.noConfusion (e121.symm.trans (force13 p43 e56 e46))))))))))
        (fun e87 => (by
          have e90 := force5 p35 e87 e84
          have e18 := force3 p17 e84 e90
          have e21 := force8 p23 e6 e18
          have e71 := force23 p14 e21 e6
          have e61 := force12 p10 e6 e71
          have e68 := force12 p13 e61 e71
          have e65 := force14 p8 e84 e68
          exact Bool.noConfusion (e65.symm.trans (force3 p51 e84 e87))))))
    (fun e84 => (by
      have e86 := force28 p0 e123 e84
      have e15 := force9 p24 e84 e86
      have e87 := force8 p18 e15 e86
      have e90 := force7 p35 e87 e84
      have e18 := force9 p17 e84 e90
      have e65 := force9 p51 e84 e87
      have e68 := force20 p8 e84 e65
      have e91 := force25 p56 e125 e87
      have e121 := force12 p57 e91 e125
      exact branch (x := b61)
        (fun e61 => (by
          have e71 := force8 p10 e6 e61
          exact Bool.noConfusion (e61.symm.trans (force9 p13 e68 e71))))
        (fun e61 => (by
          have e98 := force22 p21 e68 e61
          have e100 := force8 p31 e61 e98
          have e101 := force8 p36 e26 e100
          exact branch (x := b117)
            (fun e117 => (by
              have e46 := force3 p34 e117 e121
              have e56 := force25 p43 e121 e46
              have e21 := force3 p11 e46 e56
              have e71 := force23 p14 e21 e6
              have e36 := force9 p6 e71 e101
              exact Bool.noConfusion (e21.symm.trans (force9 p41 e36 e46))))
            (fun e117 => (by
              exact branch (x := b120)
                (fun e120 => (by
                  have e81 := force3 p12 e120 e121
                  exact branch (x := b21)
                    (fun e21 => (by
                      have e71 := force0 p3 e21 e81
                      exact Bool.noConfusion (e71.symm.trans (force23 p14 e21 e6))))
                    (fun e21 => (by
                      have e20 := force12 p44 e18 e21
                      have e11 := force12 p22 e6 e20
                      have e46 := force8 p59 e11 e45
                      have e56 := force8 p11 e21 e46
                      exact Bool.noConfusion (e121.symm.trans (force13 p43 e56 e46))))))
                (fun e120 => (by
                  have e78 := force3 p55 e98 e120
                  have e11 := force9 p40 e61 e78
                  have e46 := force8 p59 e11 e45
                  have e56 := force25 p43 e121 e46
                  have e21 := force3 p11 e46 e56
                  have e71 := force23 p14 e21 e6
                  have e36 := force9 p6 e71 e101
                  exact Bool.noConfusion (e21.symm.trans (force9 p41 e36 e46))))))))))

theorem step6 {b6 b11 b15 b18 b20 b21 b26 b30 b33 b35 b36 b43 b45 b46 b51 b54 b55 b56 b61 b65 b68 b71 b78 b84 b86 b87 b89 b90 b91 b95 b98 b100 b101 b109 b110 b111 b114 b117 b119 b120 b121 b123 b124 b125 b126 : Bool}
    (p0 : noABA (!b123) b86 (!b84))
    (p2 : noABA (!b98) (!b43) (!b33))
    (p4 : noABA (!b100) b45 (!b26))
    (p6 : noABA b36 b71 b101)
    (p8 : noABA (!b84) (!b68) (!b65))
    (p10 : noABA b6 b61 b71)
    (p11 : noABA b21 b46 b56)
    (p13 : noABA b61 b68 b71)
    (p14 : noABA b71 (!b21) (!b6))
    (p16 : noABA b36 b71 b110)
    (p17 : noABA b18 b84 b90)
    (p18 : noABA b15 b86 b87)
    (p19 : noABA b95 b114 b117)
    (p20 : noABA (!b121) (!b111) b101)
    (p21 : noABA (!b98) b68 (!b61))
    (p22 : noABA b6 b11 b20)
    (p23 : noABA b6 b18 b21)
    (p24 : noABA b15 b84 b86)
    (p25 : noABA b35 b100 b111)
    (p27 : noABA b68 b98 b109)
    (p28 : noABA b43 b114 b120)
    (p30 : noABA b20 b35 b54)
    (p31 : noABA b61 b98 b100)
    (p32 : noABA b6 b26 b35)
    (p33 : noABA (!b51) (!b35) (!b30))
    (p34 : noABA b46 b117 b121)
    (p35 : noABA (!b90) (!b87) (!b84))
    (p36 : noABA b26 b100 b101)
    (p37 : noABA (!b65) (!b30) (!b6))
    (p41 : noABA b21 b36 b46)
    (p42 : noABA b117 (!b101) (!b95))
    (p43 : noABA (!b121) (!b56) b46)
    (p44 : noABA b18 b20 b21)
    (p45 : noABA b68 b78 b89)
    (p48 : noABA (!b124) b117 (!b114))
    (p49 : noABA b89 b119 b123)
    (p50 : noABA b55 b120 b126)
    (p51 : noABA b65 b84 b87)
    (p52 : noABA (!b110) (!b55) (!b33))
    (p55 : noABA b78 b98 b120)
    (p56 : noABA (!b125) (!b91) b87)
    (p57 : noABA b91 b121 b125)
    (p58 : noABA (!b121) (!b120) (!b119))
    (p59 : noABA b11 b45 b46)
    (p60 : noABA b84 b123 b124)
    (p63 : noABA (!b126) (!b110) (!b109))
    (e125 : b125 = false)
    (e123 : b123 = false)
    (e35 : b35 = false)
    (e51 : b51 = true)
    (e54 : b54 = true)
    : False := by
  have e20 := force9 p30 e35 e54
  have e30 := force14 p33 e51 e35
  exact branch (x := b6)
    (fun e6 => (by
      have e65 := force5 p37 e30 e6
      exact branch (x := b84)
        (fun e84 => (by
          have e87 := force8 p51 e65 e84
          have e91 := force25 p56 e125 e87
          have e121 := force12 p57 e91 e125
          have e124 := force4 p60 e84 e123
          exact branch (x := b21)
            (fun e21 => (by
              have e18 := force0 p23 e6 e21
              exact Bool.noConfusion (e18.symm.trans (force9 p44 e20 e21))))
            (fun e21 => (by
              have e71 := force27 p14 e21 e6
              have e61 := force0 p10 e6 e71
              have e68 := force0 p13 e61 e71
              have e98 := force17 p21 e68 e61
              have e109 := force4 p27 e68 e98
              exact branch (x := b46)
                (fun e46 => (by
                  have e56 := force8 p11 e21 e46
                  exact Bool.noConfusion (e121.symm.trans (force13 p43 e56 e46))))
                (fun e46 => (by
                  have e117 := force12 p34 e46 e121
                  have e36 := force12 p41 e21 e46
                  have e110 := force8 p16 e36 e71
                  have e114 := force29 p48 e124 e117
                  have e126 := force7 p63 e110 e109
                  exact branch (x := b120)
                    (fun e120 => (by
                      have e78 := force9 p55 e98 e120
                      have e89 := force4 p45 e68 e78
                      have e119 := force12 p49 e89 e123
                      exact Bool.noConfusion (e121.symm.trans (force7 p58 e120 e119))))
                    (fun e120 => (by
                      have e43 := force3 p28 e114 e120
                      have e33 := force11 p2 e98 e43
                      have e55 := force9 p50 e120 e126
                      exact Bool.noConfusion (e110.symm.trans (force5 p52 e55 e33))))))))))
        (fun e84 => (by
          have e86 := force28 p0 e123 e84
          have e68 := force20 p8 e84 e65
          have e15 := force9 p24 e84 e86
          have e87 := force8 p18 e15 e86
          have e90 := force7 p35 e87 e84
          have e18 := force9 p17 e84 e90
          have e21 := force4 p23 e6 e18
          have e71 := force27 p14 e21 e6
          have e61 := force0 p10 e6 e71
          exact Bool.noConfusion (e61.symm.trans (force9 p13 e68 e71))))))
    (fun e6 => (by
      have e11 := force12 p22 e6 e20
      have e26 := force12 p32 e6 e35
      exact branch (x := b21)
        (fun e21 => (by
          have e71 := force23 p14 e21 e6
          have e61 := force12 p10 e6 e71
          have e68 := force12 p13 e61 e71
          have e98 := force22 p21 e68 e61
          have e100 := force8 p31 e61 e98
          have e111 := force8 p25 e35 e100
          have e101 := force8 p36 e26 e100
          have e36 := force9 p6 e71 e101
          have e121 := force13 p20 e111 e101
          have e46 := force4 p41 e21 e36
          have e56 := force4 p11 e21 e46
          exact Bool.noConfusion (e121.symm.trans (force21 p43 e56 e46))))
        (fun e21 => (by
          have e18 := force12 p23 e6 e21
          exact branch (x := b84)
            (fun e84 => (by
              have e90 := force8 p17 e18 e84
              have e87 := force6 p35 e90 e84
              have e91 := force25 p56 e125 e87
              have e121 := force12 p57 e91 e125
              have e124 := force4 p60 e84 e123
              exact branch (x := b46)
                (fun e46 => (by
                  have e56 := force8 p11 e21 e46
                  exact Bool.noConfusion (e121.symm.trans (force13 p43 e56 e46))))
                (fun e46 => (by
                  have e117 := force12 p34 e46 e121
                  have e114 := force29 p48 e124 e117
                  have e95 := force3 p19 e114 e117
                  have e101 := force19 p42 e117 e95
                  have e111 := force25 p20 e121 e101
                  have e100 := force12 p25 e35 e111
                  have e45 := force28 p4 e100 e26
                  exact Bool.noConfusion (e11.symm.trans (force3 p59 e45 e46))))))
            (fun e84 => (by
              have e86 := force28 p0 e123 e84
              have e15 := force9 p24 e84 e86
              have e87 := force8 p18 e15 e86
              have e65 := force9 p51 e84 e87
              have e68 := force20 p8 e84 e65
              have e91 := force25 p56 e125 e87
              have e121 := force12 p57 e91 e125
              exact branch (x := b61)
                (fun e61 => (by
                  have e71 := force8 p10 e6 e61
                  exact Bool.noConfusion (e61.symm.trans (force9 p13 e68 e71))))
                (fun e61 => (by
                  have e98 := force22 p21 e68 e61
                  have e100 := force8 p31 e61 e98
                  have e111 := force8 p25 e35 e100
                  have e101 := force18 p20 e121 e111
                  exact Bool.noConfusion (e26.symm.trans (force3 p36 e100 e101))))))))))

theorem step7 {b6 b11 b18 b20 b21 b26 b30 b33 b35 b40 b43 b45 b46 b49 b51 b54 b55 b56 b61 b71 b78 b81 b95 b98 b100 b101 b106 b107 b109 b110 b111 b114 b116 b117 b119 b120 b121 b123 b124 b125 b126 : Bool}
    (p2 : noABA (!b98) (!b43) (!b33))
    (p3 : noABA b21 b71 b81)
    (p4 : noABA (!b100) b45 (!b26))
    (p5 : noABA b35 b45 b54)
    (p9 : noABA b107 b117 b125)
    (p10 : noABA b6 b61 b71)
    (p11 : noABA b21 b46 b56)
    (p12 : noABA b81 b120 b121)
    (p14 : noABA b71 (!b21) (!b6))
    (p15 : noABA (!b125) (!b111) b106)
    (p19 : noABA b95 b114 b117)
    (p22 : noABA b6 b11 b20)
    (p23 : noABA b6 b18 b21)
    (p25 : noABA b35 b100 b111)
    (p26 : noABA b43 b78 b119)
    (p29 : noABA b30 b40 b49)
    (p30 : noABA b20 b35 b54)
    (p32 : noABA b6 b26 b35)
    (p33 : noABA (!b51) (!b35) (!b30))
    (p34 : noABA b46 b117 b121)
    (p36 : noABA b26 b100 b101)
    (p42 : noABA b117 (!b101) (!b95))
    (p43 : noABA (!b121) (!b56) b46)
    (p44 : noABA b18 b20 b21)
    (p47 : noABA (!b116) (!b106) (!b100))
    (p48 : noABA (!b124) b117 (!b114))
    (p50 : noABA b55 b120 b126)
    (p52 : noABA (!b110) (!b55) (!b33))
    (p53 : noABA b101 b107 b110)
    (p55 : noABA b78 b98 b120)
    (p59 : noABA b11 b45 b46)
    (p61 : noABA (!b116) (!b51) (!b40))
    (p62 : noABA b51 b123 b125)
    (p63 : noABA (!b126) (!b110) (!b109))
    (e124 : b124 = false)
    (e123 : b123 = false)
    (e119 : b119 = false)
    (e109 : b109 = false)
    (e100 : b100 = false)
    (e98 : b98 = false)
    (e54 : b54 = false)
    (e49 : b49 = true)
    (e61 : b61 = true)
    (e78 : b78 = true)
    : False := by
  have e43 := force3 p26 e78 e119
  have e33 := force11 p2 e98 e43
  have e120 := force4 p55 e78 e98
  exact branch (x := b35)
    (fun e35 => (by
      have e111 := force4 p25 e35 e100
      have e20 := force3 p30 e35 e54
      exact branch (x := b26)
        (fun e26 => (by
          have e101 := force4 p36 e26 e100
          exact branch (x := b117)
            (fun e117 => (by
              exact branch (x := b125)
                (fun e125 => (by
                  have e106 := force26 p15 e125 e111
                  have e116 := force7 p47 e106 e100
                  have e51 := force9 p62 e123 e125
                  have e30 := force11 p33 e51 e35
                  have e40 := force0 p29 e30 e49
                  exact Bool.noConfusion (e116.symm.trans (force5 p61 e51 e40))))
                (fun e125 => (by
                  have e107 := force3 p9 e117 e125
                  have e110 := force8 p53 e101 e107
                  have e55 := force6 p52 e110 e33
                  have e126 := force4 p50 e55 e120
                  exact Bool.noConfusion (e126.symm.trans (force7 p63 e110 e109))))))
            (fun e117 => (by
              have e95 := force24 p42 e117 e101
              have e114 := force12 p19 e95 e117
              exact Bool.noConfusion (e124.symm.trans (force22 p48 e117 e114))))))
        (fun e26 => (by
          have e6 := force9 p32 e26 e35
          have e71 := force8 p10 e6 e61
          have e21 := force10 p14 e71 e6
          have e18 := force12 p23 e6 e21
          exact Bool.noConfusion (e18.symm.trans (force3 p44 e20 e21))))))
    (fun e35 => (by
      have e45 := force12 p5 e35 e54
      have e26 := force29 p4 e100 e45
      have e6 := force3 p32 e26 e35
      have e101 := force4 p36 e26 e100
      exact branch (x := b110)
        (fun e110 => (by
          have e55 := force6 p52 e110 e33
          have e126 := force4 p50 e55 e120
          exact Bool.noConfusion (e126.symm.trans (force7 p63 e110 e109))))
        (fun e110 => (by
          exact branch (x := b117)
            (fun e117 => (by
              exact branch (x := b121)
                (fun e121 => (by
                  have e81 := force9 p12 e120 e121
                  exact branch (x := b71)
                    (fun e71 => (by
                      have e21 := force3 p3 e71 e81
                      have e18 := force0 p23 e6 e21
                      have e20 := force0 p44 e18 e21
                      have e11 := force0 p22 e6 e20
                      have e46 := force4 p59 e11 e45
                      have e56 := force4 p11 e21 e46
                      exact Bool.noConfusion (e121.symm.trans (force21 p43 e56 e46))))
                    (fun e71 => (by
                      have e21 := force19 p14 e71 e6
                      have e18 := force0 p23 e6 e21
                      have e20 := force0 p44 e18 e21
                      have e11 := force0 p22 e6 e20
                      have e46 := force4 p59 e11 e45
                      have e56 := force4 p11 e21 e46
                      exact Bool.noConfusion (e121.symm.trans (force21 p43 e56 e46))))))
                (fun e121 => (by
                  have e46 := force3 p34 e117 e121
                  have e56 := force25 p43 e121 e46
                  have e21 := force3 p11 e46 e56
                  have e18 := force0 p23 e6 e21
                  have e20 := force0 p44 e18 e21
                  have e11 := force0 p22 e6 e20
                  exact Bool.noConfusion (e11.symm.trans (force9 p59 e45 e46))))))
            (fun e117 => (by
              have e95 := force24 p42 e117 e101
              have e114 := force12 p19 e95 e117
              exact Bool.noConfusion (e124.symm.trans (force22 p48 e117 e114))))))))

theorem step8 {b6 b11 b18 b20 b21 b26 b30 b33 b35 b36 b40 b43 b45 b46 b49 b51 b54 b55 b56 b61 b68 b71 b78 b81 b95 b98 b100 b101 b106 b107 b109 b110 b111 b114 b116 b117 b119 b120 b121 b123 b124 b125 b126 : Bool}
    (p2 : noABA (!b98) (!b43) (!b33))
    (p3 : noABA b21 b71 b81)
    (p4 : noABA (!b100) b45 (!b26))
    (p5 : noABA b35 b45 b54)
    (p6 : noABA b36 b71 b101)
    (p7 : noABA (!b78) (!b68) (!b61))
    (p9 : noABA b107 b117 b125)
    (p10 : noABA b6 b61 b71)
    (p11 : noABA b21 b46 b56)
    (p12 : noABA b81 b120 b121)
    (p13 : noABA b61 b68 b71)
    (p14 : noABA b71 (!b21) (!b6))
    (p15 : noABA (!b125) (!b111) b106)
    (p19 : noABA b95 b114 b117)
    (p20 : noABA (!b121) (!b111) b101)
    (p21 : noABA (!b98) b68 (!b61))
    (p22 : noABA b6 b11 b20)
    (p23 : noABA b6 b18 b21)
    (p25 : noABA b35 b100 b111)
    (p26 : noABA b43 b78 b119)
    (p29 : noABA b30 b40 b49)
    (p30 : noABA b20 b35 b54)
    (p31 : noABA b61 b98 b100)
    (p32 : noABA b6 b26 b35)
    (p33 : noABA (!b51) (!b35) (!b30))
    (p34 : noABA b46 b117 b121)
    (p36 : noABA b26 b100 b101)
    (p39 : noABA b26 b43 b45)
    (p40 : noABA b11 b61 b78)
    (p41 : noABA b21 b36 b46)
    (p42 : noABA b117 (!b101) (!b95))
    (p43 : noABA (!b121) (!b56) b46)
    (p44 : noABA b18 b20 b21)
    (p47 : noABA (!b116) (!b106) (!b100))
    (p48 : noABA (!b124) b117 (!b114))
    (p50 : noABA b55 b120 b126)
    (p52 : noABA (!b110) (!b55) (!b33))
    (p53 : noABA b101 b107 b110)
    (p55 : noABA b78 b98 b120)
    (p58 : noABA (!b121) (!b120) (!b119))
    (p59 : noABA b11 b45 b46)
    (p61 : noABA (!b116) (!b51) (!b40))
    (p62 : noABA b51 b123 b125)
    (p63 : noABA (!b126) (!b110) (!b109))
    (e124 : b124 = false)
    (e123 : b123 = false)
    (e119 : b119 = false)
    (e109 : b109 = false)
    (e54 : b54 = false)
    (e49 : b49 = true)
    (e68 : b68 = true)
    : False := by
  exact branch (x := b61)
    (fun e61 => (by
      have e98 := force17 p21 e68 e61
      have e100 := force4 p31 e61 e98
      exact branch (x := b78)
        (fun e78 => step7 p2 p3 p4 p5 p9 p10 p11 p12 p14 p15 p19 p22 p23 p25 p26 p29 p30 p32 p33 p34 p36 p42 p43 p44 p47 p48 p50 p52 p53 p55 p59 p61 p62 p63 e124 e123 e119 e109 e100 e98 e54 e49 e61 e78)
        (fun e78 => (by
          have e11 := force3 p40 e61 e78
          exact branch (x := b35)
            (fun e35 => (by
              have e111 := force4 p25 e35 e100
              have e20 := force3 p30 e35 e54
              exact branch (x := b26)
                (fun e26 => (by
                  have e101 := force4 p36 e26 e100
                  have e121 := force21 p20 e111 e101
                  have e120 := force20 p58 e121 e119
                  exact branch (x := b117)
                    (fun e117 => (by
                      have e46 := force3 p34 e117 e121
                      have e45 := force0 p59 e11 e46
                      have e43 := force0 p39 e26 e45
                      have e33 := force11 p2 e98 e43
                      exact branch (x := b125)
                        (fun e125 => (by
                          have e106 := force26 p15 e125 e111
                          have e116 := force7 p47 e106 e100
                          have e51 := force9 p62 e123 e125
                          have e30 := force11 p33 e51 e35
                          have e40 := force0 p29 e30 e49
                          exact Bool.noConfusion (e116.symm.trans (force5 p61 e51 e40))))
                        (fun e125 => (by
                          have e107 := force3 p9 e117 e125
                          have e110 := force8 p53 e101 e107
                          have e55 := force6 p52 e110 e33
                          have e126 := force4 p50 e55 e120
                          exact Bool.noConfusion (e126.symm.trans (force7 p63 e110 e109))))))
                    (fun e117 => (by
                      have e95 := force24 p42 e117 e101
                      have e114 := force12 p19 e95 e117
                      exact Bool.noConfusion (e124.symm.trans (force22 p48 e117 e114))))))
                (fun e26 => (by
                  have e6 := force9 p32 e26 e35
                  have e71 := force8 p10 e6 e61
                  have e21 := force10 p14 e71 e6
                  have e18 := force12 p23 e6 e21
                  exact Bool.noConfusion (e18.symm.trans (force3 p44 e20 e21))))))
            (fun e35 => (by
              have e45 := force12 p5 e35 e54
              have e26 := force29 p4 e100 e45
              have e6 := force3 p32 e26 e35
              have e101 := force4 p36 e26 e100
              have e46 := force4 p59 e11 e45
              exact branch (x := b21)
                (fun e21 => (by
                  have e56 := force4 p11 e21 e46
                  have e121 := force21 p43 e56 e46
                  have e117 := force12 p34 e46 e121
                  have e95 := force24 p42 e117 e101
                  have e114 := force12 p19 e95 e117
                  exact Bool.noConfusion (e124.symm.trans (force22 p48 e117 e114))))
                (fun e21 => (by
                  have e71 := force27 p14 e21 e6
                  have e36 := force3 p6 e71 e101
                  exact Bool.noConfusion (e21.symm.trans (force3 p41 e36 e46))))))))))
    (fun e61 => (by
      have e78 := force7 p7 e68 e61
      have e71 := force8 p13 e61 e68
      have e6 := force9 p10 e61 e71
      have e21 := force10 p14 e71 e6
      have e18 := force12 p23 e6 e21
      have e43 := force3 p26 e78 e119
      have e20 := force12 p44 e18 e21
      have e35 := force12 p30 e20 e54
      have e45 := force12 p5 e35 e54
      have e26 := force12 p32 e6 e35
      exact Bool.noConfusion (e26.symm.trans (force3 p39 e43 e45))))

theorem step9 {b6 b11 b15 b18 b20 b21 b26 b30 b33 b35 b36 b40 b43 b45 b46 b49 b51 b54 b55 b56 b61 b65 b68 b71 b78 b81 b84 b86 b87 b89 b90 b91 b95 b98 b100 b101 b106 b107 b109 b110 b111 b114 b116 b117 b119 b120 b121 b123 b124 b125 b126 : Bool}
    (p0 : noABA (!b123) b86 (!b84))
    (p1 : noABA (!b123) (!b54) (!b51))
    (p2 : noABA (!b98) (!b43) (!b33))
    (p3 : noABA b21 b71 b81)
    (p4 : noABA (!b100) b45 (!b26))
    (p5 : noABA b35 b45 b54)
    (p6 : noABA b36 b71 b101)
    (p7 : noABA (!b78) (!b68) (!b61))
    (p8 : noABA (!b84) (!b68) (!b65))
    (p9 : noABA b107 b117 b125)
    (p10 : noABA b6 b61 b71)
    (p11 : noABA b21 b46 b56)
    (p12 : noABA b81 b120 b121)
    (p13 : noABA b61 b68 b71)
    (p14 : noABA b71 (!b21) (!b6))
    (p15 : noABA (!b125) (!b111) b106)
    (p16 : noABA b36 b71 b110)
    (p17 : noABA b18 b84 b90)
    (p18 : noABA b15 b86 b87)
    (p19 : noABA b95 b114 b117)
    (p20 : noABA (!b121) (!b111) b101)
    (p21 : noABA (!b98) b68 (!b61))
    (p22 : noABA b6 b11 b20)
    (p23 : noABA b6 b18 b21)
    (p24 : noABA b15 b84 b86)
    (p25 : noABA b35 b100 b111)
    (p26 : noABA b43 b78 b119)
    (p27 : noABA b68 b98 b109)
    (p28 : noABA b43 b114 b120)
    (p29 : noABA b30 b40 b49)
    (p30 : noABA b20 b35 b54)
    (p31 : noABA b61 b98 b100)
    (p32 : noABA b6 b26 b35)
    (p33 : noABA (!b51) (!b35) (!b30))
    (p34 : noABA b46 b117 b121)
    (p35 : noABA (!b90) (!b87) (!b84))
    (p36 : noABA b26 b100 b101)
    (p37 : noABA (!b65) (!b30) (!b6))
    (p38 : noABA b54 b109 b123)
    (p39 : noABA b26 b43 b45)
    (p40 : noABA b11 b61 b78)
    (p41 : noABA b21 b36 b46)
    (p42 : noABA b117 (!b101) (!b95))
    (p43 : noABA (!b121) (!b56) b46)
    (p44 : noABA b18 b20 b21)
    (p45 : noABA b68 b78 b89)
    (p46 : noABA b54 b119 b123)
    (p47 : noABA (!b116) (!b106) (!b100))
    (p48 : noABA (!b124) b117 (!b114))
    (p49 : noABA b89 b119 b123)
    (p50 : noABA b55 b120 b126)
    (p51 : noABA b65 b84 b87)
    (p52 : noABA (!b110) (!b55) (!b33))
    (p53 : noABA b101 b107 b110)
    (p54 : noABA (!b123) b54 (!b49))
    (p55 : noABA b78 b98 b120)
    (p56 : noABA (!b125) (!b91) b87)
    (p57 : noABA b91 b121 b125)
    (p58 : noABA (!b121) (!b120) (!b119))
    (p59 : noABA b11 b45 b46)
    (p60 : noABA b84 b123 b124)
    (p61 : noABA (!b116) (!b51) (!b40))
    (p62 : noABA b51 b123 b125)
    (p63 : noABA (!b126) (!b110) (!b109))
    (e123 : b123 = false)
    : False := by
  exact branch (x := b54)
    (fun e54 => (by
      have e51 := force11 p1 e123 e54
      have e125 := force4 p62 e51 e123
      exact branch (x := b35)
        (fun e35 => (by
          have e45 := force0 p5 e35 e54
          exact branch (x := b26)
            (fun e26 => (by
              have e100 := force17 p4 e45 e26
              have e111 := force4 p25 e35 e100
              have e101 := force4 p36 e26 e100
              have e121 := force21 p20 e111 e101
              have e43 := force0 p39 e26 e45
              exact branch (x := b117)
                (fun e117 => (by
                  have e107 := force3 p9 e117 e125
                  have e46 := force3 p34 e117 e121
                  have e56 := force25 p43 e121 e46
                  have e21 := force3 p11 e46 e56
                  have e36 := force0 p41 e21 e46
                  have e110 := force8 p53 e101 e107
                  have e71 := force0 p16 e36 e110
                  have e6 := force16 p14 e71 e21
                  have e61 := force0 p10 e6 e71
                  have e68 := force0 p13 e61 e71
                  have e98 := force17 p21 e68 e61
                  have e33 := force11 p2 e98 e43
                  have e109 := force4 p27 e68 e98
                  have e55 := force6 p52 e110 e33
                  have e126 := force7 p63 e110 e109
                  have e120 := force0 p50 e55 e126
                  have e78 := force9 p55 e98 e120
                  have e119 := force4 p26 e43 e78
                  exact Bool.noConfusion (e121.symm.trans (force7 p58 e120 e119))))
                (fun e117 => (by
                  have e95 := force24 p42 e117 e101
                  have e114 := force12 p19 e95 e117
                  have e124 := force22 p48 e117 e114
                  have e84 := force9 p60 e123 e124
                  have e86 := force28 p0 e123 e84
                  have e15 := force9 p24 e84 e86
                  have e87 := force8 p18 e15 e86
                  have e90 := force7 p35 e87 e84
                  have e18 := force9 p17 e84 e90
                  have e65 := force9 p51 e84 e87
                  have e68 := force20 p8 e84 e65
                  exact branch (x := b98)
                    (fun e98 => (by
                      have e61 := force3 p31 e98 e100
                      have e71 := force4 p13 e61 e68
                      have e6 := force3 p10 e61 e71
                      have e21 := force19 p14 e71 e6
                      exact Bool.noConfusion (e6.symm.trans (force9 p23 e18 e21))))
                    (fun e98 => (by
                      have e61 := force29 p21 e98 e68
                      have e71 := force4 p13 e61 e68
                      have e6 := force3 p10 e61 e71
                      have e21 := force19 p14 e71 e6
                      exact Bool.noConfusion (e6.symm.trans (force9 p23 e18 e21))))))))
            (fun e26 => step5 p0 p3 p6 p8 p10 p11 p12 p13 p14 p17 p18 p19 p21 p22 p23 p24 p31 p32 p34 p35 p36 p40 p41 p42 p43 p44 p48 p51 p55 p56 p57 p59 p60 e125 e123 e26 e35 e45)))
        (fun e35 => step6 p0 p2 p4 p6 p8 p10 p11 p13 p14 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p27 p28 p30 p31 p32 p33 p34 p35 p36 p37 p41 p42 p43 p44 p45 p48 p49 p50 p51 p52 p55 p56 p57 p58 p59 p60 p63 e125 e123 e35 e51 e54)))
    (fun e54 => (by
      have e109 := force12 p38 e54 e123
      have e119 := force12 p46 e54 e123
      have e49 := force29 p54 e123 e54
      exact branch (x := b84)
        (fun e84 => (by
          have e124 := force4 p60 e84 e123
          exact branch (x := b68)
            (fun e68 => step8 p2 p3 p4 p5 p6 p7 p9 p10 p11 p12 p13 p14 p15 p19 p20 p21 p22 p23 p25 p26 p29 p30 p31 p32 p33 p34 p36 p39 p40 p41 p42 p43 p44 p47 p48 p50 p52 p53 p55 p58 p59 p61 p62 p63 e124 e123 e119 e109 e54 e49 e68)
            (fun e68 => (by
              have e98 := force12 p27 e68 e109
              have e61 := force29 p21 e98 e68
              have e78 := force5 p7 e68 e61
              have e71 := force4 p13 e61 e68
              have e6 := force3 p10 e61 e71
              have e21 := force19 p14 e71 e6
              have e100 := force4 p31 e61 e98
              have e11 := force3 p40 e61 e78
              exact branch (x := b46)
                (fun e46 => (by
                  have e36 := force0 p41 e21 e46
                  have e101 := force4 p6 e36 e71
                  have e110 := force4 p16 e36 e71
                  have e107 := force12 p53 e101 e110
                  have e45 := force0 p59 e11 e46
                  have e35 := force3 p5 e45 e54
                  have e111 := force4 p25 e35 e100
                  exact branch (x := b125)
                    (fun e125 => (by
                      have e106 := force26 p15 e125 e111
                      have e116 := force7 p47 e106 e100
                      have e51 := force9 p62 e123 e125
                      have e30 := force11 p33 e51 e35
                      have e40 := force0 p29 e30 e49
                      exact Bool.noConfusion (e116.symm.trans (force5 p61 e51 e40))))
                    (fun e125 => (by
                      have e117 := force12 p9 e107 e125
                      have e95 := force24 p42 e117 e101
                      have e114 := force12 p19 e95 e117
                      exact Bool.noConfusion (e124.symm.trans (force22 p48 e117 e114))))))
                (fun e46 => (by
                  have e56 := force4 p11 e21 e46
                  have e121 := force21 p43 e56 e46
                  have e117 := force12 p34 e46 e121
                  have e114 := force29 p48 e124 e117
                  have e95 := force3 p19 e114 e117
                  have e101 := force19 p42 e117 e95
                  have e26 := force9 p36 e100 e101
                  have e45 := force28 p4 e100 e26
                  have e35 := force3 p5 e45 e54
                  exact Bool.noConfusion (e6.symm.trans (force9 p32 e26 e35))))))))
        (fun e84 => (by
          have e86 := force28 p0 e123 e84
          have e15 := force9 p24 e84 e86
          have e87 := force8 p18 e15 e86
          have e90 := force7 p35 e87 e84
          have e18 := force9 p17 e84 e90
          have e65 := force9 p51 e84 e87
          have e68 := force20 p8 e84 e65
          have e98 := force12 p27 e68 e109
          have e61 := force29 p21 e98 e68
          have e71 := force4 p13 e61 e68
          have e6 := force3 p10 e61 e71
          have e21 := force19 p14 e71 e6
          exact Bool.noConfusion (e6.symm.trans (force9 p23 e18 e21))))))

theorem step10 {b6 b11 b15 b18 b20 b21 b26 b30 b33 b35 b36 b40 b43 b45 b46 b49 b51 b54 b55 b56 b61 b65 b68 b71 b78 b81 b84 b86 b87 b89 b90 b91 b95 b98 b100 b101 b106 b107 b109 b110 b111 b114 b116 b117 b119 b120 b121 b123 b124 b125 b126 : Bool}
    (p0 : noABA (!b123) b86 (!b84))
    (p1 : noABA (!b123) (!b54) (!b51))
    (p2 : noABA (!b98) (!b43) (!b33))
    (p3 : noABA b21 b71 b81)
    (p4 : noABA (!b100) b45 (!b26))
    (p5 : noABA b35 b45 b54)
    (p6 : noABA b36 b71 b101)
    (p7 : noABA (!b78) (!b68) (!b61))
    (p8 : noABA (!b84) (!b68) (!b65))
    (p9 : noABA b107 b117 b125)
    (p10 : noABA b6 b61 b71)
    (p11 : noABA b21 b46 b56)
    (p12 : noABA b81 b120 b121)
    (p13 : noABA b61 b68 b71)
    (p14 : noABA b71 (!b21) (!b6))
    (p15 : noABA (!b125) (!b111) b106)
    (p16 : noABA b36 b71 b110)
    (p17 : noABA b18 b84 b90)
    (p18 : noABA b15 b86 b87)
    (p19 : noABA b95 b114 b117)
    (p20 : noABA (!b121) (!b111) b101)
    (p21 : noABA (!b98) b68 (!b61))
    (p22 : noABA b6 b11 b20)
    (p23 : noABA b6 b18 b21)
    (p24 : noABA b15 b84 b86)
    (p25 : noABA b35 b100 b111)
    (p26 : noABA b43 b78 b119)
    (p27 : noABA b68 b98 b109)
    (p28 : noABA b43 b114 b120)
    (p29 : noABA b30 b40 b49)
    (p30 : noABA b20 b35 b54)
    (p31 : noABA b61 b98 b100)
    (p32 : noABA b6 b26 b35)
    (p33 : noABA (!b51) (!b35) (!b30))
    (p34 : noABA b46 b117 b121)
    (p35 : noABA (!b90) (!b87) (!b84))
    (p36 : noABA b26 b100 b101)
    (p37 : noABA (!b65) (!b30) (!b6))
    (p38 : noABA b54 b109 b123)
    (p39 : noABA b26 b43 b45)
    (p40 : noABA b11 b61 b78)
    (p41 : noABA b21 b36 b46)
    (p42 : noABA b117 (!b101) (!b95))
    (p43 : noABA (!b121) (!b56) b46)
    (p44 : noABA b18 b20 b21)
    (p45 : noABA b68 b78 b89)
    (p46 : noABA b54 b119 b123)
    (p47 : noABA (!b116) (!b106) (!b100))
    (p48 : noABA (!b124) b117 (!b114))
    (p49 : noABA b89 b119 b123)
    (p50 : noABA b55 b120 b126)
    (p51 : noABA b65 b84 b87)
    (p52 : noABA (!b110) (!b55) (!b33))
    (p53 : noABA b101 b107 b110)
    (p54 : noABA (!b123) b54 (!b49))
    (p55 : noABA b78 b98 b120)
    (p56 : noABA (!b125) (!b91) b87)
    (p57 : noABA b91 b121 b125)
    (p58 : noABA (!b121) (!b120) (!b119))
    (p59 : noABA b11 b45 b46)
    (p60 : noABA b84 b123 b124)
    (p61 : noABA (!b116) (!b51) (!b40))
    (p62 : noABA b51 b123 b125)
    (p63 : noABA (!b126) (!b110) (!b109))
    : False := by
  exact branch (x := b123)
    (fun e123 => step4 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 p44 p45 p46 p47 p48 p49 p50 p51 p52 p53 p54 p55 p56 p57 p58 p59 p60 p61 p62 p63 e123)
    (fun e123 => step9 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 p44 p45 p46 p47 p48 p49 p50 p51 p52 p53 p54 p55 p56 p57 p58 p59 p60 p61 p62 p63 e123)

end OMA.Aux_mo_218560

-- Instantiate the Boolean contradiction with the two families of constraints.
theorem OMA.solution : type_of% @OMA.S_mo_218560.main := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · rintro ⟨s, h, g⟩
    exact @OMA.Aux_mo_218560.step10
      (s 0 1 2 8)
      (s 0 1 3 8)
      (s 0 1 4 8)
      (s 0 1 5 8)
      (s 0 1 6 8)
      (s 0 1 7 8)
      (s 0 2 3 8)
      (s 0 2 4 8)
      (s 0 2 5 8)
      (s 0 2 6 8)
      (s 0 2 7 8)
      (s 0 3 4 8)
      (s 0 3 5 8)
      (s 0 3 6 8)
      (s 0 3 7 8)
      (s 0 4 5 8)
      (s 0 4 6 8)
      (s 0 5 6 8)
      (s 0 5 7 8)
      (s 0 6 7 8)
      (s 1 2 3 8)
      (s 1 2 4 8)
      (s 1 2 5 8)
      (s 1 2 7 8)
      (s 1 3 5 8)
      (s 1 3 7 8)
      (s 1 4 5 8)
      (s 1 4 6 8)
      (s 1 4 7 8)
      (s 1 5 6 8)
      (s 1 5 7 8)
      (s 1 6 7 8)
      (s 2 3 4 8)
      (s 2 3 5 8)
      (s 2 3 6 8)
      (s 2 3 7 8)
      (s 2 4 6 8)
      (s 2 4 7 8)
      (s 2 5 6 8)
      (s 2 5 7 8)
      (s 2 6 7 8)
      (s 3 4 5 8)
      (s 3 4 6 8)
      (s 3 4 7 8)
      (s 3 5 6 8)
      (s 3 5 7 8)
      (s 3 6 7 8)
      (s 4 5 6 8)
      (s 4 5 7 8)
      (s 4 6 7 8)
      (s 5 6 7 8)
      (g 4 8 1 5 6 (by decide))
      (g 6 8 0 4 5 (by decide))
      (g 5 8 0 2 3 (by decide))
      (h 1 7 8 0 2 3 (by decide))
      (g 3 8 0 2 6 (by decide))
      (h 0 6 8 2 3 5 (by decide))
      (h 2 7 8 0 1 3 (by decide))
      (g 1 8 2 3 5 (by decide))
      (g 1 8 2 4 5 (by decide))
      (h 4 7 8 2 3 6 (by decide))
      (h 1 2 8 0 3 7 (by decide))
      (h 0 7 8 1 3 6 (by decide))
      (h 3 7 8 1 5 6 (by decide))
      (h 1 2 8 3 5 7 (by decide))
      (g 1 8 0 2 7 (by decide))
      (g 6 8 2 4 7 (by decide))
      (h 2 7 8 0 1 5 (by decide))
      (h 1 5 8 0 4 7 (by decide))
      (h 1 4 8 0 6 7 (by decide))
      (h 3 4 8 2 5 7 (by decide))
      (g 7 8 2 3 6 (by decide))
      (g 2 8 1 3 5 (by decide))
      (h 0 1 8 2 3 6 (by decide))
      (h 0 1 8 2 5 7 (by decide))
      (h 1 4 8 0 5 6 (by decide))
      (h 2 6 8 0 3 7 (by decide))
      (h 3 5 8 0 1 6 (by decide))
      (h 2 5 8 1 3 6 (by decide))
      (h 3 5 8 0 4 7 (by decide))
      (h 0 4 8 2 3 5 (by decide))
      (h 0 6 8 1 2 5 (by decide))
      (h 2 3 8 1 5 6 (by decide))
      (h 0 2 8 1 3 6 (by decide))
      (g 0 8 2 4 6 (by decide))
      (h 3 7 8 0 4 6 (by decide))
      (g 1 8 4 5 7 (by decide))
      (h 2 3 8 0 6 7 (by decide))
      (g 2 8 0 1 4 (by decide))
      (h 5 6 8 0 2 4 (by decide))
      (h 0 3 8 2 5 6 (by decide))
      (h 1 3 8 0 2 5 (by decide))
      (h 0 7 8 1 2 3 (by decide))
      (g 3 8 2 4 7 (by decide))
      (g 7 8 0 3 6 (by decide))
      (h 0 1 8 5 6 7 (by decide))
      (h 1 5 8 2 3 6 (by decide))
      (h 5 6 8 0 3 4 (by decide))
      (g 6 8 2 3 4 (by decide))
      (g 4 8 3 5 7 (by decide))
      (h 5 6 8 1 3 4 (by decide))
      (h 5 7 8 0 3 6 (by decide))
      (h 1 4 8 2 5 7 (by decide))
      (g 5 8 0 2 7 (by decide))
      (h 2 7 8 3 4 5 (by decide))
      (g 5 8 0 4 6 (by decide))
      (h 3 5 8 1 2 7 (by decide))
      (g 7 8 1 4 6 (by decide))
      (h 6 7 8 1 3 4 (by decide))
      (g 3 8 5 6 7 (by decide))
      (h 0 3 8 1 6 7 (by decide))
      (h 4 5 8 1 6 7 (by decide))
      (g 4 8 0 3 6 (by decide))
      (h 4 6 8 0 5 7 (by decide))
      (g 5 8 2 6 7 (by decide))
