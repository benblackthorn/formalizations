module

public import ConductorDescent.NineMotion.Middle.Verify
import ConductorDescent.NineMotion.Middle.Group1
import ConductorDescent.NineMotion.Middle.Group8187
import ConductorDescent.NineMotion.Middle.Group13428
import ConductorDescent.NineMotion.Middle.Group19137
import ConductorDescent.NineMotion.Middle.Group23438
import ConductorDescent.NineMotion.Middle.Group26404
import ConductorDescent.NineMotion.Middle.Group29594
import ConductorDescent.NineMotion.Middle.Group34537
import ConductorDescent.NineMotion.Middle.Group39796
import ConductorDescent.NineMotion.Middle.Group46128
import ConductorDescent.NineMotion.Middle.Group52976
import ConductorDescent.NineMotion.Middle.Group58687
import ConductorDescent.NineMotion.Middle.Group66110
import ConductorDescent.NineMotion.Middle.Group77181
import ConductorDescent.NineMotion.Middle.Group87883
import ConductorDescent.NineMotion.Middle.Group97636
import ConductorDescent.NineMotion.Middle.Group108628

/-!
# The surviving nonzero keys

The intervals of keys are disjoint. Their last records supply
117,494 different keys and cover every step for each of them.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Certificates

open Panel Catalogue

theorem nonzero : Tally (covered Listed) 134482602 246044071 117494 := by
  have h1 := Tally.join (k := 13427) group1 group8187
    (by decide) (by decide) (by decide) (by decide)
  have h2 := Tally.join (k := 19136) h1 group13428
    (by decide) (by decide) (by decide) (by decide)
  have h3 := Tally.join (k := 23437) h2 group19137
    (by decide) (by decide) (by decide) (by decide)
  have h4 := Tally.join (k := 26403) h3 group23438
    (by decide) (by decide) (by decide) (by decide)
  have h5 := Tally.join (k := 29593) h4 group26404
    (by decide) (by decide) (by decide) (by decide)
  have h6 := Tally.join (k := 34536) h5 group29594
    (by decide) (by decide) (by decide) (by decide)
  have h7 := Tally.join (k := 39795) h6 group34537
    (by decide) (by decide) (by decide) (by decide)
  have h8 := Tally.join (k := 46127) h7 group39796
    (by decide) (by decide) (by decide) (by decide)
  have h9 := Tally.join (k := 52975) h8 group46128
    (by decide) (by decide) (by decide) (by decide)
  have h10 := Tally.join (k := 58686) h9 group52976
    (by decide) (by decide) (by decide) (by decide)
  have h11 := Tally.join (k := 66109) h10 group58687
    (by decide) (by decide) (by decide) (by decide)
  have h12 := Tally.join (k := 77180) h11 group66110
    (by decide) (by decide) (by decide) (by decide)
  have h13 := Tally.join (k := 87882) h12 group77181
    (by decide) (by decide) (by decide) (by decide)
  have h14 := Tally.join (k := 97635) h13 group87883
    (by decide) (by decide) (by decide) (by decide)
  have h15 := Tally.join (k := 108627) h14 group97636
    (by decide) (by decide) (by decide) (by decide)
  exact Tally.join (k := 117494) h15 group108628
    (by decide) (by decide) (by decide) (by decide)

end ConductorDescent.NineMotion.Middle.Certificates
