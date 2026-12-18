module

public import ConductorDescent.Applications.TripleBound
import ConductorDescent.Applications.TripleSmall
import ConductorDescent.Applications.TripleCount183
import ConductorDescent.Applications.TripleCount1207
import ConductorDescent.Applications.TripleCount2231
import ConductorDescent.Applications.TripleCount3255
import ConductorDescent.Applications.TripleCount4279
import ConductorDescent.Applications.TripleCount5303
import ConductorDescent.Applications.TripleCount6327
import ConductorDescent.Applications.TripleCount7351
import ConductorDescent.Applications.TripleCount8375
import ConductorDescent.Applications.TripleCount9399
import ConductorDescent.Applications.TripleCount10423
import ConductorDescent.Applications.TripleCount11447
import ConductorDescent.Applications.TripleFinal

/-!
# The upper bound of forty-two thousand six hundred forty

The first five windows cover sizes four and five. The next
twelve blocks each combine two full windows. The final windows
cover the last ten ordinary masks and all seventy-three
symmetric masks of size nine.
-/

public section

namespace ConductorDescent.Triples

private theorem initial : Bounded 0 183 23850 := by
  have h₁ := Bounded.append (window 0 26 11 4) (window 26 7 13 4)
  have h₂ := Bounded.append h₁ (window 33 128 10 5)
  have h₃ := Bounded.append h₂ (window 161 15 10 5)
  have h₄ := Bounded.append h₃ (window 176 7 12 5)
  exact Bounded.replace h₄ small_windows

private theorem last : Bounded 12471 83 18396 := by
  have h := Bounded.append (window 12471 10 8 9) (window 12481 73 10 9)
  exact Bounded.replace h final_windows

theorem placements_bound : placements.card ≤ 42640 := by
  apply full_bound
  have h := initial
  have h := Bounded.append h (Bounded.replace (block 183) count_183)
  have h := Bounded.append h (Bounded.replace (block 1207) count_1207)
  have h := Bounded.append h (Bounded.replace (block 2231) count_2231)
  have h := Bounded.append h (Bounded.replace (block 3255) count_3255)
  have h := Bounded.append h (Bounded.replace (block 4279) count_4279)
  have h := Bounded.append h (Bounded.replace (block 5303) count_5303)
  have h := Bounded.append h (Bounded.replace (block 6327) count_6327)
  have h := Bounded.append h (Bounded.replace (block 7351) count_7351)
  have h := Bounded.append h (Bounded.replace (block 8375) count_8375)
  have h := Bounded.append h (Bounded.replace (block 9399) count_9399)
  have h := Bounded.append h (Bounded.replace (block 10423) count_10423)
  have h := Bounded.append h (Bounded.replace (block 11447) count_11447)
  exact Bounded.append h last

end ConductorDescent.Triples
