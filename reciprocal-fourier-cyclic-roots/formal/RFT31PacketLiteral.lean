module

public import RFT31CircleLiteral

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29

open CongruenceTorus CongruenceTorus.Indexed

/-- One base-nine digit per time, j=0 least significant. The low
ternary digit is the color; the high one is signed height plus one. -/
abbrev tone (p j : ℕ) := p / 9 ^ j % 9 % 3
/-- Height component of a base-nine digit. -/
abbrev liftHeight (p j : ℕ) := p / 9 ^ j % 9 / 3

/-- File line i+1 for 1 ≤ i ≤ 29. The public index never uses the default. -/
@[expose] def source : ℕ → ℕ × ℕ
  | 1 => (5722039894223267631805983, 5414877986598904760065767)
  | 2 => (6352485333455109629006007, 3508261871966850565775823)
  | 3 => (3552055068662296268085663, 5636692148137175888741607)
  | 4 => (3925893474176578648649841, 1396484295155795176164537)
  | 5 => (6372437331580046999472567, 896275290960901535906883)
  | 6 => (2011207056367482004375281, 1380856432651186535362137)
  | 7 => (1380856432653473865981681, 3276642963448954694834457)
  | 8 => (1404490979320546095075441, 3311106342757870979193657)
  | 9 => (1396612797095901354757977, 1380725559213470277492561)
  | 10 => (3287664668237925769938777, 1404363663130346786394321)
  | 11 => (5494547168352073471702863, 5721164392215580580366007)
  | 12 => (1373081966548426403180241, 3287240825626207283940537)
  | 13 => (3979214618202493263995127, 5734302934475430138429663)
  | 14 => (3925372370424229596762321, 1373080765608329687495097)
  | 15 => (6430552282059754247143527, 838164393028627580722323)
  | 16 => (4201008327006227793777687, 5393473867121435254296807)
  | 17 => (6458998271116985589779607, 1613195861125696426608987)
  | 18 => (5974418029992796877543553, 2097776102249885138845041)
  | 19 => (3794138805416514780773073, 3972144759294852070178913)
  | 20 => (5974418029992796877543553, 5889858435191687000997393)
  | 21 => (3794138805416514780773073, 1407436802764849239149841)
  | 22 => (5486668235652822662094969, 3286708548888456624295977)
  | 23 => (5486668235652822662094969, 5222038327986592484102889)
  | 24 => (3067377862928113907567769, 1398574016592855710629497)
  | 25 => (3067377862928113907567769, 3333903795690991570436409)
  | 26 => (5652568146875416004937207, 806765736884126841766587)
  | 27 => (5167987905751227292701153, 1291345978008315554002641)
  | 28 => (5406999053899653950457873, 5230901114158586012623233)
  | 29 => (5167987905751227292701153, 5260480257759820029775233)
  | _ => (0, 0)

/-- Starting pair from the list with indices beginning at one. -/
abbrev ordered (i : Fin 29) : ℕ × ℕ := source (i.val+1)

/-- Initial letter from the tone of a packed word. -/
noncomputable abbrev start (p : ℕ) (u : ℂ) (j : ZMod 26) : ℂ := u ^ tone p j.val
/-- Signed height obtained by subtracting one from the stored level. -/
abbrev height (p : ℕ) (j : ZMod 26) : ℤ := (liftHeight p j.val : ℤ) - 1
/-- Word on the parameter circle with the decoded initial letters and heights. -/
noncomputable abbrev shore (p : ℕ) (u t : ℂ) := original (start p u) (height p) t

/-- File-order presentations only; no identification of them with different orbits. -/
@[expose] def actual29 : Prop :=
  ∀ (i : Fin 29) (u : ℂ), IsPrimitiveRoot u 3 →
    (∀ t : ℂ, t ≠ 0 → mating (shore (ordered i).1 u t) (shore (ordered i).2 u t)) ∧
    (∀ t : ℂ, IsOfFinOrder t →
      (mateFibre (shore (ordered i).1 u t)).Finite ∧
      (mateFibre (shore (ordered i).2 u t)).Finite)

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29
