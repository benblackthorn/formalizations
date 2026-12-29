module

public import Cyc22DigitsLabelCentralFlatQuadFuse0
public import Cyc22DigitsLabelCentralFlatQuadFuse1
public import Cyc22DigitsLabelCentralFlatQuadFuse2
public import Cyc22DigitsLabelCentralFlatQuadFuse3

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {h r v a : F} {d : Bool} {T Y D : Keys}
  {y t : Quartet} {z : Four ℂ} {A B : Signal}

variable {u k : F} {τ : ℂ} {b c : Bool} {U V : Shore} {N : Keys}

variable {l m : Four ℤ} {δ ν : F} {α β : ℂ}

theorem flames (i : Fin 4) : ∀ j, fuseTest i j := by
  fin_cases i
  · exact flames0
  · exact flames1
  · exact flames2
  exact flames3

/-- Omitted-site count paired with a zero second component. -/
abbrev holeBin (i : Fin 4) (j : Fin (nCard i)) : ℕ × ℕ := ((fuseAt i j).omitted,0)

theorem hole_fused (i : Fin 4) (j : Fin (nCard i)) :
    Fuse (pocket i j) (cloud i) (fuseAt i j).l (fuseAt i j).m (fuseAt i j).omitted :=
  ⟨⟨(fuseAt i j).gap,(flames i j).1⟩,(flames i j).2⟩

theorem card_hole (q : C22ProjectiveRoot) (b c : Bool) (hn : h ≠ k) (r : F)
    (ha : a ≠ 0) (i : Fin 4) (j : Fin (nCard i)) :
    let p := other (Dgrid b c h k r a i j)
    p ∈ sectorMasks q 6 ∧ lineBin q p = holeBin i j := by
  refine ⟨other_sector (card_double q b c hn r ha i j).1,?_⟩
  rw [Dgrid_other]
  exact fuse_read q _ _ hn r ha (tickets i j).1 (cloud_clean i) (hole_fused i j)

/-- Both directions at precisely this ordered pair and q.
D fails to be live. Thus the pair cannot be jointly live,
even when the H marginal is (0,0). -/
theorem pin_pair (q : C22ProjectiveRoot) (b c : Bool) (hn : h ≠ k) (r : F)
    (ha : a ≠ 0) (i : Fin 4) (j : Fin (nCard i)) :
    let p := Dgrid b c h k r a i j
    p ∈ sectorMasks q 6 ∧ other p ∈ sectorMasks q 6 ∧
    lineBin q p = directed i j ∧ lineBin q (other p) = holeBin i j ∧
    ¬ Live q p :=
  ⟨(card_double q b c hn r ha i j).1,(card_hole q b c hn r ha i j).1,
    (card_double q b c hn r ha i j).2,(card_hole q b c hn r ha i j).2,
    double_off hn ha i j⟩

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
