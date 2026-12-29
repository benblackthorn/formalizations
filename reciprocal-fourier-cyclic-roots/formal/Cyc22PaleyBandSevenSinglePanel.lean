module

public import Cyc22PaleyBandSevenSingleLaw

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

/-- The mean is in the column index field. The same frame moves
all columns; the smaller class is not renumbered separately. -/
@[expose] def panel (t : Parity.Kind) : Parity.Panel :=
  t.frame.move (-Parity.centre t.frame.points) 1 one_ne_zero

/-- Quadratic coefficient given by the six pairwise panel products. -/
@[expose] def qa (p : Parity.Panel) :=
  p.a*p.b+p.a*p.c+p.a*p.d+p.b*p.c+p.b*p.d+p.c*p.d

/-- Linear coefficient given by the negated sum of triple panel products. -/
@[expose] def qb (p : Parity.Panel) :=
  -(p.a*p.b*p.c+p.a*p.b*p.d+p.a*p.c*p.d+p.b*p.c*p.d)

/-- Constant coefficient given by the product of all four panel points. -/
@[expose] def qc (p : Parity.Panel) := p.a*p.b*p.c*p.d

theorem panel_sum (t : Parity.Kind) : (panel t).total = 0 := by
  rw [panel,Parity.Panel.total_move,Parity.Panel.centre]
  have char11 : (11 : F) = 0 := by decide
  linear_combination -t.frame.total*char11

theorem panel_factor {p : Parity.Panel} (hp : p.total = 0) (x : F) :
    weight (qa p) (qb p) (qc p) x = (x-p.a)*(x-p.b)*(x-p.c)*(x-p.d) := by
  unfold weight qa qb qc
  unfold Parity.Panel.total at hp
  linear_combination x^3*hp

theorem panel_root (t : Parity.Kind) (x : F) :
    weight (qa (panel t)) (qb (panel t)) (qc (panel t)) x = 0 ↔
      x ∈ (panel t).points := by
  rw [panel_factor (panel_sum t),Parity.Panel.mem]
  simp only [mul_eq_zero,sub_eq_zero,or_assoc]

theorem panel_signature (t : Parity.Kind) :
    Signature (qa (panel t)) (qb (panel t)) (qc (panel t)) := by
  simp only [panel,qa,qb,qc,Parity.Panel.move,Parity.Panel.centre,
    Parity.Panel.total,Parity.Kind.frame]
  cases t <;> decide

theorem panel_image (t : Parity.Kind) (h d : F) (hd : d ≠ 0) :
    (Parity.draw t h d hd).points =
      (panel t).points.image (fun x => h+d*x) := by
  rw [← Parity.Panel.points_move (panel t) h d hd,panel,Parity.Panel.move_move]
  rw [Parity.draw,Parity.Panel.points_move,Parity.Panel.points_move,mul_one]
  exact Finset.image_congr fun x _ => by ring

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
