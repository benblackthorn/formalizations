module

public import Cyc22EraseLiveThreeBalanced

public section

/- Solve two equations before the bounded key check. In particular, do
   not enumerate hole triples or assume they are disjoint from the input. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix
open scoped BigOperators Classical
open Moment

/-- Triad mean shifted by the chosen center. -/
@[expose] def centerAt (t : Triad) (g : Axis) := mean t-g
/-- Adjusted quadratic invariant at the chosen center. -/
@[expose] def pairAt (t : Triad) (g : Axis) := 10*p t-6*g^2*6
/-- Adjusted cubic invariant incorporating the quadratic correction. -/
@[expose] def cubeAt (t : Triad) (g : Axis) :=
  10*r t-(2*(g*p t)+7*(g*pairAt t g)+(10*p t+10*pairAt t g)*(2*centerAt t g))*10 +
    (7*g^3+6*(3*g^2*(2*centerAt t g)))*20

theorem solve {t s : Triad} (z : SymOK t s) :
    mean s=centerAt t (diff t s) ∧ p s=pairAt t (diff t s) ∧ r s=cubeAt t (diff t s) := by
  obtain ⟨a,b⟩ := z
  have m : mean s=centerAt t (diff t s) := by unfold centerAt diff; ring
  have ten : (10:Axis) = -1 := by decide
  have f : p s=pairAt t (diff t s) := by
    calc
      _ = p s + (10*p t+10*p s - 6*diff t s^2*6) := by rw [a,add_zero]
      _ = _ := by unfold pairAt; rw [ten]; ring
  refine ⟨m,f,?_⟩
  calc
    _ = r s + (10*r t+10*r s -
        (2*(diff t s*p t)+7*(diff t s*p s)+(10*p t+10*p s)*twice s)*10 +
        (7*diff t s^3+6*(3*diff t s^2*twice s))*20) := by rw [b,add_zero]
    _ = _ := by
      unfold cubeAt twice
      rw [← f,← m,ten]
      ring

theorem two_offsets {y : Axis} {s : Triad} (h : y=2 ∨ y=3) (ss : Separate s)
    (z : Checked symmetric (I y) s) :
    y=3 ∧ (diff (I y) s=2 ∨ diff (I y) s=9) := by
  obtain ⟨_,u,v⟩ := solve (both_digits z)
  have nz : p s ≠ 0 := normalized_e2 (keep_separate ss _) (centered _)
  have f := sqrule ss
  rw [u] at nz
  rw [u,v] at f
  have k : ∀ i : Axis, i=2 ∨ i=3 → ∀ g : Axis,
      pairAt (I i) g ≠ 0 →
      (cubeAt (I i) g)^2 =
        (if pairAt (I i) g ∈ Half.squares then 4*(pairAt (I i) g)^3 else 0) →
      i=3 ∧ (g=2 ∨ g=9) := by decide
  exact k y h _ nz f

theorem forbidden {s : Triad} (z : Checked symmetric (I 3) s)
    (h : diff (I 3) s=9)
    (over : (Triple.triple (I 3) ∩ Triple.triple s).card ≤ 1) : False := by
  obtain ⟨m,a,b⟩ := solve (both_digits z)
  rw [h] at m a b
  have k : ∀ i j : Axis, 4*i=4*j → i=j := by decide
  have mm : mass s=mass (9,0,1) := k _ _ (m.trans (by decide))
  have pp : p s=p (9,0,1) := a.trans (by decide)
  have rr : r s=r (9,0,1) := b.trans (by decide)
  have e : Triple.triple s = Triple.triple (9,0,1) := by
    ext i
    exact ⟨fun u => same_keys mm pp rr u,fun u => same_keys mm.symm pp.symm rr.symm u⟩
  rw [e] at over
  exact (show ¬ (Triple.triple (I 3) ∩ Triple.triple (9,0,1)).card ≤ 1 by decide) over

theorem last_digit {s : Triad} (z : Checked symmetric (I 3) s)
    (h : diff (I 3) s=2) : False := by
  obtain ⟨m,a,b⟩ := solve (both_digits z)
  rw [h] at m a b
  have mm : mean s=mean (5,7,8) := m.trans (by decide)
  have pp : p s=p (5,7,8) := a.trans (by decide)
  have rr : r s=r (5,7,8) := b.trans (by decide)
  have e (x y : Axis) :
      probe10 (L x y) (H x y) (I 3) s = probe10 (L x y) (H x y) (I 3) (5,7,8) := by
    unfold p at pp
    unfold r at rr
    simp only [probe10,d4,d3,d2,d1,mm,pp,rr]
  have t := z.tenth
  simp only [e] at t
  exact (show bill symmetric
    (fun x y => probe10 (L x y) (H x y) (I 3) (5,7,8)) ≠ 0 by decide) t

theorem symmetric_out {y : Axis} {s : Triad} (h : y=2 ∨ y=3) (ss : Separate s)
    (z : Checked symmetric (I y) s)
    (over : (Triple.triple (I y) ∩ Triple.triple s).card ≤ 1) : False := by
  obtain ⟨rfl,hg⟩ := two_offsets h ss z
  rcases hg with k|k
  · exact last_digit z k
  exact forbidden z k over

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix
end
