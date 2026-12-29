module

public import Cyc22EraseLiveThreeFourth

public section

/- Center the two triples independently. The leftover character is
   (mean t - mean s)*x, with the positive physical Fourier sign. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Moment
open scoped BigOperators Classical
open First (flat Packet shift)

theorem slide (p r : Dyad) (t s : Triad) (x k : Axis) :
    shift ((mean t-mean s)*x) (beamPair p r (core t) (core s) x) k =
      beamPair p r t s x (k + (p.1+p.2)*mean t - (r.1+r.2)*mean s) := by
  change beamPair p r (core t) (core s) x (k-(mean t-mean s)*x) = _
  unfold beamPair core
  rw [translate,translate,offset_times]
  have e : k-(mean t-mean s)*x -
      (-(x+p.1+p.2)*mean t + -(-x+(reverse r).1+(reverse r).2)*mean s) =
      k + (p.1+p.2)*mean t - (r.1+r.2)*mean s := by simp only [reverse]; ring
  rw [e]

theorem sliding {p r : Dyad} {t s : Triad} {M : Finset Axis}
    (h : flat (stroke p r t s M))
    (empty : (Triple.triple t ∩ Triple.triple s).card = 0) (n : ℕ) :
    (∑ x ∈ M, m n (shift ((mean t-mean s)*x) (beamPair p r (core t) (core s) x))) = 0 := by
  have e : gather M (fun x => shift ((mean t-mean s)*x)
      (beamPair p r (core t) (core s) x)) = 0 := by
    funext k
    change (∑ x ∈ M, shift ((mean t-mean s)*x) (beamPair p r (core t) (core s) x) k) = 0
    simp only [slide]
    exact stripped h empty _
  rw [← merge,e]
  simp [m]

/-- Pairing of a packet reduced modulo eleven with a residue function. -/
@[expose] def channel (a : Packet) (g : Axis → Axis) : Axis := ∑ x : Axis, (a x : Axis)*g x

theorem slid (a : Packet) (d : Axis) (n : ℕ) :
    m n (shift d a) = channel a (fun x => (x+d)^n) := by
  let e : Axis ≃ Axis := ⟨fun t => t-d,fun t => t+d,
    fun t => sub_add_cancel t d,fun t => add_sub_cancel_right t d⟩
  unfold m channel
  apply Fintype.sum_equiv e
  intro i
  change (a (i-d):Axis)*i^n = (a (i-d):Axis)*(i-d+d)^n
  rw [sub_add_cancel]

theorem channel_add (a : Packet) (f g : Axis → Axis) :
    channel a (fun x => f x+g x) = channel a f + channel a g := by
  simp only [channel,mul_add,Finset.sum_add_distrib]

theorem channel_term (a : Packet) (c : Axis) (n : ℕ) :
    channel a (fun x => c*x^n) = c * m n a := by
  unfold m channel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Moment
end
