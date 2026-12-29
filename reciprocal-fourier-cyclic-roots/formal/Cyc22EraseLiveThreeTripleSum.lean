module

public import Cyc22EraseLiveThreeTail

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Moment
open scoped BigOperators Classical
open First (flat)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Sum of the values of a function on the three triad entries. -/
@[expose] def tri (b : Triad) (f : Axis → Axis) := f b.1 + f b.2.1 + f b.2.2
/-- Triad sum weighted by both dyad quadratics. -/
@[expose] def weighted (b : Triad) (r : Dyad) (f : Axis → Axis) :=
  tri b (fun x => pad P r x * f x)
/-- Total dyad-product weight on the three keys. -/
@[expose] def sm (b : Triad) (r : Dyad) := tri b (pad P r)
/-- First moment of the dyad-product weight on the three keys. -/
@[expose] def sl (b : Triad) (r : Dyad) := weighted b r (fun x => x)

/-- Vanishing of the three weighted slice expressions in degrees eight through ten. -/
abbrev Cuts (b : Triad) (r : Dyad) (t s : Triad) : Prop :=
  weighted b r (slice8 r t s) = 0 ∧
  weighted b r (slice9 r t s) = 0 ∧
  weighted b r (slice10 r t s) = 0

variable {b t s : Triad} {r : Dyad} {M : Finset Axis} {y : Axis}

theorem tri_extract (key : Separate b) (mu : M = Triple.triple b) (f : Axis → Axis) :
    (∑ x ∈ M, f x) = tri b f := by
  have u : b.1 ∉ ({b.2.1,b.2.2}:Finset Axis) := by simp [key.1,key.2.1]
  have v : b.2.1 ∉ ({b.2.2}:Finset Axis) := by simp [key.2.2]
  rw [mu,Triple.triple,Finset.sum_insert u,Finset.sum_insert v,Finset.sum_singleton,
    tri,add_assoc]

theorem top_pair (key : Separate b) (mu : M = Triple.triple b)
    (pass : Pass r M y s) :
    sm b r = 0 ∧ (sl b r = 0 ∨ mass (I y) = mass s) := by
  have z := pass.1
  rw [rho,tri_extract key mu] at z
  refine ⟨z,?_⟩
  rcases pass.2 with e | e
  · exact Or.inr e
  have u := e.2
  have eq : slope P r M = sl b r := by
    rw [slope,tri_extract key mu]
    unfold sl weighted tri pad
    ring
  exact Or.inl (eq.symm.trans u)

theorem sample_cut (key : Separate b) (mu : M = Triple.triple b)
    (h : flat (stroke P r t s M))
    (empty : (Triple.triple t ∩ Triple.triple s).card = 0)
    (n : ℕ) (d : Axis) (unit : d ≠ 0) (f : Axis → Axis)
    (form : ∀ x, m n (offsetPacket r t s x) = d * (pad P r x * f x)) :
    weighted b r f = 0 := by
  have a : (∑ x ∈ M, m n (offsetPacket r t s x)) = 0 := sliding h empty n
  simp only [form] at a
  rw [← Finset.mul_sum,tri_extract key mu] at a
  exact (mul_eq_zero.mp a).resolve_left unit

theorem cut_all (key : Separate b) (mu : M = Triple.triple b) (legal : Legal r M y s)
    (h : flat (stroke P r (I y) s M))
    (empty : (Triple.triple (I y) ∩ Triple.triple s).card = 0) : Cuts b r (I y) s := by
  have a : gain P (core (I y)) ≠ 0 :=
    gain_ne (by decide) (keep_separate legal.first _)
  have l : gain r (core s) ≠ 0 :=
    gain_ne legal.distinct (keep_separate legal.last _)
  have units (c : Axis) (hc : c ≠ 0) : c * gain P (core (I y)) * gain r (core s) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hc a) l
  have formula := expand r (I y) s
  exact ⟨sample_cut key mu h empty 8 _ (units 840 (by decide)) _ (fun x => (formula x).1),
    sample_cut key mu h empty 9 _ (units 756 (by decide)) _ (fun x => (formula x).2.1),
    sample_cut key mu h empty 10 _ (units (-1260) (by decide)) _ (fun x => (formula x).2.2)⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Moment
end
