module

public import Cyc22PaleyBandSevenSingleBoardList
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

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

namespace Board

/-- Integer membership indicator of the selected set. -/
@[expose] def stamp (N : Keys) (x : F) : ℤ := if x ∈ N then 1 else 0
/-- Seven marks obtained by testing membership at the board positions. -/
@[expose] def mark (p : Cells F) (N : Keys) := slide p (stamp N)

theorem stamp_one (N : Keys) (x : F) : stamp N x = 1 ↔ x ∈ N := by
  by_cases h : x ∈ N <;> simp [stamp,h]

theorem mark_binary (p : Cells F) (N : Keys) : Binary (mark p N) := by
  have h (x : F) : UnitBit (stamp N x) := by
    by_cases hx : x ∈ N <;> simp [UnitBit,stamp,hx]
  exact ⟨h _,h _,h _,h _,h _,h _,h _⟩

variable {p : Cells F} {N : Keys}

theorem sum_stamped (hs : N ⊆ points p) (f : F → ℤ) :
    (∑ x ∈ points p, stamp N x * f x) = ∑ x ∈ N, f x := by
  symm
  calc
    _ = ∑ x ∈ N, stamp N x * f x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [stamp,ite_eq_left hx,one_mul]
    _ = _ := by
      refine Finset.sum_subset hs fun x _ hx => ?_
      rw [stamp,ite_eq_right hx,zero_mul]

theorem dot_read (hp : Clean p) (hs : N ⊆ points p) (f : F → ℤ) :
    dot (mark p N) (slide p f) = ∑ x ∈ N, f x :=
  (expand hp (fun x => stamp N x * f x)).symm.trans (sum_stamped hs f)

theorem size_read (hp : Clean p) (hs : N ⊆ points p) :
    addUp (mark p N) = (N.card : ℤ) := by
  have h := sum_stamped hs (fun _ => 1)
  simp only [mul_one,Finset.sum_const,nsmul_eq_mul] at h
  exact (expand hp (stamp N)).symm.trans h

theorem label_values (t : Parity.Kind) :
    slide (spots t) (fun x => (letter t x).1) = constants t ∧
    slide (spots t) (fun x => (letter t x).2) = slopes t := by
  rw [spots,slide_twice,slide_twice]
  constructor
  · refine Eq.trans ?_ (positioned t).1
    exact slide_congr fun _ hn => congrArg Prod.fst (on_position hn)
  · refine Eq.trans ?_ (positioned t).2
    exact slide_congr fun _ hn => congrArg Prod.snd (on_position hn)

theorem subset_spots {t : Parity.Kind} : N ⊆ points (spots t) ↔
    Disjoint (panel t).points N := by
  rw [spot_partition,Finset.disjoint_left]
  exact ⟨fun h x hx hn => Finset.mem_compl.mp (h hn) hx,
    fun h _ hn => Finset.mem_compl.mpr fun hx => h hx hn⟩

theorem mark_iff {t : Parity.Kind} (hs : N ⊆ points (spots t)) :
    mark (spots t) N ∈ book t ↔ (N.card = 2 ∨ N.card = 3) ∧ Pays t N := by
  have hp := clean_of_seven (spot_count t)
  rw [book_iff,Paid,size_read hp hs,← (label_values t).1,← (label_values t).2,
    dot_read hp hs,dot_read hp hs]
  exact ⟨fun h => ⟨by omega,h.2.2⟩,fun h => ⟨mark_binary _ _,by omega,h.2⟩⟩

end Board

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
