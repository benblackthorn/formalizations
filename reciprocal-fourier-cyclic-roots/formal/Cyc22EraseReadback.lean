module

public import Cyc22EraseInverse

public section

/- Whole-carrier readback: no minor transformation, reindexing,
   or assumption about a primitive-root choice is used here. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving
open scoped BigOperators Classical

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

theorem original_entry (q : ℂ) (j i : G) :
    coeff q j i = phase q j i :=
  block_entry q Finset.univ Finset.univ
    ⟨j,Finset.mem_univ j⟩ ⟨i,Finset.mem_univ i⟩

theorem wave_read (q : ℂ) (a : G → ℂ) : fwd q a = wave q a := by
  funext j
  change (∑ i : G, phase q j i * a i) = ∑ i : G, coeff q j i * a i
  simp only [original_entry]

theorem reference_read (R : Type) [CommRing R] [Algebra ℂ R] (q : ℂ) (a : G → ℂ) :
    fwd q (liftValues R a) = liftValues R (wave q a) := by
  funext j
  simp only [fwd,liftValues,wave,map_sum,map_mul,original_entry]

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}

variable {m : Germ R q k h w} {t : S} {φ : S →ₐ[ℂ] R} {p : Fibre t →ₐ[ℂ] ℂ}

end Cyc22.LengthInterface.Erasure.Moving
end
