module

public import ConductorDescent.Support.Nineteen.TraceCapacity
import ConductorDescent.Support.Nineteen.UniqueCrossing
import ConductorDescent.Support.Nineteen.SignTypes
import ConductorDescent.Support.Nineteen.MixedBlocks
import ConductorDescent.Support.Nineteen.SingleNineteen
import ConductorDescent.Interval.NineteenFiveHits
import ConductorDescent.Interval.NineteenHits
import ConductorDescent.Interval.NineteenPhases
import ConductorDescent.SmallNorm.InverseCounts
import ConductorDescent.Boundary.Splitting
import ConductorDescent.Support.Cycles.Lists

/-!
# Every cycle of the common long prime contains one
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary

namespace Order19

open Interval.Nineteen (Pair Division needed)

variable {k q r s : ℕ} {A B : Row} {R : Lags}

theorem base_long (pair : Pair k A B) (lags : InverseLags k A B R)
    (a : Mixed k q s A) (b : Mixed k r s B) (t : Time) (c : CycleData)
    (mem : c ∈ R t) (eq : c.1 = s) : Base c := by
  obtain ⟨P⟩ := a.divide pair
  obtain ⟨Q⟩ := b.divide pair.swap
  have split := lags.2.1 t (lags.nonempty mem)
  have hz := (split.1 c mem).2.2
  have sub := split.part mem
  rw [eq] at sub
  rw [Base,eq]
  by_contra miss
  have ne : c.2 ^ s ≠ 1 := fun e =>
    miss (cycle_mem P.form.right (letter_ne_zero pair.hk hz) ((one_pow _).trans e.symm))
  have low := needed pair.hk P.form.right hz ne sub
  have left := P.five_hits t P.form.right P.ne.symm (dvd_refl s) (dvd_refl s) ne
  have right := Q.five_hits t Q.form.right Q.ne.symm (dvd_refl s) (dvd_refl s) ne
  have := a.lengths
  omega

theorem all_base_sum (pair : Pair k A B) (lags : InverseLags k A B R)
    (base : ∀ t, ∀ c ∈ R t, c.1 = s → Base c) :
    phaseTotal k s R id = (totalLengthCount s R : ℂ) := by
  rw [phase_id,totalLengthCount,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro t _
  have all (z) (hz : z ∈ imagesAt k s (R t)) : z = 1 := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (show z ∈
      ((R t).filter fun c => c.1 == s).map (fun c => deletePrimary k s c.2) from hz)
    obtain ⟨mem,test⟩ := List.mem_filter.mp hc
    have eq := beq_iff_eq.mp test
    have p := (lags.2.1 t (lags.nonempty mem)).1 c mem
    exact base_image pair.odd.pos (eq ▸ p.1) (eq ▸ p.2.1) eq (base t c mem eq)
  rw [Interval.Nineteen.units_sum all,image_count]

theorem even_count (lags : InverseLags k A B R) (s : ℕ) : 2 ∣ totalLengthCount s R := by
  have odd : Odd (Fintype.card Time) := by rw [size_time]; decide
  exact SmallNorm.even_inverse odd (fun t => number s (R t))
    (by simp [lags.1,number]) (lags.count_inverse s)

end Order19

end ConductorDescent.Statements
