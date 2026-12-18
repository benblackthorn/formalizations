module

import ConductorDescent.Interval.Upper.NegativeCase
public import ConductorDescent.Interval.Upper.PositiveCase
import ConductorDescent.Interval.ShortRows

/-!
# The three sign choices at order thirty-six
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open Finset
open scoped Classical

variable {z : ℂ}
  {w : Triple k A} {v : Triple k B}

open SmallNorm

variable {m : ℕ} {D S T : Finset ℂ}

variable [Group G]

theorem no_thirty_six (b : Bounds k 11 G) (pair : (A, B) ∈ legendrePairs k G)
    (n : Fintype.card G = 36) (mixed : ¬ (w.q = w.r ∧ w.r = w.s)) (v : Triple k B) : False := by
  have size : Fintype.card G = 34 ∨ Fintype.card G = 36 ∨ Fintype.card G = 38 := .inr (.inl n)
  have h : Counts k 4 A B := by
    have r := counts b pair size mixed v
    rwa [n] at r
  have l := w.two_primes b pair size
  have r := v.two_primes b (swap_pair pair) size
  have mix' : ¬ (v.q = v.r ∧ v.r = v.s) := by
    have := v.length
    have := v.mark
    omega
  have first := mixed_aligned b pair l r h mixed
  have last := mixed_aligned b (swap_pair pair) r l h.swap mix'
  have a := confined b.hk.ne_zero pair l r first last h
  have c := confined b.hk.ne_zero (swap_pair pair) r l last first h.swap
  rcases w.mark with pos | neg
  · rcases v.mark with pos' | neg
    · exact positive_case b.odd.pos n l r pos pos' a c h
    exact negative_case b (swap_pair pair) n r l neg c a h.swap
  exact negative_case b pair n l r neg a c h

end ConductorDescent.Interval.Upper
