module

public import Cyc22PaleyBandSixCubicVoices

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Cubic

variable (q : C22ProjectiveRoot) (s k d x y z a b c : F)

/-- Main signal weighted by two negated triple sums. -/
@[expose] def left :=
  main q s k d (-(pairSum q d x y z + pairSum q d a b c))
    (pairSum q (-d) x y z + pairSum q (-d) a b c)

/-- Tip signal weighted by a difference of triple sums. -/
@[expose] def right :=
  tips q s k d (pairSum q d a b c - pairSum q d x y z)
    (pairSum q (-d) x y z - pairSum q (-d) a b c)

/-- The signed pair of rows has twice the two prescribed cubic
Laurent polynomials as its actual transforms, after modulation. -/
theorem plus_phase (r : F) :
    ft q (left q s k d x y z a b c + right q s k d x y z a b c) (k+r) =
      2 * capWave q (r*s) * signature q d x y z r := by
  simp only [left,main,right,ft_add,Pi.add_apply,tips_value,signature]
  ring

theorem minus_phase (r : F) :
    ft q (left q s k d x y z a b c - right q s k d x y z a b c) (k+r) =
      2 * capWave q (r*s) * signature q d a b c r := by
  simp only [left,main,right,ft_add,ft_sub,Pi.add_apply,Pi.sub_apply,tips_value,signature]
  ring

theorem vanishes {r : F} (h : x+y+z = 0)
    (hr : r ∈ ({k+x,k+y,k+z} : Keys)) :
    signature q d x y z (r-k) = 0 := by
  apply on_triple q d x y z h
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr ⊢
  rcases hr with hr|hr|hr
  · exact .inl (by rw [hr]; ring)
  · exact .inr (.inl (by rw [hr]; ring))
  · exact .inr (.inr (by rw [hr]; ring))

theorem channels (hd : d ≠ 0) (hp : x+y+z = 0) (hn : a+b+c = 0) :
    ChannelsAt q (shell s d) (shorter s d) {k+x,k+y,k+z} {k+a,k+b,k+c}
      (left q s k d x y z a b c) (right q s k d x y z a b c) := by
  refine ⟨main_inside q s k d _ _,tips_inside q s k d _ _,?_,?_,
    fun h => main_live q s k d _ _ hd h.1⟩
  · intro r hr
    rw [show r = k+(r-k) by ring,plus_phase,vanishes q k d x y z hp hr,mul_zero]
  · intro r hr
    rw [show r = k+(r-k) by ring,minus_phase,vanishes q k d a b c hn hr,mul_zero]

end Cubic

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
