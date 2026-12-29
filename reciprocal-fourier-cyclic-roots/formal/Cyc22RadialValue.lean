module

public import Cyc22RadialGauge

public section

open scoped BigOperators

/- Each of the two off-incident sums sees eleven copies of the same
   constant. Their signs must be opposite for gauge invariance. -/
namespace Cyc22.LengthInterface.Boundary.Flux

variable {q : ℂ} {A V : Finset G} {h w a b : Vec}

private theorem translated {S : Finset G} {x a b : Vec}
    (sz : S.card = 11) (hx : ∀ i ∈ S, x i ≠ 0) (c : ℂ)
    (e : ∀ i, b i = a i + c * x i) :
    (∑ i ∈ S, b i / x i) = (∑ i ∈ S, a i / x i) + (11 : ℕ) • c := by
  calc
    _ = ∑ i ∈ S, (a i / x i + c) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have cancel : c * x i / x i = c := (div_eq_iff (hx i hi)).mpr rfl
      rw [e i,add_div,cancel]
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_const,sz]

theorem shift (hq : IsPrimitiveRoot q 22) (live : Live q A V)
    (s : Lines q A V h w) (c : ℂ) (e : ∀ i, b i = a i + c * wave q w i) :
    value q A V w b = value q A V w a := by
  have moved : Live q (freqZeros V) Aᶜ := (turn_iff hq (A,V)).mp live
  have sz : ((freqZeros V)ᶜ).card = 11 := by
    rw [Finset.card_compl,show Fintype.card G = 22 by decide,moved.1]
  have u := units hq s
  have t := translated moved.2.1 u.2.2.1 c e
  have f := translated sz u.2.2.2 c (wave_shift q c e)
  unfold value
  rw [t,f]
  ring

theorem value_eq (hq : IsPrimitiveRoot q 22) (live : Live q A V)
    (s : Lines q A V h w) (da : Direction q A V h a) (db : Direction q A V h b) :
    value q A V w b = value q A V w a := by
  obtain ⟨c,e⟩ := gauge hq live s da db
  exact shift hq live s c e

end Cyc22.LengthInterface.Boundary.Flux
