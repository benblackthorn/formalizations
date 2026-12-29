module

public import RFT31RatioGap

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Ratio

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre Twin T39Parity

variable {A B : Time → Time → ℂ} {x y : Time → ℂ} {w : Time → ℂ}
  {ω u : ℂ} {s : Bool → ℂ}

theorem altBase (i h : R) : alt i + base h = alt (i+h) := by
  rw [alt,alt,baseAdd,add_right_comm]

theorem baseAlt (i h : R) : base i + alt h = alt (i+h) := by
  rw [add_comm,altBase,add_comm h]

theorem altAlt (i h : R) : alt i + alt h = base (i+h) := by
  rw [alt,alt,add_add_add_comm,show (13 : Time)+13 = 0 by decide,add_zero,baseAdd]

theorem oddPart (i : R) (hi : i ∈ occupied x) : x (alt i) = -x (base i) :=
  (Finset.mem_filter.mp hi).2

theorem evenPart (hs : splitRow x) (i : R) (hi : i ∉ occupied x) :
    x (alt i) = x (base i) :=
  (hs (base i)).resolve_right (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))

theorem subtractAt (hs : splitRow x) (i h : R) :
    (x (base i + base h) / x (base i) + x (alt i + base h) / x (alt i)) -
      (x (base i + alt h) / x (base i) + x (alt i + alt h) / x (alt i)) =
      if i ∈ occupied x ∧ i+h ∈ occupied x then
        4*(entries x (i+h)/entries x i) else 0 := by
  rw [← baseAdd,altBase,baseAlt,altAlt]
  by_cases hi : i ∈ occupied x
  · by_cases hj : i+h ∈ occupied x
    · rw [ite_eq_left ⟨hi,hj⟩,oddPart i hi,oddPart _ hj]
      simp only [entries,neg_div,div_neg]
      ring
    · rw [ite_eq_right (fun h => hj h.2),evenPart hs _ hj]
      ring
  · rw [ite_eq_right (fun h => hi h.1),evenPart hs i hi]
    ring

theorem lagRead (hs : splitRow x) (h : R) :
    T39Six.readGap (occupied x) (entries x) h = period x (base h) - period x (alt h) := by
  rw [gapForm,period,period,
    T39Parity.split (fun j => x (j + base h) / x j),
    T39Parity.split (fun j => x (j + alt h) / x j),← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => (subtractAt hs i h).symm)

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Ratio
