module

public import Cyc22RadialScale

public section

/- No chosen basis, determinant, or numerical witness enters this
   equivalence. Both line normalizations and the direction may vary. -/
namespace Cyc22.LengthInterface.Boundary.Flux

variable {q : ℂ} {A V : Finset G} {h w h' w' a b : Vec}

private theorem right_factor (live : Live q A V)
    (s : Lines q A V h w) (s' : Lines q A V h' w') :
    ∃ α : ℂ, α ≠ 0 ∧ ∀ i, α * w i = w' i := by
  have rk : (subFourier q A V).rank + 1 = V.card := by
    rw [live.2.2.1,live.2.1]
  obtain ⟨ft,n⟩ := padded live.2.1 s
  obtain ⟨ft',n'⟩ := padded live.2.1 s'
  exact proportional rk ft n ft' n'

theorem exchange (s : Lines q A V h w) : Lines q V A w h :=
  ⟨s.2.1,s.1,s.2.2.2,s.2.2.1⟩

theorem covariance (hq : IsPrimitiveRoot q 22) (live : Live q A V)
    (s : Lines q A V h w) (s' : Lines q A V h' w')
    (da : Direction q A V h a) (db : Direction q A V h' b) :
    ∃ δ α : ℂ, δ ≠ 0 ∧ α ≠ 0 ∧ (∀ i, δ * h i = h' i) ∧
      (∀ i, α * w i = w' i) ∧
      value q A V w a = (δ * α) * value q A V w' b := by
  have flip : Live q V A := ⟨live.2.1,live.1,(swap_rank q A V).trans live.2.2.1,
    w,h,exchange s⟩
  obtain ⟨δ,nd,dh⟩ := right_factor flip (exchange s) (exchange s')
  obtain ⟨α,na,aw⟩ := right_factor live s s'
  refine ⟨δ,α,nd,na,dh,aw,?_⟩
  exact (value_eq hq live s da (rescale dh db)).symm.trans
    (scaled_value hq s na aw δ b)

theorem exact_test (hq : IsPrimitiveRoot q 22) (live : Live q A V)
    (s : Lines q A V h w) (da : Direction q A V h a) :
    Radial q A V ↔ value q A V w a ≠ 0 := by
  rw [read]
  constructor
  · rintro ⟨h',w',b,s',db,ne⟩
    obtain ⟨δ,α,nd,na,_,_,e⟩ := covariance hq live s s' da db
    rw [e]
    exact mul_ne_zero (mul_ne_zero nd na) ne
  exact fun ne => ⟨h,w,a,s,da,ne⟩

end Cyc22.LengthInterface.Boundary.Flux
