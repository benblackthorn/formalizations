module

public import Cyc22FixtureNine
public import Cyc22FixtureSecond

public section

/- Only closed residue-ring equalities are decided; the prime
instance is a visible caller for the field-level interfaces. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Second

/-- Eight row-combination coefficients for each evaluation point modulo 91081. -/
def coefficients (k : D) : Fin 8 → ZMod 91081 :=
  match k.val with
  | 0 => vec8 68641 21856 43645 48992 47757 42089 49256 42089
  | 1 => vec8 21205 7167 69292 1235 21856 89846 63878 89846
  | 2 => vec8 28372 40269 36157 63293 65113 27788 75545 27788
  | 3 => vec8 90497 65113 28956 70460 7167 20621 60890 20621
  | 4 => vec8 64529 47757 4112 89261 40269 1820 23676 1820
  | 5 => vec8 64529 47757 4112 89261 40269 1820 23676 1820
  | 6 => vec8 90497 65113 28956 70460 7167 20621 60890 20621
  | 7 => vec8 28372 40269 36157 63293 65113 27788 75545 27788
  | 8 => vec8 21205 7167 69292 1235 21856 89846 63878 89846
  | _ => vec8 68641 21856 43645 48992 47757 42089 49256 42089

/-- Entry test for recovering the omitted row at index four modulo 91081. -/
abbrev check (k : D) (j : Fin 9) : Prop :=
  (∑ i, coefficients k i * sample A (x k) (ρ i) j) = sample A (x k) 4 j

private theorem omitted0 : ∀ j : Fin 9, check 0 j :=
  cover9 (fun j => check 0 j)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private theorem omitted1 : ∀ j : Fin 9, check 1 j :=
  cover9 (fun j => check 1 j)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private theorem omitted2 : ∀ j : Fin 9, check 2 j :=
  cover9 (fun j => check 2 j)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private theorem omitted3 : ∀ j : Fin 9, check 3 j :=
  cover9 (fun j => check 3 j)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private theorem omitted4 : ∀ j : Fin 9, check 4 j :=
  cover9 (fun j => check 4 j)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private theorem omitted5 : ∀ j : Fin 9, check 5 j :=
  cover9 (fun j => check 5 j)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private theorem omitted6 : ∀ j : Fin 9, check 6 j :=
  cover9 (fun j => check 6 j)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private theorem omitted7 : ∀ j : Fin 9, check 7 j :=
  cover9 (fun j => check 7 j)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private theorem omitted8 : ∀ j : Fin 9, check 8 j :=
  cover9 (fun j => check 8 j)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

private theorem omitted9 : ∀ j : Fin 9, check 9 j :=
  cover9 (fun j => check 9 j)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem omitted : ∀ i : Fin 10, ∀ j : Fin 9, check i j :=
  cover10 (fun i => ∀ j : Fin 9, check i j)
    omitted0 omitted1 omitted2 omitted3 omitted4 omitted5 omitted6 omitted7 omitted8 omitted9

theorem upper (k : D) : Upper 8 (sample A (x k)) :=
  extend_row _ (coefficients k) (omitted k)

end Cyc22.Eleven.Fixture.Second
end
