module

public import ConductorDescent.Applications.DigitForm

/-!
# Squaring a site and a difference

Arrange each physical coordinate row in horizontal and vertical
copies. Reuse these arrays at every incident edge.
-/

public section

namespace ConductorDescent.DigitCheck

open Motion

/-- Location of a site in the concatenated word. -/
@[expose]
def site (b : Bool) (i : ℕ) : ℕ := if b then i + 29 else i

/-- The corresponding physical row. -/
@[expose]
def part (b : Bool) (u v : ResidueWord) : ResidueWord := if b then v else u

/-- Horizontal copies of the coefficients of a site. -/
@[expose]
def horizontal (B : Batch) (d : ℕ) (R : ℕ → Lanes) (b : Bool) (i : ℕ) : Lanes :=
  OddCatalog.small (fun j => across B.width d (R (site b j))) i

/-- Vertical copies of the coefficients of a site. -/
@[expose]
def vertical (B : Batch) (d : ℕ) (R : ℕ → Lanes) (b : Bool) (i : ℕ) : Lanes :=
  OddCatalog.small (fun j => down B.width d (R (site b j))) i

/-- Squared coordinate at the indicated site. -/
@[expose]
def point (B : Batch) (d : ℕ) (R : ℕ → Lanes) (b : Bool) (i : ℕ) : Lanes :=
  times (horizontal B d R b i) (vertical B d R b i)

/-- Squared difference at an edge whose displacement is one. -/
@[expose]
def edge (B : Batch) (d : ℕ) (R : ℕ → Lanes) (b : Bool) (t i : ℕ) : Lanes :=
  let j := (i + t) % 29
  let x := diff (horizontal B d R b i) (horizontal B d R b j)
  let z := diff (vertical B d R b i) (vertical B d R b j)
  retain (repeatBits B.width (d * d) (source B b t i)) (times x z)

/-- The supplied free coordinates give exactly the two physical words. -/
@[expose]
def Encodes (B : Batch) (p d : ℕ) (R : ℕ → Lanes) (u v : ResidueWord) (y : Word) : Prop :=
  ∀ i < 58, join u v i = score B.width p d (R i) y

variable {B : Batch} {R : ℕ → Lanes} {p d i : ℕ} {u v : ResidueWord} {y : Word}

theorem Encodes.site (h : Encodes B p d R u v y) (hi : i < 29) (b : Bool) :
    score B.width p d (R (DigitCheck.site b i)) y = part b u v (time i) := by
  have hs : DigitCheck.site b i < 58 := by unfold DigitCheck.site; split <;> omega
  rw [← h _ hs]
  cases b <;> simp [join, DigitCheck.site, part, hi, show ¬i + 29 < 29 by omega]

theorem Encodes.point (h : Encodes B p d R u v y) (hp : p < B.width)
    (hi : i < 29) (b : Bool) :
    form B.width p d (DigitCheck.point B d R b i) y = part b u v (time i) ^ 2 := by
  rw [DigitCheck.point, horizontal, vertical, OddCatalog.small_eq, OddCatalog.small_eq,
    ← h.site hi]
  exact form_outer y (fun _ ha _ hc => across_coeff hp ha hc _)
    (fun _ ha _ hc => down_coeff hp ha hc _)

private theorem outer_diff (hp : p < B.width) (x z : Lanes) :
    form B.width p d
        (times (diff (across B.width d x) (across B.width d z))
          (diff (down B.width d x) (down B.width d z))) y =
      (score B.width p d x y - score B.width p d z y) ^ 2 := by
  rw [← score_diff]
  apply form_outer
  · intro a ha b hb
    have h₁ := across_coeff hp ha hb x
    have h₂ := across_coeff hp ha hb z
    unfold coeff at *
    rw [at_diff, at_diff, h₁, h₂]
  intro a ha b hb
  have h₁ := down_coeff hp ha hb x
  have h₂ := down_coeff hp ha hb z
  unfold coeff at *
  rw [at_diff, at_diff, h₁, h₂]

theorem Encodes.edge (h : Encodes B p d R u v y) (hp : p < B.width)
    (hi : i < 29) (b : Bool) (t : ℕ) :
    form B.width p d (DigitCheck.edge B d R b t i) y =
      if difference (height (B.row p) (B.code p) b) (time t) (time i) = 1 then
        (part b u v (time i) - part b u v (time i * time t)) ^ 2 else 0 := by
  simp only [DigitCheck.edge, horizontal, vertical, OddCatalog.small_eq, form_retain hp,
    source_bit hp hi, outer_diff hp, h.site hi, h.site (Nat.mod_lt _ (by decide)), time_add]

end ConductorDescent.DigitCheck
