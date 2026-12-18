module

public import ConductorDescent.Applications.DigitAgreement
public import ConductorDescent.Applications.DigitProposal

/-!
# Reading the proposed arrays

The discrete data consist of six independently proposed
arrays. For a batch using the ordinary free-coordinate
order, check the dimension and all the forms together.
-/

public section

namespace ConductorDescent.DigitCheck

/-- Extract one row of a proposed array. -/
@[expose]
def offered (id w d r : ℕ) : Lanes :=
  let s := w * triangle d
  let u := proposals.getD id 0 >>> (3 * r * s)
  ⟨u &&& mask s, (u >>> s) &&& mask s, (u >>> (2 * s)) &&& mask s⟩

/-- Two complementary codes on the same mask. -/
@[expose]
def paired (n c : ℕ) : Batch := ⟨2, fun _ => n, fun i => if i = 0 then c else 7 - c⟩

/-- The four codes using opposite orientations in the two projections. -/
@[expose]
def mixed (n : ℕ) : Batch := ⟨4, fun _ => n, fun i => if i < 2 then i + 1 else i + 3⟩

/-- Check the coordinate count and all 32 proposed forms. -/
@[expose]
def supplies (B : Batch) (d id : ℕ) : Bool :=
  dimension B d == mask B.width &&
    sameRows (quadratics B d (coordinates B d)) (offered id B.width d) 32

variable {B : Batch} {d p id : ℕ}

theorem collapse_of_supplied (hp : p < B.width) (hn : B.row p < 327)
    (h : supplies B d id = true) (he : ¬Point B.width p d (offered id B.width d)) :
    Collapse (B.row p) (B.code p) := by
  simp only [supplies, Bool.and_eq_true, beq_iff_eq] at h
  exact (coordinates_span hp hn (d := d) (by rw [h.1, mask_bit hp])).collapse hp
    (fun hx => he (hx.transfer h.2))

end ConductorDescent.DigitCheck
