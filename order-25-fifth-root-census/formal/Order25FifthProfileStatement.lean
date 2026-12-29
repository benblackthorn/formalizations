module

public import Order25FifthCensusStatement
public import Order25FifthCharacter

public section

/- Printed (1.1) and (2.1) in the physical alphabet. D has arguments s,k,
   in that order; there is one common input permutation. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.ProfileData

export LegendrePairs.Order25.FifthCensus.GapData (F)

/-- A permutation of five row labels for each column fibre. -/
abbrev Directions := F → Equiv.Perm F
/-- The additive phase D(s,k) indexed by row cycle s and fibre k. -/
abbrev Offsets := F → F → F

/-- The normal-form exponent ak + πₖ(s)t + D(s,k) in the field of five elements. -/
@[expose]
def entry (π : Directions) (D : Offsets) (i j : Axis) : F :=
  i.2*j.1 + π j.1 i.1*j.2 + D i.1 j.1

/-- The complex matrix obtained by evaluating the normal-form exponents at the primary root. -/
@[expose]
def panel (π : Directions) (D : Offsets) : Square := fun i j =>
  GapData.phase (entry π D i j)

/-- The constant profile whose five fibre permutations are identities. -/
@[expose]
def plain : Directions := fun _ => Equiv.refl F

/-- The block form detects row shifts. Identity directions detect shifts on both axes. -/
@[expose]
def normalClaim : Prop :=
  ∀ H : Square, butson H →
    (translates H ↔ ∃ π D, ordinary H (panel π D)) ∧
    (translates H ∧ translates (turn H) ↔ ∃ D, ordinary H (panel plain D))

/-- A common permutation of row cycles and an affine permutation of the fibres. -/
abbrev Actor := Equiv.Perm F × ({q : F // q ≠ 0} × F)
/-- The affine image of fibre k under the slope and offset of g. -/
@[expose]
def key (g : Actor) (k : F) : F := g.2.1.val*k + g.2.2
/-- Substitute the common row permutation and the affine change of fibre in the profile. -/
@[expose]
def pull (g : Actor) (π : Directions) : Directions :=
  fun k => g.1.trans (π (key g k))
/-- Pull back the offsets by the same row and fibre substitutions as the profile. -/
@[expose]
def move (g : Actor) (D : Offsets) : Offsets :=
  fun s k => D (g.1 s) (key g k)

/-- The two profiles agree up to independent affine changes of output in each fibre. -/
@[expose]
def aligned (π σ : Directions) : Prop :=
  ∃ a c : F → F, (∀ k, a k ≠ 0) ∧ ∀ k s, σ k s = a k * π k s + c k

/-- A common input permutation and an affine fibre change align the two profiles. -/
@[expose]
def sameProfile (π σ : Directions) : Prop := ∃ g, aligned (pull g π) σ
/-- The substitution preserves the five output-affine cosets of the profile. -/
@[expose]
def stabilizes (π : Directions) (g : Actor) : Prop := aligned (pull g π) π

/-- The offsets differ by a sum f(s) + g(k) + k j(s) + πₖ(s) h(k). -/
@[expose]
def strip (π : Directions) (D E : Offsets) : Prop :=
  ∃ f g j h : F → F, ∀ s k,
    E s k = D s k + (f s + g k + k*j s + π k s*h k)

/-- Phase tables modulo the four changes of phase and origin in formula (2.1). -/
abbrev Phases (π : Directions) := Quot (strip π)
/-- The class of D modulo the phase gauge of profile π. -/
@[expose]
def page (π : Directions) (D : Offsets) : Phases π := Quot.mk (strip π) D

/-- The set of phase classes reached by substitutions stabilizing π. -/
@[expose]
def orbit (π : Directions) (D : Offsets) : Set (Phases π) :=
  {x | ∃ g, stabilizes π g ∧ page π (move g D) = x}

/-- Ordinary equivalence is determined by the profile and the stabilizer orbit of the phase. -/
@[expose]
def profileClaim : Prop :=
  (∀ π σ D, sameProfile π σ ↔ ∃ E, ordinary (panel π D) (panel σ E)) ∧
  (∀ π D E, page π D = page π E ↔ strip π D E) ∧
  (∀ π g, stabilizes π g →
     ∃ f : Phases π ≃ Phases π, ∀ D, f (page π D) = page π (move g D)) ∧
  ∀ π D E, ordinary (panel π D) (panel π E) ↔ orbit π D = orbit π E

end LegendrePairs.Order25.FifthCensus.ProfileData
end
