module

public import BHP8SyncActions
public import Mathlib.Data.ZMod.Units

public section

/- The seed letter reduces modulo eight. The last component retains
   the full inverse in ZMod q, including when 3 is not a unit there. -/
noncomputable section
namespace Butson.EightMoment.Rotation.Circles.Sync.External
open Turn

/-- Two motions together with the residue of the Fourier exponent. -/
abbrev Wide (q : ℕ) := Move × Move × ZMod q

variable {q : ℕ} [NeZero q]

/-- Composition, inverse and closed identity-fibre conditions for the coupled actions. -/
structure Rules (S : Set (Wide q)) : Prop where
  /-- Both identity motions occur at the zero residue. -/
  one : (id,id,0) ∈ S
  /-- The motions compose with addition of the residues. -/
  mul : ∀ {x y f g : Move} {i j : ZMod q}, (x,y,i) ∈ S → (f,g,j) ∈ S →
    (x ∘ f,y ∘ g,i+j) ∈ S
  /-- Two-sided inverse motions occur at the negated residue. -/
  inv : ∀ {x y : Move} {i : ZMod q}, (x,y,i) ∈ S → ∀ f g : Move,
    f ∘ x = id → x ∘ f = id → g ∘ y = id → y ∘ g = id → (f,g,-i) ∈ S
  /-- The zero-residue slice is closed in the space of pairs of motions. -/
  zero_closed : IsClosed {p : Move × Move | (p.1,p.2,0) ∈ S}

/-- A closed zero-residue slice and algebraic closure rules with the specified generators. -/
structure Starts (h : 8 ∣ q) (S : Set (Wide q)) : Prop extends Rules S where
  /-- Each allowed unit lift supplies its two generating motions with inverse Fourier residue. -/
  start : ∀ (i : Bool) (w : (ZMod q)ˣ), ZMod.unitsMap h w = letter i →
    (firstMove i,secondMove i,(↑(w⁻¹) : ZMod q)) ∈ S

variable {h : 8 ∣ q} {S : Set (Wide q)}

omit [NeZero q] in
theorem start_one (p : Starts h S) : ((a₁ : Move),(a₂ : Move),1) ∈ S := by
  have w := p.start false 1 (map_one (ZMod.unitsMap h))
  rw [inv_one] at w
  exact w

theorem start_three (p : Starts h S) :
    ∃ w : (ZMod q)ˣ, ZMod.unitsMap h w = three ∧
      ((b₁ : Move),(b₂ : Move),(↑(w⁻¹) : ZMod q)) ∈ S := by
  obtain ⟨w,r⟩ := ZMod.unitsMap_surjective h three
  exact ⟨w,r,p.start true w r⟩

/-- Place a single motion on one of the two factors and leave the other fixed. -/
@[expose] def side (i : Bool) (x : Move) (k : ZMod q) : Wide q :=
  if i then (id,x,k) else (x,id,k)

/-- Motions available on the selected factor alone at exponent zero. -/
@[expose] def lane (S : Set (Wide q)) (i : Bool) : Set Move := {x | side i x 0 ∈ S}

omit [NeZero q] in
theorem combine (p : Rules S) (i : Bool) {x y : Move} {k l : ZMod q}
    (r : side i x k ∈ S) (s : side i y l ∈ S) : side i (x ∘ y) (k+l) ∈ S := by
  cases i
  · change (x,id,k) ∈ S at r
    change (y,id,l) ∈ S at s
    exact p.mul r s
  · change (id,x,k) ∈ S at r
    change (id,y,l) ∈ S at s
    exact p.mul r s

omit [NeZero q] in
theorem lane_closed (p : Rules S) (i : Bool) : ClosedAction (lane S i) := by
  constructor
  · cases i <;> exact p.one
  · intro x y a b
    have z := combine p i (x := x) (y := y) (k := 0) (l := 0) a b
    rw [zero_add] at z
    exact z
  · intro x y a r s
    cases i
    · change (x,id,0) ∈ S at a
      have z := p.inv a y id r s rfl rfl
      rw [neg_zero] at z
      exact z
    · change (id,x,0) ∈ S at a
      have z := p.inv a id y rfl rfl r s
      rw [neg_zero] at z
      exact z
  · cases i
    · exact p.zero_closed.preimage (show Continuous (fun x : Move => (x,(id : Move))) from
        continuous_id.prodMk continuous_const)
    · exact p.zero_closed.preimage (show Continuous (fun x : Move => ((id : Move),x)) from
        continuous_const.prodMk continuous_id)

end Butson.EightMoment.Rotation.Circles.Sync.External
