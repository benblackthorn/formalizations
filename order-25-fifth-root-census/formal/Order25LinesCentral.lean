module

public import Order25LinesAllowed

/-! Count the permutations of each type using their centralizers. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical

open Order25.RowIncidence.Geometry (sizes)

/-- Permutations of the five labels of a single coordinate. -/
abbrev Perm5 := Equiv.Perm F

/-- Negation fixes zero and interchanges each nonzero pair of opposite labels. -/
@[expose]
def mirror : Perm5 where
  toFun s := -s
  invFun s := -s
  left_inv s := neg_neg s
  right_inv s := neg_neg s

/-- Doubling cycles through the four nonzero labels and fixes zero. -/
@[expose]
def twice : Perm5 where
  toFun s := 2*s
  invFun s := 3*s
  left_inv := by change ∀ s : F, 3*(2*s) = s; decide
  right_inv := by change ∀ s : F, 2*(3*s) = s; decide

/-- The five-cycle that increments the row label by one. -/
@[expose]
def advance : Perm5 where
  toFun s := s+1
  invFun s := s-1
  left_inv s := add_sub_cancel_right s 1
  right_inv s := sub_add_cancel s 1

/-- The conjugacy class of the permutation t on five labels. -/
abbrev Roster (t : Perm5) := {r : Perm5 // Shadow r t}
/-- The centralizer of t in the group of permutations of five labels. -/
abbrev Core (t : Perm5) := {p : Perm5 // ∀ s : F, p (t s) = t (p s)}

/-- Change the labels of t by j to obtain the permutation j ∘ t ∘ j⁻¹. -/
def conjugate (t j : Perm5) : Perm5 := (j.symm.trans t).trans j

theorem conjugate_at (t j : Perm5) (s : F) :
    conjugate t j (j s) = j (t s) := by
  change j (t (j.symm (j s))) = _
  rw [j.symm_apply_apply]

/-- The conjugate by j as an element of the conjugacy class of t. -/
def record (t j : Perm5) : Roster t :=
  ⟨conjugate t j,j,conjugate_at t j⟩

/-- Choose a relabelling that conjugates t to the specified member of its class. -/
noncomputable def base (t : Perm5) (r : Roster t) : Perm5 :=
  Classical.choose r.property

theorem base_at (t : Perm5) (r : Roster t) (s : F) :
    r.val (base t r s) = base t r (t s) :=
  Classical.choose_spec r.property s

/-- Compose a centralizing permutation with the chosen relabelling for a conjugate. -/
noncomputable def combine (t : Perm5) (x : Roster t × Core t) : Perm5 :=
  x.2.val.trans (base t x.1)

theorem recorded (t : Perm5) (r : Roster t) (p : Core t) :
    record t (combine t (r,p)) = r := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  obtain ⟨s,rfl⟩ := (combine t (r,p)).surjective x
  change conjugate t (combine t (r,p)) (combine t (r,p) s) = _
  rw [conjugate_at]
  change base t r (p.val (t s)) = r.val (base t r (p.val s))
  rw [p.property,base_at]

theorem combine_bijective (t : Perm5) : Function.Bijective (combine t) := by
  constructor
  · rintro ⟨r,p⟩ ⟨u,q⟩ h
    have hr : r = u :=
      (recorded t r p).symm.trans ((congrArg (record t) h).trans (recorded t u q))
    subst u
    have hp : p = q := by
      apply Subtype.ext
      apply Equiv.ext
      intro s
      apply (base t r).injective
      exact congrArg (fun j : Perm5 => j s) h
    rw [hp]
  · intro j
    let r := record t j
    let p := j.trans (base t r).symm
    have hp (s : F) : p (t s) = t (p s) := by
      apply (base t r).injective
      rw [← base_at]
      change base t r ((base t r).symm (j (t s))) =
        r.val (base t r ((base t r).symm (j s)))
      rw [(base t r).apply_symm_apply,(base t r).apply_symm_apply]
      exact (conjugate_at t j s).symm
    refine ⟨(r,⟨p,hp⟩),?_⟩
    apply Equiv.ext
    intro s
    exact (base t r).apply_symm_apply (j s)

/-- Each row actor occurs once per commuting change of coordinates,
    regardless of whether its action on offsets has a stabilizer. -/
theorem class_times_core (t : Perm5) :
    Fintype.card (Roster t) * Fintype.card (Core t) = 120 := by
  rw [← Fintype.card_prod]
  exact (Fintype.card_congr (Equiv.ofBijective (combine t)
    (combine_bijective t))).trans sizes.1

end LegendrePairs.Order25.Lines.Orbit
