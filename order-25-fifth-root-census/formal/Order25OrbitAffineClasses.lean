module

public import Order25OrbitAffineOrbit

public section

/- The class involution is induced by T on the literal chart; the
   representative is arbitrary. No global ordering of classes is used. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
open TransposeJoin

theorem onto (q : Classes) : ∃ x : Grid, cl x = q := by
  refine Quotient.inductionOn q ?_
  intro x
  exact ⟨x,rfl⟩

/-- Choose one coefficient grid in the specified affine orbit. -/
noncomputable def rep (q : Classes) : Grid := Classical.choose (onto q)

theorem rep_cl (q : Classes) : cl (rep q) = q := Classical.choose_spec (onto q)

/-- Take the class of the transposed grid to obtain the transpose action on orbits. -/
noncomputable def turnClass (q : Classes) : Classes := cl (tr (rep q))

theorem turn_cl (x : Grid) : turnClass (cl x) = cl (tr x) :=
  flip_same (rep_cl (cl x))

theorem actual_turn (x : Grid) :
    turnClass (cl x) = cl x → Ordinary (T (array x)) (array x) := by
  rw [turn_cl,transposed]
  exact physical_of_same

/-- This equivalence supplies a finite type; it never evaluates an
    ordered representative filter on the nine-cell grid. -/
noncomputable def representatives :
    {x : Grid // rep (cl x) = x} ≃ Classes where
  toFun x := cl x.val
  invFun q := ⟨rep q,congrArg rep (rep_cl q)⟩
  left_inv x := Subtype.ext x.property
  right_inv := rep_cl

/-- Enumerate the affine orbits by the grids selected as their representatives. -/
@[instance_reducible] noncomputable def classTable : Fintype Classes := by
  classical
  exact Fintype.ofEquiv {x : Grid // rep (cl x) = x} representatives

/-- The affine orbits of coefficient grids preserved by transpose. -/
abbrev StableClasses := {q : Classes // turnClass q = q}

/-- The finite enumeration of the orbits fixed by the induced transpose map. -/
@[instance_reducible] noncomputable def stableTable : Fintype StableClasses := by
  classical
  letI := classTable
  exact inferInstance

/-- Number of affine orbits of coefficient grids preserved by transpose. -/
@[expose]
noncomputable def stableNumber : ℕ := @Fintype.card StableClasses stableTable

/-- Indicator count from the two orders of summing the literal graph
    of subtype inclusion; no particular Fintype representation is needed. -/
theorem indicator {V : Type} [Fintype V] (P : V → Prop) [DecidablePred P]
    [Fintype {x : V // P x}] :
    (∑ x : V, if P x then (1 : ℕ) else 0) = Fintype.card {x : V // P x} := by
  classical
  have one (x : V) : (if P x then (1 : ℕ) else 0) =
      ∑ y : {z : V // P z}, if y.val = x then 1 else 0 := by
    by_cases h : P x
    · rw [ite_eq_left h,Finset.sum_eq_single (⟨x,h⟩ : {z : V // P z})]
      · simp
      · intro y _ ne
        exact ite_eq_right (fun a => ne (Subtype.ext a))
      · intro bad
        exact (bad (Finset.mem_univ _)).elim
    · have ne (y : {z : V // P z}) : y.val ≠ x := fun a => h (a ▸ y.property)
      simp [h,ne]
  calc
    _ = ∑ x : V, ∑ y : {z : V // P z}, if y.val = x then (1 : ℕ) else 0 :=
      Finset.sum_congr rfl (fun x _ => one x)
    _ = _ := by rw [Finset.sum_comm]; simp

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
