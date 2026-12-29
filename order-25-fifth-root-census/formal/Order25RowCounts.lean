module

public import Order25RowFactor
public import Order25RowDimension
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

/-! Sum the counts on ordered row labels to compute the identity contribution. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry
open scoped Classical
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- An assignment of a normalized permutation to each of the five fibres. -/
abbrev Labels := F → Line
/-- Forget the normalization proofs to recover the five direction permutations. -/
@[expose]
def read (L : Labels) : Directions := fun k => (L k).val

theorem read_ray (L : Labels) (k : F) : ray (read L) k = (L k).val :=
  congrArg (fun l : Line => l.val) (normal_line (L k))

theorem common_labels (L : Labels) : Common (read L) ↔ ∀ k, L k = L 0 := by
  rw [← constant_iff]
  constructor
  · intro h k
    apply Subtype.ext
    rw [← read_ray L k, ← read_ray L 0, h k]
  · intro h k
    rw [read_ray, read_ray, h k]

theorem single_labels (L : Labels) : Single (read L) ↔
    ∃ o j : F, L o ≠ L j ∧ ∀ k : F, k ≠ o → L k = L j := by
  have h (i j : F) : ray (read L) i = ray (read L) j ↔ L i = L j := by
    rw [read_ray,read_ray]
    exact ⟨fun e => Subtype.ext e, fun e => by rw [e]⟩
  unfold Single
  simp only [Ne,h]

/-- Label assignments in which all fibres have the same direction. -/
abbrev ConstantSet := {L : Labels // Common (read L)}
/-- Label assignments containing at least two different directions. -/
abbrev Nonconstant := {L : Labels // ¬ Common (read L)}
/-- Nonconstant assignments with exactly one fibre off the common direction. -/
abbrev Exceptional := {L : Nonconstant // Single (read L.val)}
/-- Nonconstant assignments that cannot be made constant by deleting one fibre. -/
abbrev Remaining := {L : Nonconstant // ¬ Single (read L.val)}

/-- A constant assignment is determined by the normalized permutation on fibre zero. -/
def constants : Line ≃ ConstantSet where
  toFun l := ⟨fun _ => l, (common_labels _).mpr fun _ => rfl⟩
  invFun L := L.val 0
  left_inv _ := rfl
  right_inv L := Subtype.ext (funext fun k => ((common_labels L.val).mp L.property k).symm)

/-- An ordered pair of distinct directions, with the exceptional direction first. -/
abbrev Pair := {p : Line × Line // p.1 ≠ p.2}
/-- The exceptional fibre together with its direction and that on all remaining fibres. -/
abbrev Spike := F × Pair

/-- The first line of the ordered pair is the exceptional one; the key is not moved. -/
def layout (x : Spike) : Labels :=
  fun k => if k = x.1 then x.2.val.1 else x.2.val.2

private theorem outside : ∀ a b : F, ∃ k : F, k ≠ a ∧ k ≠ b := by decide

private theorem spike_single (x : Spike) : Single (read (layout x)) := by
  obtain ⟨j,hj,_⟩ := outside x.1 x.1
  apply (single_labels _).mpr
  refine ⟨x.1,j,?_,?_⟩
  · simpa only [layout,ite_true,ite_eq_right hj] using x.2.property
  · intro k hk
    simp only [layout,ite_eq_right hk,ite_eq_right hj]

/-- Construct the label assignment having the specified exceptional fibre and ordered directions. -/
def spike (x : Spike) : Exceptional := by
  have h := spike_single x
  refine ⟨⟨layout x,?_⟩,h⟩
  intro c
  obtain ⟨o,j,ne,_⟩ := (single_labels _).mp h
  have eq := (common_labels _).mp c
  exact ne ((eq o).trans (eq j).symm)

theorem spike_bijective : Function.Bijective spike := by
  constructor
  · intro x y h
    have he : layout x = layout y :=
      congrArg (fun L : Exceptional => L.val.val) h
    obtain ⟨k,hk,hl⟩ := outside x.1 y.1
    have base : x.2.val.2 = y.2.val.2 := by
      simpa only [layout, ite_eq_right hk, ite_eq_right hl] using congrFun he k
    have key : x.1 = y.1 := by
      by_contra ne
      have t : x.2.val.1 = y.2.val.2 := by
        simpa only [layout, ite_true, ite_eq_right ne] using congrFun he x.1
      exact x.2.property (t.trans base.symm)
    have tip : x.2.val.1 = y.2.val.1 := by
      simpa only [layout, ite_true, ite_eq_left key] using congrFun he x.1
    exact Prod.ext key (Subtype.ext (Prod.ext tip base))
  · intro L
    obtain ⟨o,j,ne,h⟩ := (single_labels _).mp L.property
    refine ⟨(o,⟨(L.val.val o,L.val.val j),ne⟩),?_⟩
    apply Subtype.ext
    apply Subtype.ext
    funext k
    change (if k=o then L.val.val o else L.val.val j) = L.val.val k
    by_cases e : k=o
    · rw [e,ite_eq_left rfl]
    · rw [ite_eq_right e,h k e]

private def diagonal : Line ≃ {p : Line × Line // p.1 = p.2} where
  toFun l := ⟨(l,l),rfl⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl p.property)

theorem ordered_counts : Fintype.card ConstantSet = 6 ∧
    Fintype.card Exceptional = 150 ∧ Fintype.card Remaining = 7620 := by
  have six := sizes.2.2
  have nc : Fintype.card ConstantSet = 6 := (Fintype.card_congr constants).symm.trans six
  have nd : Fintype.card {p : Line × Line // p.1 = p.2} = 6 :=
    (Fintype.card_congr diagonal).symm.trans six
  have np : Fintype.card Pair = 30 := by
    have t := Fintype.card_subtype_compl (fun p : Line × Line => p.1 = p.2)
    rw [Fintype.card_prod, six, nd] at t
    exact t
  have ne : Fintype.card Exceptional = 150 := by
    have t := (Fintype.card_congr (Equiv.ofBijective spike spike_bijective)).symm
    rw [Fintype.card_prod,ZMod.card,np] at t
    exact t
  have all : Fintype.card Labels = 7776 := by
    rw [Fintype.card_fun,six,ZMod.card]; decide
  have nn : Fintype.card Nonconstant = 7770 := by
    have t := Fintype.card_subtype_compl (fun L : Labels => Common (read L))
    rw [all,nc] at t
    exact t
  have nr := Fintype.card_subtype_compl (fun L : Nonconstant => Single (read L.val))
  rw [nn,ne] at nr
  exact ⟨nc,ne,nr⟩

/-- Sum on the disjoint physical-key strata, without an assumed tuple count. -/
theorem identity_mass :
    (∑ L : ConstantSet, (5:ℕ) ^ Module.finrank F (Q (read L.val))) +
    (∑ L : Exceptional, (5:ℕ) ^ Module.finrank F (Q (read L.val.val))) +
    (∑ L : Remaining, (5:ℕ) ^ Module.finrank F (Q (read L.val.val))) = 665625000 := by
  have c (L : ConstantSet) : Module.finrank F (Q (read L.val)) = 9 :=
    ((dimensions _).1 L.property).2
  have e (L : Exceptional) : Module.finrank F (Q (read L.val.val)) = 8 :=
    ((dimensions _).2.1 L.property).2
  have r (L : Remaining) : Module.finrank F (Q (read L.val.val)) = 7 :=
    ((dimensions _).2.2 L.val.property L.property).2
  obtain ⟨nc,ne,nr⟩ := ordered_counts
  have num : 6 * (5:ℕ)^9 + 150 * 5^8 + 7620 * 5^7 = 665625000 := by decide
  simpa only [c,e,r,Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Nat.cast_id, nc,ne,nr] using num

end Order25.RowIncidence.Geometry
