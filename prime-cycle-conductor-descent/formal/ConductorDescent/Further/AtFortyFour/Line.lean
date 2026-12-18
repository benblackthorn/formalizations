module

public import ConductorDescent.Further.AtFortyFour.PacketEdges

/-!
# Three occupied heights

The largest displacement on a line occurs just once. If there are
three levels, the two terms on the next displacement are negatives.
Their product is zero by the largest displacement, so both vanish.
-/

public section

namespace ConductorDescent.FortyFour

open MonoidAlgebra

variable {p n m : ℕ} {G : Type*} [Fintype G] [CommGroup G]

private theorem combine (H : Higher p n G) (a b c : ZMod m) (bc : b ≠ c)
    (cover : ∀ x, label H m x = a ∨ label H m x = b ∨ label H m x = c)
    (ab : a ≠ b) (ac : a ≠ c) :
    adj (part H (fun x => label H m x ≠ a)) =
      adj (part H (fun x => label H m x = b)) + adj (part H (fun x => label H m x = c)) := by
  apply MonoidAlgebra.ext
  ext x
  rw [read_adj, coeff_add, add_apply, read_adj, read_adj]
  simp only [part, read_direct]
  rcases cover x⁻¹ with e | e | e <;>
    simp [e, ab, ac, bc, Ne.symm ab, Ne.symm ac, Ne.symm bc]

/-- Three distinct residues in progression, with nonzero first term and no extra edges of the
two displayed differences. -/
@[expose]
def Line (a b c : ZMod m) : Prop :=
  a ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ∀ x y : ZMod m, (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) →
      (x-y = a-c ↔ x = a ∧ y = c) ∧
      (x-y = a-b ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = c))

instance [NeZero m] (a b c : ZMod m) : Decidable (Line a b c) := by
  unfold Line
  infer_instance

theorem off_line (H : Higher p n G) (hm : m ∣ p ^ (n+1)) (a b c : ZMod m)
    (line : Line a b c) (s : Active p (a-c)) (t : Active p (a-b))
    (cover : ∀ x, label H m x = a ∨ label H m x = b ∨ label H m x = c) :
    ∀ x, label H m x ≠ a := by
  obtain ⟨ne, ab, ac, bc, edges⟩ := line
  let U (x : G) := label H m x = a
  let V (x : G) := label H m x = b
  let W (x : G) := label H m x = c
  let X := part H U
  let Y := part H V
  let Z := part H W
  have outer : X * adj Z = 0 :=
    one_edge H U W hm s fun i j => (edges _ _ (cover i) (cover j)).1
  have inner : X * adj Y + Y * adj Z = 0 :=
    two_edges H U V W hm t (fun _ i j => ab (i.symm.trans j))
      fun i j => (edges _ _ (cover i) (cover j)).2
  have both : X * adj Y = 0 := by
    apply complex_square_zero
    calc
      _ = (X * adj Y) * -(Y * adj Z) :=
        (pow_two _).trans (congrArg (fun v => X * adj Y * v) (eq_neg_of_add_eq_zero_left inner))
      _ = -(X * adj Z * (Y * adj Y)) := by rw [mul_neg]; congr 1; ac_rfl
      _ = 0 := by rw [outer, zero_mul, neg_zero]
  apply no_part H U (size_label H hm ne)
  change X * adj (part H (fun x => label H m x ≠ a)) = 0
  rw [combine H a b c bc cover ab ac, mul_add, both, outer, zero_add]

theorem active_iff (s : ZMod p) : Active p s ↔ s ≠ 0 := by
  constructor
  · exact fun h => Ne.symm (by simpa using h 0 (dvd_zero _))
  intro ne a h
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr h]
  exact Ne.symm ne

end ConductorDescent.FortyFour
