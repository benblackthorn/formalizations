module

public import ConductorDescent.Interval.NineteenRows

/-!
# Sites of the short and long blocks

A positive row leaves one singleton outside the two ordinary
blocks. In a negative row one ordinary site may be missing.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z w : ℂ}

/-- A fixed choice of the two blocks, with their actual sites. -/
structure Division (k q s : ℕ) (A : G → ℂ) where
  shape : Mixed q s
  form : Double k q s A
  size : Fintype.card G = 19
  row : IsRow k A
  hk : k ≠ 0
  /-- Actual sites of the short block of nominal length q. -/
  S : Finset G
  /-- Actual sites of the long block of nominal length s. -/
  T : Finset G
  dis : Disjoint S T
  short : Block A q S
  long : Block A s T
  small : q ≤ S.card + 1
  large : s ≤ T.card + 1
  total : q + s ≤ S.card + T.card + 1
  full : q + s + 1 = Fintype.card G → S.card = q ∧ T.card = s

theorem Pair.divide (h : Pair k A B) (shape : Mixed q s) (form : Double k q s A) :
    Nonempty (Division k q s A) := by
  obtain ⟨S,T,dis,a,b,x,y,z,f⟩ := form.blocks h.hk
  exact ⟨shape, form, h.size, h.row, h.hk, S, T, dis, a, b, x, y, z, f⟩

namespace Division

variable (P : Division k q s A)

/-- The singleton, or the empty set for a negative row. -/
@[expose]
noncomputable def U : Finset G := (P.S ∪ P.T)ᶜ

omit [Group G] in
theorem site_sum : P.S.card + P.T.card + P.U.card = 19 := by
  rw [U, ← card_union_of_disjoint P.dis, card_compl, P.size]
  have bound := card_le_univ (P.S ∪ P.T)
  have := P.size
  omega

omit [Group G] in
theorem sites :
    P.U.card ≤ 1 ∧ (q = 5 → P.T.card = 13) ∧
      (s = 13 → 12 ≤ P.T.card ∧ 12 + P.U.card ≤ P.T.card) ∧
      (s = 11 → P.T.card = 11 ∧ P.S.card = 7) ∧
      (q = 7 → s = 13 → P.U.card = 0) := by
  have m := P.shape
  unfold Mixed at m
  have := P.site_sum
  have := P.size
  have := P.total
  have := P.large
  have := P.full
  omega

omit [Group G] in
theorem min_size : 65 ≤ P.T.card * P.S.card ∧
    (q = 7 → 77 ≤ P.T.card * P.S.card) := by
  have n := P.size
  have x := P.small
  have y := P.large
  have z := P.total
  rcases P.shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have low : 78 ≤ P.T.card * P.S.card := by
      rcases lt_or_ge P.T.card 13 with l | u
      · exact le_trans (by decide : 78 ≤ 12 * 7) (Nat.mul_le_mul (by omega) (by omega))
      exact Nat.mul_le_mul (by omega : 13 ≤ _) (by omega : 6 ≤ _)
    omega
  · have eq := P.full (by omega)
    rw [eq.1,eq.2]
    decide
  have eq := P.full (by omega)
  rw [eq.1,eq.2]
  decide

omit [Group G] in
include P in
theorem ne : q ≠ s := by have h := P.shape; unfold Mixed at h; omega

theorem cross (pack : Packing k (rowBag (correctedList A B t)) L) :
    cuts P.T P.S t ≤ L.length :=
  pack.cross P.hk P.row P.form.right P.form.left P.ne.symm P.long P.short

end Division

end ConductorDescent.Interval.Nineteen
