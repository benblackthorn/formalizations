module

public import ConductorDescent.Interval.NineQuotients
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Index

/-!
# Transmitting a period across cosets

When a union of translates is supported on a single coset,
all translating elements have the same conjugation action
on the abelian kernel.
-/

public section

namespace ConductorDescent.Interval.Band

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Group G] [Fintype G] {π : G →* Nine.Three}

private theorem commute (n : Fintype.card G = 27) (onto : Function.Surjective π)
    {x y : G} (hx : π x = 1) (hy : π y = 1) : x * y = y * x := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have card : Nat.card π.ker = 3 ^ 2 := by
    have eq := Subgroup.card_ker_mul_card_range π
    rw [MonoidHom.range_eq_top.mpr onto, Subgroup.card_top,
      Nat.card_eq_fintype_card (α := Nine.Three), Fintype.card_multiplicative, Fintype.card_fin,
      Nat.card_eq_fintype_card (α := G), n] at eq
    omega
  let : CommGroup π.ker := IsPGroup.commGroupOfCardEqPrimeSq card
  exact congrArg Subtype.val (mul_comm (⟨x,hx⟩ : π.ker) ⟨y,hy⟩)

/-- Every point of the second set lies in a translate of the first
contained in the second, using one coset of shifts. -/
@[expose]
def Covered (π : G →* Nine.Three) (U V : Finset G) (k : Nine.Three) : Prop :=
  ∀ t ∈ V, ∃ z, π z = k ∧ (∃ u ∈ U, t = u * z) ∧ ∀ u ∈ U, u * z ∈ V

theorem conflict (n : Fintype.card G = 27) (onto : Function.Surjective π)
    {U V : Finset G} {k : Nine.Three} (hits : Covered π U V k) (size : V.card = 7)
    {q : G} (kernel : π q = 1) (ne : q ≠ 1) (period : ∀ u ∈ U, u * q ∈ U) : False := by
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < V.card by omega)
  obtain ⟨w, hw, _⟩ := hits v hv
  have nz : w⁻¹ * q * w ≠ 1 := by
    intro e
    exact ne (by simpa [mul_assoc] using congrArg (fun x => w * x * w⁻¹) e)
  have cop : V.card.Coprime (Fintype.card G) := by rw [n, size]; decide
  obtain ⟨t, ht⟩ := card_pos.mp (cross_pos (S := V) cop nz)
  obtain ⟨member, out⟩ := mem_filter.mp ht
  obtain ⟨z,hz,⟨u,hu,rfl⟩,all⟩ := hits t member
  have comm := commute n onto (x := z * w⁻¹) (by rw [map_mul, map_inv, hw, hz, mul_inv_cancel])
    kernel
  apply mem_compl.mp out
  have eq : u * z * (w⁻¹ * q * w) = u * q * z := by
    calc
      _ = u * ((z * w⁻¹) * q) * w := by group
      _ = _ := by rw [comm]; group
  rw [eq]
  exact all _ (period _ hu)

end ConductorDescent.Interval.Band
