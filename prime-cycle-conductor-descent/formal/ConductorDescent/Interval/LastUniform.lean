module

public import ConductorDescent.Interval.LastRectangle
import ConductorDescent.Interval.ShortRows

/-!
# Uniform labels after the common power

The mixed edges connect the three blocks. This leaves
only the exceptional products as possible sources of a
nonidentity label, too few to support a cycle.
-/

public section

namespace ConductorDescent.Interval.Last

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {k q r : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {P : Part k} {t x : G}

private theorem single_label (ko : Odd k) (least : 7 = k.minFac)
    (n : Fintype.card G = 24 ∨ Fintype.card G = 26) (pair : (A, B) ∈ legendrePairs k G)
    (l : Triple k q A) (d : Triple k r B) (U : Frame A q) (V : Frame B r)
    (ne : P.label ≠ 1) (hit : term A t x ∈ P.values) : term A t x ∈ U.exceptions t := by
  by_contra miss
  have first := aligned ko least n pair l d U V U.l U.ls
  have second := aligned ko least n pair l d U V U.r U.rs
  have common (y) (inside : y ∈ U.l.sites ∨ y ∈ U.r.sites ∨ y ∈ U.s.sites) :
      A y ^ 1001 = U.s.label := by
    rcases inside with a | b | c
    · exact (U.l.value a).trans first
    · exact (U.r.value b).trans second
    exact U.s.value c
  obtain ⟨left, right⟩ := U.endpoints miss
  apply ne
  rw [← P.common hit, term, star_eq_inv ko.pos.ne' (pair.1 _), ← div_eq_mul_inv, div_pow,
    common x left, common _ right, div_self (U.s.nz ko.pos.ne' pair.1)]

private theorem base (ko : Odd k) (least : 7 = k.minFac)
    (n : Fintype.card G = 24 ∨ Fintype.card G = 26) (pair : (A, B) ∈ legendrePairs k G)
    (l : Triple k q A) (d : Triple k r B) (ne : t ≠ 1) (x : G) :
    term A t x ^ 1001 = 1 := by
  obtain ⟨U⟩ := frame ko.pos.ne' n l
  obtain ⟨V⟩ := frame ko.pos.ne' n d
  obtain ⟨L, pack, rule⟩ := packing ko least n pair l d ne
  have mem : term A t x ∈ rowBag (correctedList A B t) :=
    Multiset.mem_map.mpr ⟨.inl (some x), mem_univ_val _, rfl⟩
  obtain ⟨P, hit, sub⟩ := pick pack rule mem
  rw [P.common hit]
  by_contra diff
  have cover : P.values ⊆ U.exceptions t ∪ V.exceptions t := by
    intro z hz
    apply mem_union.mpr
    rcases P.source diff sub hz with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact .inl (single_label ko least n pair l d U V diff hz)
    exact .inr (single_label ko least n (swap_pair pair) d l V U diff hz)
  have cap := (P.size ko.pos.ne' least).trans ((card_le_card cover).trans (card_union_le _ _))
  have := U.limit t
  have := V.limit t
  omega

theorem uniform (ko : Odd k) (least : 7 = k.minFac)
    (n : Fintype.card G = 24 ∨ Fintype.card G = 26) (pair : (A, B) ∈ legendrePairs k G)
    (l : Triple k q A) (d : Triple k r B) (x y : G) : A x ^ 1001 = A y ^ 1001 := by
  by_cases same : x = y
  · rw [same]
  have ne : x⁻¹ * y ≠ 1 := mt inv_mul_eq_one.mp same
  have eq := base ko least n pair l d ne x
  rw [term, mul_inv_cancel_left, star_eq_inv ko.pos.ne' (pair.1 _),
    ← div_eq_mul_inv, div_pow] at eq
  exact (div_eq_one_iff_eq (pow_ne_zero _ (letter_ne_zero ko.pos.ne' (pair.1 _)))).mp eq

end ConductorDescent.Interval.Last
