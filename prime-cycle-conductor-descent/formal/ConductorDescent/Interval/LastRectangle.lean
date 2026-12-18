module

public import ConductorDescent.Interval.LastCharge
import ConductorDescent.Interval.TimeCuts
import ConductorDescent.Interval.PowerImages

/-!
# A rectangle of unaffected crossings

At most four seventh powers are exceptional. Varying the
endpoint in the longer block makes these powers distinct,
so at least six choices remain. Even after both deletions
there are at least thirty-six products in this rectangle.
-/

public section

namespace ConductorDescent.Interval.Last

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {k q r : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {S : Slot A 7} {T : Slot A q} {U : Frame A q} {V : Frame B r}

omit [Group G] [Fintype G] in
private theorem distinct (hk : k ≠ 0) (row : IsRow k A)
    (S : Slot A 7) (T : Slot A q) (diff : q ≠ 7) :
    Set.InjOn (fun y => A S.pin ^ 7 / A y ^ 7) ↑T.sites := by
  intro x hx y hy eq
  have nz (u) := pow_ne_zero 7 (letter_ne_zero hk (row u))
  apply T.block.1 hx hy
  apply equal_powers ((Nat.coprime_primes T.prime (by decide : Nat.Prime 7)).mpr diff)
    T.prime.pos (T.block.2 _ hx _ hy)
  exact (mul_left_cancel₀ (nz _) ((div_eq_div_iff (nz x) (nz y)).mp eq)).symm

private theorem choices (hk : k ≠ 0) (row : IsRow k A)
    (S : Slot A 7) (T : Slot A q) (big : 11 ≤ q) (U : Frame A q) (V : Frame B r) :
    ∃ R ⊆ T.sites, 6 ≤ R.card ∧
      ∀ x ∈ S.sites, ∀ t, x * t ∈ R → term A t x ^ 7 ∉ U.warning ∪ V.warning := by
  let E := U.warning ∪ V.warning
  let f := fun y => A S.pin ^ 7 / A y ^ 7
  let F := T.sites.filter fun y => f y ∈ E
  have small : F.card ≤ 4 := by
    have inj : Set.InjOn f ↑F := (distinct hk row S T (by omega)).mono (filter_subset _ _)
    exact (card_le_card_of_injOn f (fun y hy => (mem_filter.mp hy).2 : Set.MapsTo f ↑F ↑E)
      inj).trans ((card_union_le _ _).trans (Nat.add_le_add card_le_two card_le_two))
  refine ⟨T.sites \ F, sdiff_subset, ?_, ?_⟩
  · rw [card_sdiff_of_subset (filter_subset _ _)]
    have := T.low
    unfold F at small
    omega
  intro x hx t ht
  obtain ⟨inside, out⟩ := mem_sdiff.mp ht
  rw [term, star_eq_inv hk (row _), ← div_eq_mul_inv, div_pow, S.block.2 _ hx _ S.mem]
  exact fun h => out (mem_filter.mpr ⟨inside, h⟩)

theorem aligned (ko : Odd k) (least : 7 = k.minFac)
    (n : Fintype.card G = 24 ∨ Fintype.card G = 26) (pair : (A, B) ∈ legendrePairs k G)
    (l : Triple k q A) (d : Triple k r B) (U : Frame A q) (V : Frame B r)
    (S : Slot A 7) (dis : Disjoint S.sites U.s.sites) : S.label = U.s.label := by
  have := shape n l
  have := shape n d
  by_contra diff
  obtain ⟨R, sub, large, good⟩ := choices ko.pos.ne' pair.1 S U.s (by omega) U V
  have upper : S.sites.card * R.card ≤ (Fintype.card G - 1) * 1 := by
    apply capacity (dis.mono_right sub)
    intro t ne
    obtain ⟨L, pack, rule⟩ := packing ko least n pair l d ne
    let E := U.exceptions t ∪ V.exceptions t
    have small : E.card ≤ 4 := (card_union_le _ _).trans
      (Nat.add_le_add (U.limit t) (V.limit t))
    have hit (x : G) (hx : x ∈ S.sites) (tx : x * t ∈ R) :
        ∃ P : Part k, term A t x ∈ P.values ∧ 3 ≤ (P.values ∩ E).card := by
      have mem : term A t x ∈ rowBag (correctedList A B t) :=
        Multiset.mem_map.mpr ⟨.inl (some x), mem_univ_val _, rfl⟩
      obtain ⟨P, hp, cover⟩ := pick pack rule mem
      have base : P.label ≠ 1 := by
        rw [← P.common hp, term, S.ratio U.s ko.pos.ne' pair.1 hx (sub tx)]
        exact mt (div_eq_one_iff_eq (U.s.nz ko.pos.ne' pair.1)).mp diff
      exact ⟨P, hp, charge ko least pair U V (by omega) (by omega) base cover hp
        (good x hx t tx)⟩
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨a, b⟩ := mem_filter.mp hx
    obtain ⟨c, e⟩ := mem_filter.mp hy
    obtain ⟨P, u, i⟩ := hit x a b
    obtain ⟨Q, v, j⟩ := hit y c e
    exact unique_cross (S := S) (T := U.s) ko.pos.ne' pair.1 (by omega)
      a (sub b) c (sub e) P.prime (shared small i j u v)
  have := Nat.mul_le_mul (by have := S.low; omega : 6 ≤ S.sites.card) large
  omega

end ConductorDescent.Interval.Last
