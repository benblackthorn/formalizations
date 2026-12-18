module

public import ConductorDescent.Statements.TwoCycles
import ConductorDescent.ShortSums.Bags
import ConductorDescent.Boundary.Positions

/-!
# What a single corrected lag forces

The crossings of a nonbase cycle occupy two inverse cosets. At a
nonidentity lag the count in each is strictly between zero and the
cycle length. A partition into whole cycles therefore needs the other
row in one of the two orientations.
-/

public section

namespace ConductorDescent

open Boundary Boundary.Projection ShortSums

universe u

variable {G : Type u} [Group G] [Fintype G] {k r : ℕ} {A : G → ℂ}

private theorem overlap_counts (ko : Odd k) (pp : r.Prime) (n : Fintype.card G = 2 * r - 1)
    (hA : IsRow k A) (first : TwoCycles k r (1 ::ₘ rowBag A))
    {a : ℂ} (ha : IsLetter k a) (outside : a ^ r ≠ 1)
    (labels : ∀ x, A x ^ r = 1 ∨ A x ^ r = a ^ r)
    (bag : (secondSites r A).val.map A = cycleBag r a) {t : G} (ht : t ≠ 1) :
    (1 ≤ outsideOverlap r A t ∧ outsideOverlap r A t < r) ∧
    (cosetPart r A t (a ^ r)).card + outsideOverlap r A t = r ∧
    (cosetPart r A t (a ^ r)⁻¹).card + outsideOverlap r A t = r := by
  classical
  obtain ⟨u, _, hu, sites, _, parts⟩ :=
    crossing_formulas ko pp hA (sum_of_two pp first) ha ha rfl outside labels bag
  have h : outsideOverlap r A t = overlap (cycleSites r u) t := by
    rw [sites, overlap_eq]
    simp [outsideOverlap, secondSites, Finset.filter_filter]
  rw [h]
  exact ⟨right_overlap_bounds n _ (cycleSites_card u hu) t ht, (parts t).1.1, (parts t).2.1⟩

/-- The one-lag overlap sum and the two possible orientations of the companion. -/
theorem two_overlaps :
  ∀ (k r : ℕ) (G : Type u) [Group G] [Fintype G],
    1 < k → Odd k → r.Prime → r ∣ k → Fintype.card G = 2 * r - 1 →
    ∀ A B : G → ℂ, IsRow k A → IsRow k B →
    SplitsIntoCycles 2 r (completedRow A) → SplitsIntoCycles 2 r (completedRow B) →
    ∀ t : G, t ≠ 1 → SplitsIntoCycles 4 r (correctedList A B t) →
    ∀ x : G, A x ^ r ≠ 1 →
      outsideOverlap r A t + outsideOverlap r B t = r ∧
      ∃ y : G, (B y ^ r = A x ^ r ∨ B y ^ r = (A x ^ r)⁻¹) ∧
        ∀ z : G, B z ^ r = 1 ∨ B z ^ r = B y ^ r := by
  intro k r G _ _ _ ko pp _ n A B hA hB ca cb t ht lag x hx
  have first := two_of_split pp hA ca
  have second := two_of_split pp hB cb
  obtain ⟨a, ha, la, ba⟩ := row_cosets pp first
  obtain ⟨b, hb, lb, bb⟩ := row_cosets pp second
  have hit := (la x).resolve_left hx
  have ne : a ^ r ≠ 1 := fun eq => hx (hit.trans eq)
  obtain ⟨low, mass, _⟩ := overlap_counts ko pp n hA first ha ne la (ba ne) ht
  have dv := (coset_lag pp (four_of_split pp hA hB lag) ne).2
  have matchB : a ^ r = b ^ r ∨ a ^ r = (b ^ r)⁻¹ := by
    by_contra! h
    rw [cosetPart_empty ko.pos.ne' hB lb ne h.1 h.2, Multiset.card_zero, add_zero] at dv
    have := Nat.le_of_dvd (by omega) dv
    omega
  have neB : b ^ r ≠ 1 := by
    intro eq
    simp [eq, ne] at matchB
  obtain ⟨high, plus, minus⟩ := overlap_counts ko pp n hB second hb neB lb (bb neB) ht
  constructor
  · refine lag_sum_of_divisible low high mass ?_ dv
    rcases matchB with e | e
    · rwa [e]
    · rwa [e]
  have card : (secondSites r B).card = r := by
    simpa using congrArg Multiset.card (bb neB)
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (card.symm ▸ pp.pos)
  have label := (lb y).resolve_left (Finset.mem_filter.mp hy).2
  rw [hit]
  refine ⟨y, ?_, fun z => (lb z).imp_right fun e => e.trans label.symm⟩
  rw [label]
  exact matchB.imp Eq.symm fun e => by rw [e, inv_inv]

end ConductorDescent
