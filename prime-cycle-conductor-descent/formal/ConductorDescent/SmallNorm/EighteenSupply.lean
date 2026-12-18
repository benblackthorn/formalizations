module

public import ConductorDescent.SmallNorm.EighteenRows
public import ConductorDescent.SmallNorm.ThirteenSupply
import ConductorDescent.SmallNorm.PuncturePowers
import ConductorDescent.SmallNorm.LargeCycleLabels
import ConductorDescent.SmallNorm.IncidentProducts
import ConductorDescent.SmallNorm.BlockLabels

/-!
# No shifted thirteen-cycle at eighteen

The three companions supply at most ten distinct fifth powers from
the sixty-fifth roots. The mixed row adds at most two. A thirteen-cycle
whose thirteenth power is a nonidentity fifth root would need thirteen.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {k : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
  {X : Multiset ℂ} {S : Finset (Fin 7)}

private theorem marked_labels (h : EighteenMarked k S X) :
    (powerImage (5 * 77) X).card ≤ 1 := by
  obtain ⟨_, _, u, R, form, eq⟩ := h
  have legal := seventh_letters (dvd_refl 7) Sᶜ
  rw [form] at legal
  have all : AllLetters (5 * 77) X := by
    rw [eq]
    intro z hz
    rcases Multiset.mem_add.mp hz with hit | hit
    · have mem : z ∈ cycleBag 11 u :=
        recover_puncture (by decide : Nat.Prime 11) u ▸ Multiset.mem_cons_of_mem hit
      have base : z ∈ roots (11 * 7) := by
        change z ^ (11 * 7) = 1
        rw [pow_mul, cycle_power (by decide : Nat.Prime 11) mem, pow_right_comm,
          legal _ (Multiset.mem_cons_self _ _), one_pow]
      exact letter_of_dvd (by decide : 11 * 7 ∣ 5 * 77) base
    have tail : AllLetters 7 R := fun w hw => legal _ (Multiset.mem_cons_of_mem hw)
    exact letter_of_dvd (by decide : 5 * 7 ∣ 5 * 77)
      (punctures_letters (by decide : Nat.Prime 5) tail z hit)
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hx)
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hy)
  exact (all _ hz).trans (all _ hw).symm

theorem eighteen_supply (hk : 0 < k) (row : IsRow k B)
    (h : EighteenLiteral k S (rowBag B) ∨ EighteenMarked k S (rowBag B)) (t : G) :
    Supply B t := by
  rcases h with ⟨Y, ⟨_, first⟩ | ⟨_, second⟩, eq⟩ | marked
  · have pp : Nat.Prime 5 := by decide
    exact incident_supply hk row eq
      (first.labels pp pp pp (dvd_refl 5) (dvd_refl 5) (dvd_refl 5)) t
  · have few : (powerImage (5 * 7) (rowBag B)).card ≤ 3 := by
      rw [eq]
      exact extra_labels (by decide) (second.labels (by decide) (by decide)
        (by decide) (by decide))
    exact supply_of_labels hk row (by decide : Nat.Coprime 13 7) few t
  exact supply_of_labels hk row (by decide : Nat.Coprime 13 77)
    ((marked_labels marked).trans (by decide)) t

/-- The mixed row supplies at most two more labels beyond the base.
Together the two sets miss at least one of the required labels. -/
theorem exclude_shifted (hk : 0 < k) (row : IsRow k A) (first : Two k 5 13 (rowBag A))
    {t : G} (few : Supply B t) {a : ℂ} (ha : a ∈ roots k) (ne : a ^ 13 ≠ 1)
    (fifth : (a ^ 13) ^ 5 = 1) (sub : cycleBag 13 a ≤ rowBag (correctedList A B t)) :
    False := by
  have pp : Nat.Prime 5 := by decide
  have qp : Nat.Prime 13 := by decide
  obtain ⟨_, _, b, hb, c, hc, form⟩ := first
  have nd : ((cycleBag 5 b).map (· ^ 13)).Nodup := by
    apply Multiset.toFinset_card_eq_card_iff_nodup.mp
    rw [Multiset.card_map, card_cycleBag]
    exact labels_exact hk hb pp (by decide)
  have common (x) (hx : x ∈ cycleBag 5 b) (y) (hy : y ∈ cycleBag 5 b) : x ^ 5 = y ^ 5 :=
    (cycle_power pp hx).trans (cycle_power pp hy).symm
  obtain ⟨L, bound, left⟩ := extra_labels_at hk row hc qp nd common form t ne
  obtain ⟨R, low, one, right⟩ := few
  have cover : powerImage 5 (cycleBag 13 a) ⊆ L ∪ R := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
    have val := cycle_power qp hx
    have legal : x ^ 65 = 1 := by
      rw [show 65 = 13 * 5 by rfl, pow_mul, val, fifth]
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le sub hx)
    apply mem_union.mpr
    rcases i with (_ | y) | (_ | y)
    · exact .inr (by change (1 : ℂ) ^ 5 ∈ R; rw [one_pow]; exact one)
    · rcases left y val with e | mem
      · exact .inr (e.symm ▸ one)
      exact .inl mem
    · exact .inr (by change (1 : ℂ) ^ 5 ∈ R; rw [one_pow]; exact one)
    exact .inr (right y legal)
  have cap := (card_le_card cover).trans (card_union_le _ _)
  rw [labels_exact hk ha qp (by decide)] at cap
  omega

end ConductorDescent.SmallNorm
