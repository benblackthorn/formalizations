module

public import ConductorDescent.Interval.NineteenDirections
public import ConductorDescent.Interval.NineteenFiveHits

/-!
# Prime cycles available away from the base label

A prescribed exponent collapses some of the cycles and projects
the others injectively. If every collapsed cycle has label one,
any other label occurs at most once per remaining cycle.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {P : Division k q s A} {Q : Division k p r B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ}

/-- Every cycle collapsed by this exponent is at the base. -/
@[expose]
def Fixed (k m : ℕ) (X : Multiset ℂ) : Prop :=
  ∀ {p : ℕ} {z : ℂ}, p.Prime → p ∣ m → z ∈ roots k →
    cycleBag p z ≤ X → z ^ m = 1

private theorem thin (hk : k ≠ 0) (pp : p.Prime) (pd : p ∣ k) (hz : z ∈ roots k)
    (out : ¬ p ∣ m) (w : ℂ) : powerCount m w (cycleBag p z) ≤ 1 := by
  have pack : Packing k (cycleBag p z + 0) [p] := .cons pp pd hz .nil
  simpa using pack.power_le hk (by simpa using out : ∀ r ∈ [p], ¬ r ∣ m) w

theorem Fixed.available (fixed : Fixed k (q * s) X) (hk : k ≠ 0) (diff : q ≠ s)
    (pack : Packing k X L) (ne : w ≠ 1) :
    powerCount (q * s) w X + L.count q + L.count s ≤ L.length := by
  induction pack with
  | nil => simp [powerCount]
  | @cons p a X L pp pd ha tail ih =>
    have bound := ih (fun rp rd hz sub => fixed rp rd hz (sub.trans le_add_self))
    simp only [powerCount_add, List.count_cons, List.length_cons, beq_iff_eq]
    by_cases d : p ∣ q * s
    · have zero : powerCount (q * s) w (cycleBag p a) = 0 := by
        apply Multiset.count_eq_zero.mpr
        intro mem
        obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp mem
        exact ne ((powered d (cycle_power pp hx)).trans (fixed pp d ha le_self_add))
      split_ifs <;> omega
    have := thin hk pp pd ha d w
    have l : p ≠ q := by rintro rfl; exact d (dvd_mul_right _ _)
    have u : p ≠ s := by rintro rfl; exact d (dvd_mul_left _ _)
    simp only [l, u, ite_false]
    omega

theorem expense (hk : k ≠ 0) (pack : Packing k X L) (out : ¬ p ∣ m) (w : ℂ) :
    powerCount m w X + (p - 1) * L.count p ≤ L.sum := by
  induction pack with
  | nil => simp [powerCount]
  | @cons r a X L rp rd ha tail ih =>
    simp only [List.sum_cons, powerCount_add, List.count_cons, beq_iff_eq, Nat.mul_add]
    by_cases eq : r = p
    · subst r
      have := thin hk rp rd ha out w
      have := rp.two_le
      rw [ite_eq_left rfl, mul_one]
      omega
    have top := powerCount_le m w (cycleBag r a)
    rw [card_cycleBag] at top
    rw [ite_eq_right eq, mul_zero]
    omega

theorem off_of_power {z : ℂ} (d : p ∣ m) (ne : z ^ m ≠ 1) : z ^ p ≠ 1 :=
  fun eq => ne ((powered d (eq.trans (one_pow _).symm)).trans (one_pow _))

end ConductorDescent.Interval.Nineteen
