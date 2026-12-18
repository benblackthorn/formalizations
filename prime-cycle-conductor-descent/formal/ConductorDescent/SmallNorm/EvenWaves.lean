module

public import ConductorDescent.SmallNorm.EightWaves
import ConductorDescent.Boundary.Conjugation
import ConductorDescent.SmallNorm.CycleLengths

/-!
# The inactive involution

With no contribution at the involution, the other lags give at
most four inverse pairs. A nonempty vanishing list needs at
least three. The tests in the two order-five directions exclude
both three and four.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Wave

open Boundary

variable {k : ℕ} {x y z w : ℂ}

private theorem short_even (ho : Odd k) (least : 3 = k.minFac) {X : Multiset ℂ}
    (legal : AllLetters k X) (zero : X.sum = 0)
    (size : X.card = 2 ∨ X.card = 4) : False := by
  have even : Even X.card := by rcases size with h | h <;> rw [h] <;> decide
  obtain ⟨a, b, _, _, _, _, len, _⟩ :=
    sorted_two ho least (short_zero_cycles ho least X legal (by omega) zero)
      (by omega) even (by omega)
  omega

private theorem one (ho : Odd k) (least : 3 = k.minFac) (hx : x ∈ roots k)
    (zero : x + star x = 0) : False :=
  short_even ho least (X := x ::ₘ {star x}) (by
    intro u hu
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact hx
    exact star_letter hx)
    (by rw [Multiset.sum_cons, Multiset.sum_singleton, zero]) (by simp)

theorem two_terms (ho : Odd k) (least : 3 = k.minFac)
    (hx : Term k x) (hy : Term k y) (zero : x + star x + (y + star y) = 0) :
    x = 0 ∧ y = 0 := by
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact ⟨rfl, rfl⟩
  · exact (one ho least hy (by simpa using zero)).elim
  · exact (one ho least hx (by simpa using zero)).elim
  have legal : AllLetters k (x ::ₘ star x ::ₘ y ::ₘ {star y}) := by
    intro u hu
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact hx
    · exact star_letter hx
    · exact hy
    exact star_letter hy
  exact (short_even ho least legal (by
    simpa only [Multiset.sum_cons, Multiset.sum_singleton, add_assoc] using zero)
    (by simp)).elim

private theorem collapse_pair (hx : Term k x) (hy : Term k y)
    (missing : ¬(x ∈ roots k ∧ y ∈ roots k)) :
    Term k (x + y) ∧ (x + y = 0 → x = 0 ∧ y = 0) := by
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · simp [Term]
  · simpa using And.intro (show Term k y from .inr hy) (show y = 0 → True ∧ y = 0 from
      fun h => ⟨trivial, h⟩)
  · simpa using And.intro (show Term k x from .inr hx) (show x = 0 → x = 0 ∧ True from
      fun h => ⟨h, trivial⟩)
  exact (missing ⟨hx, hy⟩).elim

theorem even_waves (ho : Odd k) (least : 3 = k.minFac)
    (hx : Term k x) (hy : Term k y) (hz : Term k z) (hw : Term k w)
    (zero : x + star x + (y + star y) + (z + star z + (w + star w)) = 0)
    (first : Tests k x y z w) (second : Tests k z w (star x) (star y)) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  by_cases left : x ∈ roots k ∧ y ∈ roots k
  · obtain ⟨a, b⟩ := left
    exfalso
    rcases hz with rfl | c <;> rcases hw with rfl | d
    · have eq := two_terms ho least hx hy (by simpa using zero)
      exact letter_ne_zero ho.pos.ne' a eq.1
    · exact first.no_three ho a b (.inl ⟨rfl, d⟩)
    · exact first.no_three ho a b (.inr ⟨c, rfl⟩)
    exact no_eight ho least a b c d zero first second
  by_cases right : z ∈ roots k ∧ w ∈ roots k
  · obtain ⟨c, d⟩ := right
    exfalso
    rcases hx with rfl | a <;> rcases hy with rfl | b
    · have eq := two_terms ho least hz hw (by simpa using zero)
      exact letter_ne_zero ho.pos.ne' c eq.1
    · exact second.no_three ho c d (.inl ⟨star_zero _, star_letter b⟩)
    · exact second.no_three ho c d (.inr ⟨star_letter a, star_zero _⟩)
    exact left ⟨a, b⟩
  obtain ⟨l, nl⟩ := collapse_pair hx hy left
  obtain ⟨r, nr⟩ := collapse_pair hz hw right
  have both := two_terms ho least l r (by rw [star_add, star_add]; linear_combination zero)
  exact ⟨(nl both.1).1, (nl both.1).2, nr both.2⟩

end ConductorDescent.SmallNorm.Time.Ten.Wave
