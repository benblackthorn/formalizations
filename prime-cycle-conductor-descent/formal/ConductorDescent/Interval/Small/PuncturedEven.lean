module

public import ConductorDescent.Interval.Small.MovingRule
import ConductorDescent.SmallNorm.Forty
import ConductorDescent.Interval.ShortRows

/-!
# A punctured row at sixteen or eighteen forces another
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time
open scoped Classical Pointwise

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

namespace SingleShift

variable [Group G]

omit [Group G] in
theorem single_letters (s : Single k q A) (sq : q = Fintype.card G + 1) :
    ∀ x, A x ^ q = 1 := by
  obtain ⟨_, a, _, eq⟩ := s.minus sq
  have power (i : Option G) : completedRow A i ^ q = a ^ q := by
    apply cycle_power s.prime
    rw [← eq]
    exact Multiset.mem_map_of_mem _ (mem_univ_val i)
  exact fun x => (power (some x)).trans ((power none).symm.trans (one_pow _))

private theorem separate {y z : ℕ} (ko : Odd k) (least : 5 = k.minFac)
    (cases : q = 17 ∧ p = 5 ∧ r = 7 ∨ q = 19 ∧ p = 7 ∧ r = 5)
    (pair : (A, B) ∈ legendrePairs k G)
    (s : Single k q A) (sq : q = Fintype.card G + 1)
    (adj : Adjusted B X) (tri : Three k 5 y z X)
    (ys : y = 5 ∨ y = 7) (zs : z = 5 ∨ z = 7) (order : y ≤ z) (len : 5 + y + z = X.card) :
    False := by
  have constants : p.Prime ∧ r.Prime ∧ Odd p ∧ Odd r ∧ Odd q ∧
      (q * r).Coprime p ∧ p ≠ r ∧ 0 < q * r := by
    rcases cases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide
  obtain ⟨pp,rp,po,ro,qo,cop,ne,pos⟩ := constants
  have aq := single_letters s sq
  obtain ⟨m, dm, bp, small⟩ := pick ko.pos pair.2.1 pp pos cop
  have qm := (dvd_mul_right q r).trans dm
  have rm := (dvd_mul_left r q).trans dm
  have am (x) : A x ^ m = 1 := by
    obtain ⟨i, rfl⟩ := qm
    rw [pow_mul, aq, one_pow]
  have sr : 5 ∣ m * p ∧ 7 ∣ m * p := by
    have h := dvd_mul_of_dvd_left rm p
    have t := dvd_mul_left p m
    rcases cases with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
    · exact ⟨t,h⟩
    · exact ⟨h,t⟩
  have short (div : p ∣ m) : (powerImage m (rowBag B)).card < p := by
    have dv : 5 ∣ m ∧ 7 ∣ m := by
      rcases cases with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
      · exact ⟨div,rm⟩
      · exact ⟨rm,div⟩
    have := few_labels adj tri ys zs dv.1 dv.2
    omega
  apply exclude ko.pos pair.2.1 (by omega) adj tri ys zs order len sr.1 sr.2 bp small
  intro t ht
  obtain ⟨a, Y, ha, cy, sz, prod, eq⟩ := remainder ko least s.prime qo sq aq pair
    (five_lags ko least (by omega) pair t ht)
  apply changes ko.pos pair pp s.prime rp ne po ro sq (by omega) qm rm am bp short ha eq prod
  have h := pattern (p := p) (r := r) ko least cy (by omega)
  rwa [sz] at h

theorem companion (ko : Odd k) (least : 5 = k.minFac)
    (n : Fintype.card G = 16 ∨ Fintype.card G = 18)
    (pair : (A, B) ∈ legendrePairs k G) (sa : rowSum A = -1 ∨ rowSum A = 1)
    (sb : rowSum B = -1 ∨ rowSum B = 1) (s : Single k q A) :
    q = Fintype.card G + 1 ∧ Single k q B := by
  have sq := s.length.resolve_right (no_positive_single ko least (.inr n) pair sb s)
  refine ⟨sq, ?_⟩
  rcases five_rows ko least (.inr n) pair.2.1 sb with ⟨r, v⟩ | ⟨y, z, Y, adj, tri, h, g, o, l⟩
  · have sr := v.length.resolve_right (no_positive_single ko least (.inr n) (swap_pair pair) sa v)
    rw [sq, ← sr]
    exact v
  exfalso
  rcases n with h16 | h18
  · exact separate (p := 5) (r := 7) ko least (by omega) pair s sq adj tri h g o l
  exact separate (p := 7) (r := 5) ko least (by omega) pair s sq adj tri h g o l


end SingleShift

end ConductorDescent.Interval.Small
