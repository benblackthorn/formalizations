module

public import ConductorDescent.Interval.Peak.LeastSide

/-!
# The loss inside the exceptional cosets
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Rectangle

open scoped Pointwise

variable {K A B C D H J : Finset G} {m h : ℕ}

theorem opposite (s : Tight K m H B) : Bᶜ = H*Kᶜ := by
  ext x
  rw [mem_compl]
  constructor
  · intro nx
    by_contra missing
    apply nx
    apply s.close'
    intro y hy
    by_contra absent
    exact missing (mem_mul.mpr ⟨y,hy,_,mem_compl.mpr absent,mul_inv_cancel_left _ _⟩)
  intro mem hx
  obtain ⟨u,hu,y,hy,rfl⟩ := mem_mul.mp mem
  exact mem_compl.mp hy (by simpa using s.edge hu hx)

omit [Fintype G] in
theorem disjoint_gap (s : Tight K m H B) (g : ClosedGroup H) {x y : G}
    (hx : x ∈ H) (hy : y ∉ B) : x⁻¹*y ∉ B := by
  intro h
  exact hy (by simpa using stable s g hx h)

theorem size_congruence {n b h : ℕ} (dvd : h ∣ n) (div : h ∣ b)
    (odd : Odd n) (wide : n ≤ 2*(h+b)+1) (lt : 2*b < n) (big : 1 < h) :
    2*(h+b) = n+h := by
  have l : h ∣ n-2*b := Nat.dvd_sub dvd (dvd_mul_of_dvd_right div _)
  have pos : 0 < n-2*b := by omega
  have o : Odd (n-2*b) := by obtain ⟨i,e⟩ := odd; exact ⟨(n-2*b)/2,by omega⟩
  obtain ⟨v,hv⟩ := l
  have ov : Odd v := Odd.of_dvd_nat o ⟨h,by rw [hv,mul_comm]⟩
  have eq : v=1 := by
    by_contra ne
    obtain ⟨j,hj⟩ := ov
    have := Nat.mul_le_mul_left h (show 3 ≤ v by omega)
    omega
  rw [eq,mul_one] at hv
  omega

theorem gap_size (lo : 11 ≤ p) (n : Fintype.card G = 4*p-1)
    (c : K.card + 2 = 2*p) (s : Tight K m H B)
    (g : ClosedGroup H) (big : 1 < H.card) :
    2*m = Fintype.card G + H.card ∧ 2*(K \ B).card + 3 = H.card := by
  have width := s.bound (start (card_pos.mp (show 0 < K.card by omega)))
  rw [card_singleton] at width
  have sb := inside s.toBox g
  have le := card_le_card sb
  have e := s.size
  have h := size_congruence g.order (g.dvd' (stable s g))
    (show Odd (Fintype.card G) from ⟨2*p-1,by omega⟩) (by omega) (by omega) big
  rw [card_sdiff_of_subset sb]
  omega

end Rectangle

end ConductorDescent.Interval.Peak
