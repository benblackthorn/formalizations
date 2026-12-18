module

public import ConductorDescent.Interval.Incidence
public import ConductorDescent.Interval.ParityCuts

/-!
# Counting odd height differences at each lag before using colour balance
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

variable {A B : Slots p (Fin 3) G} {a b : Fin 3 → ℤ}

/-- If every nonzero difference occurs a multiple of p times, so do
all odd differences taken together. The corrections have difference zero. -/
theorem cross_dvd (pp : p.Prime) (lo : 2 < p) (dv : Slots.Divisible A B a b) (t : G) :
    p ∣ cross (oddSites (A.lift a)) t + cross (oddSites (B.lift b)) t := by
  let U : SiteHeights G := (A.lift a,B.lift b)
  let f := heightDifference U t
  have enough : p ∣ (univ.filter fun i => Odd (f i)).card := by
    rw [card_eq_sum_card_image f]
    apply Finset.dvd_sum
    intro d hd
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hd
    have odd := (mem_filter.mp hy).2
    have nz : 0 ≠ f y := fun h => (by decide : ¬ Odd (0 : ℤ)) (h.symm ▸ odd)
    have same : {z ∈ univ.filter (fun i => Odd (f i)) | f z = f y} =
        univ.filter (fun i => f i = f y) := by
      ext i
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨And.right,fun h => ⟨h.symm ▸ odd,h⟩⟩
    rw [same]
    have total : (univ.filter (fun i => f i = f y)).card =
        A.terms a (f y) t + B.terms b (f y) t := by
      generalize hm : f y = d
      have ne : 0 ≠ d := hm ▸ nz
      rw [card_filter,Fintype.sum_sum_type,Fintype.sum_option,Fintype.sum_option]
      rw [Slots.terms,Slots.terms,card_filter,card_filter]
      simp [f,U,heightDifference,Slots.lift,gap,ne,-sum_boole]
      congr 1 <;> apply sum_congr rfl <;> intro x _ <;> congr 1
    rw [total]
    exact dv _ nz.symm t
  rw [show f = heightDifference U t from rfl,odd_lag_card,pp.dvd_mul] at enough
  exact enough.resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) lo)

end ConductorDescent.Interval.Peak
