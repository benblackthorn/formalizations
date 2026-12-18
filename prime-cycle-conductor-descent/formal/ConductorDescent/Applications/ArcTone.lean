module

public import ConductorDescent.Applications.ArcNorm

/-!
# A signed difference for each pentagon

Expanding the two marks in the lifted correlation leaves a
linear term at the two opposite digits. Subtracting twelve at
zero accounts for the original diagonal correction.
-/

public section

namespace ConductorDescent.Pentagon.Parity

/-- Compute one entry of the parity comparison using just the even column. -/
@[expose]
def tone (F : Row) (d : Digit 5) : ℤ :=
  2*corr (fun x => F 0 x) (fun x => F 0 x) d +
    (F 0 d : ℤ) + F 0 (-d) - 12*mark d

private theorem entry (F : Row) (d : Digit 5) :
    corr (lifted F) (lifted F) d = 2*tone F d + 25*mark d := by
  have a (g : Digit 5 → ℤ) : (∑ x, g x * (mark (x-d) : ℤ)) = g d := by
    simp [mark, sub_eq_zero]
  have b (g : Digit 5 → ℤ) : (∑ x, (mark x : ℤ) * g x) = g 0 := by
    simp [mark]
  have h : corr (lifted F) (lifted F) d =
      4*corr (fun x => F 0 x) (fun x => F 0 x) d +
      (∑ x, 2*(F 0 x : ℤ) * mark (x-d)) +
      ∑ x, (mark x : ℤ) * lifted F (x-d) := by
    rw [corr, corr, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [lifted, lifted]; ring
  rw [h, a, b (fun x => lifted F (x-d)), zero_sub, lifted, tone,
    show mark (-d) = mark d by simp [mark]]
  ring

theorem difference {F : Row} (h : Good F) {d e : Digit 5} (he : 5*d = 5*e) :
    contrast F d - contrast F e = 2*(tone F d - tone F e) := by
  rw [contrast_eq, contrast_eq, sub_sub_sub_comm, ← lifted_diff h he, entry, entry]
  ring

theorem opposite {F G : Row} (hf : Good F) (hg : Good G) (hm : Linked F G)
    {d e : Digit 5} (he : 5*d = 5*e) :
    tone F d - tone F e = -(tone G d - tone G e) := by
  have hh : contrast F d + contrast G d = contrast F e + contrast G e := hm 0 1 d e he
  have hu := difference hf he
  have hv := difference hg he
  omega

end ConductorDescent.Pentagon.Parity
