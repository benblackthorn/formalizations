module

public import ConductorDescent.SmallNorm.EighteenRows
import ConductorDescent.SmallNorm.ElevenLags
import ConductorDescent.SmallNorm.LargeBlock
import ConductorDescent.SmallNorm.ProjectedCompanions
import ConductorDescent.SmallNorm.SeventhProjection
import ConductorDescent.SmallNorm.BlockLabels
import ConductorDescent.SmallNorm.Nonzero

/-!
# Excluding the seven and eleven at eighteen

The forced eleven-cycle leaves projected energy sixty-eight for the
companion. The literal rows retain energy two. The punctured row has
a term of modulus eleven added to a rotation of modulus square root
of two and must exceed sixty-eight.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {k : ℕ} {X : Multiset ℂ} {S : Finset (Fin 7)}
  {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

private theorem impossible {d u : ℂ} (two : d * star d = 2) (unit : u * star u = 1)
    (energy : (d + 11 * u) * star (d + 11 * u) = 68) : False := by
  let z := d * star u
  have norm : z * star z = 2 := by
    unfold z
    rw [star_mul', star_star, mul_mul_mul_comm, two, mul_comm (star _), unit, mul_one]
  have low : z + star z = -5 := by
    unfold z
    rw [star_mul', star_star]
    rw [star_add, star_mul', star_ofNat] at energy
    linear_combination (energy - two - 121 * unit) / 11
  have re := congrArg Complex.re low
  have sq := congrArg Complex.re norm
  simp at re sq
  nlinarith [sq_nonneg z.im]

private theorem marked_eleven (hk : 0 < k) (fd : 5 ∣ k) (sd : 7 ∣ k)
    (h : EighteenMarked k S X) (two : X.sum * star X.sum = 2) :
    (X.map (· ^ 11)).sum * star (X.map (· ^ 11)).sum ≠ 68 := by
  rw [h.sum, star_neg, neg_mul_neg] at two
  have prime : Nat.Prime 11 := by decide
  have d := projected_seventh prime (by decide) two
  obtain ⟨_, _, z, R, form, eq⟩ := h
  have legal := seventh_letters sd Sᶜ
  rw [form] at legal
  have center := legal z (Multiset.mem_cons_self _ _)
  have shift : (X.map (· ^ 11)).sum =
      -((seventhBag Sᶜ).map (· ^ 11)).sum + 11 * z ^ 11 := by
    have missing := collapse prime z
    rw [← recover_puncture prime, Multiset.map_cons, Multiset.sum_cons] at missing
    rw [eq, Multiset.map_add, Multiset.sum_add,
      punctures_power (by decide : Nat.Prime 5) fd
        (fun w hw => legal w (Multiset.mem_cons_of_mem hw)) (by decide), form,
      Multiset.map_cons, Multiset.sum_cons]
    push_cast at missing
    linear_combination missing
  rw [shift]
  exact impossible (by rw [star_neg, neg_mul_neg]; exact d) (unit_power hk center 11)

/-- The first row cannot consist of one seven-cycle and one eleven-cycle. -/
theorem exclude_eleven (ho : Odd k) (least : 5 = k.minFac) (sd : 7 ∣ k)
    (size : Fintype.card G = 18) (pair : (A, B) ∈ legendrePairs k G)
    (zero : rowSum A = 0) (first : Two k 7 11 (rowBag A))
    (second : EighteenLiteral k S (rowBag B) ∨ EighteenMarked k S (rowBag B)) : False := by
  classical
  have prime : Nat.Prime 11 := by decide
  have point (t : G) (ne : t ≠ 1) : lagValue 11 1 A B t = 0 := by
    rw [lagValue, eleven_lag ho least size pair first t ne]
    norm_num
  have sum := lag_total ho.pos (A := A) (B := B) pair.1 pair.2.1 prime 1
  dsimp only at sum
  rw [sum_eq_zero (fun t ht => point t (mem_erase.mp ht).1), zero_add,
    projected_block ho.pos (by decide) prime (by decide) first, ← row_power B, size] at sum
  have energy : ((rowBag B).map (· ^ 11)).sum * star ((rowBag B).map (· ^ 11)).sum = 68 := by
    norm_num only [Nat.cast_ofNat] at sum
    linear_combination -sum
  have two := (partner ho.pos pair zero).2
  rcases second with literal | marked
  · rw [literal.power prime le_rfl two] at energy
    norm_num at energy
  exact marked_eleven ho.pos (by rw [least]; exact Nat.minFac_dvd _) sd marked two energy

end ConductorDescent.SmallNorm
