module

public import ConductorDescent.SmallNorm.TernaryReturn
public import ConductorDescent.SmallNorm.TernaryRebalance

/-!
# Using the same reduction twice

A first application to seventh powers leaves the original rows
in the twenty-first roots. Their corrected lists are balanced,
so a second application works on the original entries, with the
same tables and a fresh choice of time coordinates.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary

universe u

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ} {k : ℕ}

private theorem basic_signed (ho : Odd k) (row : IsRow k A) (sign : rowSum A = -1 ∨ rowSum A = 1)
    (c : Candidate A) (zero : c.n = 0) : IsRow 3 A ∧ rowSum A = -1 := by
  obtain ⟨sum, power⟩ := c.basic zero
  rcases sign with e | e
  · have h := neg_inj.mp (sum.symm.trans e)
    rw [h, one_pow] at power
    exact ⟨power, e⟩
  have h : c.H 0 = -1 := by rw [← e, sum, neg_neg]
  have hk := congrArg (fun z : ℂ => z ^ k) (power 1)
  rw [h, pow_right_comm, pow_right_comm (-1), ho.neg_one_pow,
    show A 1 ^ k = 1 from row 1] at hk
  norm_num at hk

/-- Complementary normalized readings in the odd alphabet must use template zero. -/
@[expose]
def Reduction (k : ℕ) (G : Type u) [Group G] [Fintype G] : Prop :=
  ∀ {A B : G → ℂ}, IsRow k A → IsRow k B → Uniform A B →
    ∀ c : Candidate A, ∀ d : Candidate B, c.n = 0 ∧ d.n = 0

theorem twice (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 11)
    (pair : (A, B) ∈ legendrePairs k G) (left : rowSum A = -1 ∨ rowSum A = 1)
    (right : rowSum B = -1 ∨ rowSum B = 1) (split : Separated A B)
    (reduce : Reduction k G) : (A, B) ∈ normalizedPairs 3 G := by
  have a := shape ho least size pair.1 left
  have b := shape ho least size pair.2.1 right
  obtain ⟨c⟩ := candidate ho.pos.ne' size a.project
  obtain ⟨d⟩ := candidate ho.pos.ne' size b.project
  have u := split.uniform_mod_seven ho.pos pair
  obtain ⟨zc, zd⟩ := reduce (fun i => letter_pow (pair.1 i)) (fun i => letter_pow (pair.2.1 i))
    u c d
  obtain ⟨ap, ar, as⟩ := at_zero ho least pair.1 a c zc
  obtain ⟨bp, br, bs⟩ := at_zero ho least pair.2.1 b d zd
  obtain ⟨v⟩ := candidate ho.pos.ne' size ap
  obtain ⟨w⟩ := candidate ho.pos.ne' size bp
  obtain ⟨zv, zw⟩ := reduce pair.1 pair.2.1 (rebalance size pair ar br as bs) v w
  obtain ⟨ha, sa⟩ := basic_signed ho pair.1 left v zv
  obtain ⟨hb, sb⟩ := basic_signed ho pair.2.1 right w zw
  exact ⟨⟨ha, hb, pair.2.2⟩, sa, sb⟩

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
