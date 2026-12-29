module

public import Cyc22ElevenResidue
public import Cyc22BorderRank
public import Mathlib.Algebra.Field.ZMod
public import Cyc22FixturePrimes

public section

/- Same ordered rows and columns in the exact matrix and every sample.
   The determinant-to-bins links below are obligations, not an oracle
   for obtaining them from a matrix of unrelated residues. -/
namespace Cyc22.Eleven

variable {K : Type} [Field K] {n r : ℕ}
scoped instance sampleFirstPrime : Fact (Nat.Prime 90971) := ⟨Fixture.prime90971⟩
scoped instance sampleSecondPrime : Fact (Nat.Prime 91081) := ⟨Fixture.prime91081⟩

/-- Common integer coefficients realizing an exact value and its two prime-field tables. -/
structure Agrees (z : K) (x : D → ZMod 90971) (y : D → ZMod 91081)
    (a : K) (b : D → ZMod 90971) (d : D → ZMod 91081) (c : Bins) : Prop where
  exact_value : a = c.value z
  first : ∀ k, b k = c.value (x k)
  second : ∀ k, d k = c.value (y k)

theorem exact_rank {z : K} (hz : geom z = 0) (hi : Independent z)
    {x : D → ZMod 90971} {y : D → ZMod 91081}
    {u : ZMod 90971} {v : ZMod 91081} (hx : Good x u) (hy : Good y v)
    (M : Matrix (Fin n) (Fin n) K)
    (P : D → Matrix (Fin n) (Fin n) (ZMod 90971))
    (Q : D → Matrix (Fin n) (Fin n) (ZMod 91081))
    (ρ κ : Fin r → Fin n)
    (pivot : ∃ c, Agrees z x y (M.submatrix ρ κ).det
      (fun k => ((P k).submatrix ρ κ).det) (fun k => ((Q k).submatrix ρ κ).det) c)
    (live : (∃ k, ((P k).submatrix ρ κ).det ≠ 0) ∨
            (∃ k, ((Q k).submatrix ρ κ).det ≠ 0))
    (borders : r < n → ∀ i j, ∃ c : Bins, c.Small ∧
      Agrees z x y (border M ρ κ i j).det
        (fun k => (border (P k) ρ κ i j).det)
        (fun k => (border (Q k) ρ κ i j).det) c)
    (hp : r < n → ∀ k, (P k).rank ≤ r)
    (hq : r < n → ∀ k, (Q k).rank ≤ r) :
    M.rank = r := by
  apply rank_by_border M ρ κ
  · obtain ⟨c, h⟩ := pivot
    intro bad
    have flat := flat_of_zero c hz hi (h.exact_value.symm.trans bad)
    rcases live with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact hk ((h.first k).trans (zero_of_flat c (hx.root k) flat))
    · exact hk ((h.second k).trans (zero_of_flat c (hy.root k) flat))
  · intro hr i j
    obtain ⟨c, small, h⟩ := borders hr i j
    refine h.exact_value.trans (zero_of_flat c hz (flat_of_places hx hy c small ?_ ?_))
    · exact fun k => (h.first k).symm.trans (zero_border (P k) ρ κ (hp hr k) i j)
    · exact fun k => (h.second k).symm.trans (zero_border (Q k) ρ κ (hq hr k) i j)

end Cyc22.Eleven
