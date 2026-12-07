/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Counting.CountingRealizations
public import HadamardCount.Counting.FullRowCode

/-!
# Square matrices with coded rows

`CodedRows A` says that every row of the `n × n` integer matrix `A` is the decoding
of an `n`-bit word of `FullRowCode` and has squared norm at most `n`. The
realizations of `G` with coded rows form a finite set with at most `2^{n²}`
elements, since the codes of the rows determine the matrix.
-/

public section

namespace HadamardCount.Counting

/-- Every row of `A` is the decoding of an `n`-bit word and has squared norm at most `n`. -/
@[expose]
def CodedRows {n : ℕ} (A : ZMat n n) : Prop :=
  ∀ i, (∃ b, FullRowCode.decode b = A i) ∧
    ∑ j, (A i j : ℝ)^2 ≤ (n : ℝ)

/-- The realizations of `G` with coded rows. -/
@[expose]
def codedRealizations (n : ℕ) (G : ZMat n n) : Set (ZMat n n) :=
  {A | CodedRows A ∧ A * A.transpose = G}

/-- The number of realizations of `G` with coded rows. -/
@[expose]
noncomputable def codedCount (n : ℕ) (G : ZMat n n) : ℕ := (codedRealizations n G).ncard

theorem finite_codedRealizations (n : ℕ) (G : ZMat n n) : (codedRealizations n G).Finite :=
  (realizations_finite n n G).subset (fun _ h => h.2)

theorem codedCount_le_two_pow (n : ℕ) (G : ZMat n n) : codedCount n G ≤ 2 ^ (n*n) := by
  let f : ZMat n n → (Fin n → Fin n → Bool) := fun A i => FullRowCode.encode (A i)
  have hinj : Set.InjOn f (codedRealizations n G) := by
    intro A hA B hB heq
    funext i
    have he := congrArg (fun v : Fin n → Fin n → Bool => FullRowCode.decode (v i)) heq
    simpa only [f, FullRowCode.roundtrip (hA.1 i).1, FullRowCode.roundtrip (hB.1 i).1] using he
  calc
    codedCount n G = (f '' codedRealizations n G).ncard := hinj.ncard_image.symm
    _ ≤ (Set.univ : Set (Fin n → Fin n → Bool)).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) (Set.finite_univ)
    _ = _ := by simp [← pow_mul]

end HadamardCount.Counting
