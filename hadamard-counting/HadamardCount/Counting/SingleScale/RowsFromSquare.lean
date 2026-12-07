/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Counting.SingleScale.SingleScaleRates
import HadamardCount.PartialHadamard.PadCore

/-!
# Sign realizations of `t × n` matrices from square ones

For `1 ≤ t ≤ n`, padding by copies of the first row up to `n` rows maps the `t × n` sign
realizations of `G` injectively to the `n × n` sign realizations of a Gram matrix of
order `n`. A bound on square sign realizations therefore bounds the `t × n` ones
(`sign_count_of_square`).
-/

public section

namespace HadamardCount.Counting

/-- For some `C > 0`, every `G` of order `n ≥ 1` has
`log max(1, |sign realizations of G|) ≤ C n² / log(3n)`. -/
@[expose]
def SquareSignRealizationBound : Prop := ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 1≤n →
  ∀ G : ZMat n n, logCount (signRealizations n n G).ncard ≤ C*(n:ℝ)^2/Real.log (3*(n:ℝ))

private theorem sign_rows_into_square {t n : ℕ} (ht : 1≤t) (htn : t≤n) (G : ZMat t t) :
    ∃ H : ZMat n n, (signRealizations t n G).ncard ≤ (signRealizations n n H).ncard := by
  let e := PartialHadamard.padByFirstRowIndex (n:=n) ht
  let f := PartialHadamard.padByFirstRow (n:=n) ht
  refine ⟨G.submatrix e e,?_⟩
  have inj : Function.Injective f := PartialHadamard.padByFirstRow_injective ht htn
  have hm : f '' signRealizations t n G ⊆ signRealizations n n (G.submatrix e e) := by
    rintro _ ⟨A,hA,rfl⟩
    refine ⟨?_, fun i j => hA.2 (e i) j⟩
    ext i j
    change rowGram A (e i) (e j) = G (e i) (e j)
    rw [hA.1]
  calc
    _ = (f '' signRealizations t n G).ncard := inj.injOn.ncard_image.symm
    _ ≤ _ := Set.ncard_le_ncard hm ((realizations_finite ..).subset (fun _ h => h.1))

/-- A bound on square sign realizations gives the same bound on the `t × n` sign realizations
of every `G`, for `1 ≤ t ≤ n`. -/
theorem sign_count_of_square (H : SquareSignRealizationBound) :
    ∃ C : ℝ, 0<C ∧ ∀ n t : ℕ, 1≤n → 1≤t → t≤n → ∀ G : ZMat t t,
        logCount (signRealizations t n G).ncard ≤ C*(n:ℝ)^2/Real.log (3*(n:ℝ)) := by
  obtain ⟨C,hC,H⟩ := H
  refine ⟨C,hC,?_⟩
  intro n t hn ht htn G
  obtain ⟨J,hJ⟩ := sign_rows_into_square ht htn G
  exact (logCount_mono hJ).trans (H n hn J)

end HadamardCount.Counting
