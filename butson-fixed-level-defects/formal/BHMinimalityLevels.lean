module

public import BHMinimalityStatement
public import BHMainTangentCore
import BHMainExceptionalGauge
import BHT10PrimeCyclotomic
import BHMinimalityTransport

public section

noncomputable section

namespace BHMinimality

open BHT11Amplify (hadamard)
open BHT11Levels (attainable exceptional)
open BHMain.Exceptional
open BHT10.Fourier
open BHT10.Rational (sumMark flat)
open scoped ComplexConjugate

/-- Group equal letters in the vanishing sum and use the prime cyclotomic
polynomial to identify all multiplicities. -/
theorem length_dvd : primeLength := by
  intro p hp I hI z powers vanish
  have label (j : I) : ∃ a : ZMod p, mark a = z j := by
    obtain ⟨n, hn, he⟩ := (primitive p).eq_pow_of_pow_eq_one (powers j)
    exact ⟨n, by rw [mark, ZMod.val_natCast_of_lt hn, he]⟩
  choose e he using label
  let m (x : ZMod p) : ℕ := ∑ j, if e j = x then 1 else 0
  have weighted : sumMark (fun x => (m x : ℚ)) = 0 := by
    simp only [sumMark, m, Nat.cast_sum, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    simpa [he] using vanish
  have constant (x : ZMod p) : m x = m 0 := by
    exact_mod_cast flat _ weighted x 0
  refine ⟨m 0, ?_⟩
  calc
    Fintype.card I = ∑ x, m x := by unfold m; rw [Finset.sum_comm]; simp
    _ = ∑ _x : ZMod p, m 0 := Finset.sum_congr rfl fun x _ => constant x
    _ = p * m 0 := by simp [ZMod.card]

private theorem divide {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] (H : Matrix I I ℂ)
    (hh : hadamard H) (size : Fintype.card I = 6) (att : p ∈ attainable H) : p ∣ 6 := by
  let : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i, k, ne⟩ := exists_pair_ne I
  obtain ⟨_, r, c, hr, hc, hk⟩ := att
  let B := gauge H r c
  have pow (a b : I) : B a b ^ p = 1 := hk a b
  rw [← size]
  refine length_dvd p (fun j => B i j * conj (B k j)) ?_
    ((gauge_hadamard hh hr hc).2.2 i k ne)
  intro j
  rw [mul_pow, ← map_pow, pow, pow, map_one, mul_one]

theorem lower_levels : smallLevels := by
  intro I hI ni H hh size
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h5 : 5 ∉ attainable H := fun h => (by decide : ¬5 ∣ 6) (divide H hh size h)
  have h7 : 7 ∉ attainable H := fun h => (by decide : ¬7 ∣ 6) (divide H hh size h)
  refine ⟨h5, h7, ?_⟩
  intro k att lt
  have positive := att.1
  have ne5 : k ≠ 5 := fun e => h5 (e ▸ att)
  have ne7 : k ≠ 7 := fun e => h7 (e ▸ att)
  simp only [EqualRanks, cut_rank]
  apply equal_at_attainable _ hh att
  unfold exceptional
  omega

end BHMinimality
end
