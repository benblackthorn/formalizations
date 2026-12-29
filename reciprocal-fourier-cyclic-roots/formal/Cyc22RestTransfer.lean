module

public import Cyc22RestMinor

/-! Recover the shared coefficient from the two original missing-row equations. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {S : Signal} {a c e i j k : F} {L M N : ℂ}

theorem physical_cofactors (ha : a ≠ 0) (hi : i ≠ j) (hj : i ≠ k) (hk : j ≠ k)
    (hs : Within {e+i,e+j,e+k} (ft q S)) (hl : S ≠ 0)
    (hu : S (c + -a) = 0) (hv : S (c+a) = 0) :
    ∃ L M N : ℂ, N ≠ 0 ∧ minor q a i j * L = N * minor q a j k ∧
      minor q a i j * M = N * minor q a k i ∧
      ∀ v, raySum q i j k L M N v = centeredSignal q S c e v := by
  let L := slot q S c e i
  let M := slot q S c e j
  let N := slot q S c e k
  have he (v : F) : raySum q i j k L M N v = centeredSignal q S c e v :=
    centered_expansion hi hj hk hs c v
  have hx : raySum q i j k L M N (-a) = 0 := by
    rw [he, centeredSignal, hu, mul_zero, zero_mul]
  have hy : raySum q i j k L M N a = 0 := by
    rw [he, centeredSignal, hv, mul_zero, zero_mul]
  obtain ⟨hL, hM⟩ := linear_holes hx hy
  refine ⟨L, M, N, ?_, hL, hM, he⟩
  intro hN
  have hd := minor_live q ha hi
  rw [hN, zero_mul] at hL hM
  have h1 := (mul_eq_zero.mp hL).resolve_left hd
  have h2 := (mul_eq_zero.mp hM).resolve_left hd
  apply hl
  funext r
  have hr := he (r-c)
  rw [h1, h2, hN, raySum, centeredSignal, show c+(r-c)=r by ring] at hr
  simp only [zero_mul, add_zero] at hr
  have ht := (mul_eq_zero.mp hr.symm).resolve_right (capWave_ne q _)
  exact (mul_eq_zero.mp ht).resolve_left (by norm_num)

theorem phase_transfer (hL : minor q a i j * L = N * minor q a j k)
    (hM : minor q a i j * M = N * minor q a k i)
    (he : ∀ v, raySum q i j k L M N v = centeredSignal q S c e v) (t v : F) :
    N * gap (capWave q) a i j k t v =
      (11 * minor q a i j * capWave q (-((e+t)*c))) *
        (S (c+v) * capWave q ((e+t)*(c+v))) := by
  have hr : N * raySum q i j k (minor q a j k) (minor q a k i) (minor q a i j) v =
      minor q a i j * raySum q i j k L M N v := by
    unfold raySum
    rw [mul_add, mul_add, ← mul_assoc N (minor q a j k),
      ← mul_assoc N (minor q a k i), ← hL, ← hM]
    ring
  have hf : capWave q (e*v) * capWave q (t*v) =
      capWave q (-((e+t)*c)) * capWave q ((e+t)*(c+v)) := by
    rw [← capWave_add, ← capWave_add]
    congr 1
    ring
  calc
    _ = minor q a i j * raySum q i j k L M N v * capWave q (t*v) := by
      rw [phase_gap, ← mul_assoc, hr]
    _ = 11 * minor q a i j * S (c+v) * (capWave q (e*v) * capWave q (t*v)) := by
      rw [he, centeredSignal]
      ring
    _ = _ := by rw [hf]; ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble
