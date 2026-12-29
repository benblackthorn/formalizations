module

public import Cyc22TwelveFoldPower
public import Mathlib.Data.Finset.Card

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace Fold

theorem force {m : K → K} {S : Finset K} {u v : K} (hS : S.card = 4)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v)
    (hm : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ T : K → K, wedge m T u v x y z = 0) :
    ∀ x ∈ S, m x = 0 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  intro x hx
  have hs : (S.erase x).card = 3 := by rw [Finset.card_erase_of_mem hx,hS]
  obtain ⟨y,z,w,hyz,hyw,hzw,he⟩ := Finset.card_eq_three.mp hs
  obtain ⟨hyx,hy⟩ := Finset.mem_erase.mp
    (show y ∈ S.erase x by rw [he]; simp)
  obtain ⟨hzx,hz⟩ := Finset.mem_erase.mp
    (show z ∈ S.erase x by rw [he]; simp)
  obtain ⟨hwx,hw⟩ := Finset.mem_erase.mp
    (show w ∈ S.erase x by rw [he]; simp)
  let A := (m y - m x) / (y-x)
  let B := m x - A*x
  have hx' : m x = A*x + B := by unfold B; ring
  have hy' : m y = A*y + B := by
    have hd := sub_ne_zero.mpr hyx
    unfold B A
    field_simp
    ring
  have line (i : K) (hi : i ∈ S) (hyi : y ≠ i) (hix : i ≠ x) :
      (u^2 + u*v + v^2)*A*(x+y+i) = 3*u*v*B := by
    have mm := hm x hx y hy i hi
    exact slope huv hyx.symm hyi hix hx' hy'
      (affine huv hyx.symm hx' hy' (mm (fun t => t))) (mm (fun t => t^3))
  have heq := (line z hz hyz hzx).trans (line w hw hyw hwx).symm
  have ha : A = 0 := by
    by_contra hn
    have h := mul_left_cancel₀ (mul_ne_zero (no_cube_phase huv) hn) heq
    exact hzw (add_left_cancel h)
  have hb : B = 0 := by
    have h := (line z hz hyz hzx).symm
    rw [ha,mul_zero,zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left
      (mul_ne_zero (mul_ne_zero (by decide : (3 : K) ≠ 0) hu) hv)
  rw [hx',ha,hb,zero_mul,zero_add]

end Fold

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
