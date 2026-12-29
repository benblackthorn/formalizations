module

public import RFT31CubeStatement
public import RFT31ShortMid
public import RFT31ShortGlue

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Diagonal

open CongruenceTorus.ShortRelation
open scoped Classical

variable {s : ℕ} {ρ x y : ℂ}

/-- There is no bound on the number of terms: at every descent before
order three the missing-prime condition is replaced by 3 dividing E. -/
theorem cube_group {ι : Type} (a : ι → ℤ) (s : ℕ) :
    ∀ (S : Finset ι) (z : ι → ℂ), (∀ j ∈ S, z j ^ (3 ^ (s+1)) = 1) →
      weighted S a z = 0 → grouped S a z 3 := by
  induction s with
  | zero =>
    intro S z hz hw
    exact one_class hz hw (by decide)
  | succ s ih =>
    intro S z hz hw
    let E := (3 : ℕ) ^ (s+1)
    have hp : 0 < E := pow_pos (by decide) _
    have hd : 3 ∣ E := dvd_pow_self _ (by omega : s+1 ≠ 0)
    have ha : ∀ i ∈ S, z i ^ (E * 3) = 1 := by
      intro i hi
      simpa only [E, pow_succ 3 (s+1)] using hz i hi
    apply gather E
    intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    let u := z j
    let T := piece S z E (u ^ E)
    have hu : u ≠ 0 := nonzero (Nat.mul_pos hp Nat.prime_three.pos) (ha j hj)
    have ht : (u ^ E) ^ 3 = 1 := by rw [← pow_mul]; exact ha j hj
    have hw' : weighted T a z = 0 :=
      mid_zero Nat.prime_three hp (Or.inl hd) ha hw ht
    have hy : ∀ i ∈ T, (z i / u) ^ E = 1 := by
      intro i hi
      have hr : z i ^ E = u ^ E := (Finset.mem_filter.mp hi).2
      rw [div_pow, hr, div_self (pow_ne_zero _ hu)]
    apply restore hu
    apply ih T (fun i => z i / u) hy
    rw [divide_weight, hw', zero_div]

theorem zero_sectors (e : Packet s) (h : value e = 0) (t : ℂ) :
    sector e t = 0 :=
  cube_group e.coeff s e.support e.phase e.roots h t

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Diagonal
