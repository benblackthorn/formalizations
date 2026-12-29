module

public import RFT31ShortMid
public import RFT31ShortGlue

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.ShortRelation

open scoped Classical

variable {ι : Type} {s : Finset ι} {a : ι → ℤ} {z : ι → ℂ} {N M p e : ℕ}

theorem grouped_at_order (N : ℕ) (a : ι → ℤ) (M : ℕ) :
    ∀ (s : Finset ι) (z : ι → ℂ), 0 < N → captures s M →
    (∀ i ∈ s, z i ^ N = 1) → weighted s a z = 0 → grouped s a z M := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro s z hn hs hz hw
    by_cases hd : N ∣ M
    · exact one_class hz hw hd
    obtain ⟨q, E, hq, hN, hpos, hlt, hcase⟩ := smaller_factor hn hs hd
    have hz' : ∀ i ∈ s, z i ^ (E * q) = 1 := by rwa [← hN]
    apply gather E
    intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    let u := z j
    let s' := piece s z E (u ^ E)
    have hu : u ≠ 0 := nonzero hn (hz j hj)
    have ht : (u ^ E) ^ q = 1 := by rw [← pow_mul]; exact hz' j hj
    have hw' : weighted s' a z = 0 := mid_zero hq hpos hcase hz' hw ht
    have hcap : captures s' M := by
      intro p hp hle
      exact hs p hp (hle.trans (Finset.card_filter_le _ _))
    have hy : ∀ i ∈ s', (z i / u) ^ E = 1 := by
      intro i hi
      have hr : z i ^ E = u ^ E := (Finset.mem_filter.mp hi).2
      rw [div_pow, hr, div_self (pow_ne_zero _ hu)]
    apply restore hu
    apply ih E hlt s' (fun i => z i / u) hpos hcap hy
    rw [divide_weight, hw', zero_div]

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.ShortRelation
