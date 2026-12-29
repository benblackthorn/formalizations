module

public import RFT41OrdinaryAlternating

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module
open scoped Classical

universe u

variable {A : Type u} [TopologicalSpace A] (s t : Set A)

theorem binary_union (m : Connection s t) (hs : Tame s) (ht : Tame t)
    (hi : Tame (s ∩ t : Set A)) :
    Tame (s ∪ t : Set A) ∧
      ordChi (s ∪ t : Set A) = ordChi s + ordChi t - ordChi (s ∩ t : Set A) := by
  obtain ⟨a, ha⟩ := hs.2
  obtain ⟨b, hb⟩ := ht.2
  obtain ⟨c, hc⟩ := hi.2
  let N := a + b + c
  have hm : ∀ q, N + 1 ≤ q → Subsingleton (groupQ (s ∪ t : Set A) q) := by
    rintro (_ | q) hq
    · omega
    dsimp [N] at hq
    have hz := betti_union s t m hs ht hi (q + 1)
    rw [betti_zero s (q + 1) (ha (q + 1) (by omega)),
      betti_zero t (q + 1) (hb (q + 1) (by omega)),
      betti_zero (s ∩ t : Set A) (q + 1) (hc (q + 1) (by omega)),
      incoming_zero s t (q + 1) (hc (q + 1) (by omega)),
      incoming_zero s t q (hc q (by omega))] at hz
    let := finite_union_homology s t m hs ht hi (q + 1)
    apply (Module.finrank_zero_iff (R := ℚ)).mp
    change (finrank ℚ (groupQ (s ∪ t : Set A) (q + 1)) : ℤ) = _ at hz
    omega
  refine ⟨⟨finite_union_homology s t m hs ht hi, N + 1, hm⟩, ?_⟩
  rw [chi_sum _ (N + 1) hm, chi_sum s (N + 1) (fun q h => ha q (by unfold N at h; omega)),
    chi_sum t (N + 1) (fun q h => hb q (by unfold N at h; omega)),
    chi_sum _ (N + 1) (fun q h => hc q (by unfold N at h; omega))]
  have hq : ∀ q, (-1 : ℤ) ^ q * betti (s ∪ t : Set A) q =
      ((-1 : ℤ) ^ q * betti s q + (-1 : ℤ) ^ q * betti t q -
        (-1 : ℤ) ^ q * betti (s ∩ t : Set A) q) +
      (-1 : ℤ) ^ q * (incoming s t (q + 1) + incoming s t q) := by
    intro q
    rw [betti_union s t m hs ht hi q]
    ring
  simp_rw [hq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    shifted_alternation, incoming_zero s t N (hc N (by unfold N; omega)),
    show incoming s t 0 = 0 from rfl]
  ring

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
