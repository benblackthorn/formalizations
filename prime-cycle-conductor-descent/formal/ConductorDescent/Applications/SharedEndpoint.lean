module

public import ConductorDescent.Applications.ChainBins
import ConductorDescent.Applications.ChainEnergy
import ConductorDescent.Applications.TimeRecovery
import ConductorDescent.Applications.TwoBlockProducts
import ConductorDescent.Boundary.Roots

/-!
# Merged products with a shared endpoint

Consider the two directed pairs of labels u to v and v to w.
If these are the whole ratio bin, the outer blocks have equal
sizes and equal autocorrelations, with the original complex
coefficients retained.
-/

public section

namespace ConductorDescent

variable {A B : CyclicTime 29 → ℂ} {a L : ℕ} {z u v w : ℂ}

theorem chain_data (hp : (A, B) ∈ normalizedPairs (5 ^ (a + 1)) (CyclicTime 29))
    (hl : 5 ∣ L) (hz : z ≠ 1) (ha : blockBin A L z = {(u, v), (v, w)})
    (hb : blockBin B L z = ∅) :
    (u, v) ≠ (v, w) ∧ BlockSize (physicalBlock A L u) ∧
      BlockSize (physicalBlock A L v) ∧ BlockSize (physicalBlock A L w) := by
  have hs := split_of_normalized (r := 6) (by simp [CyclicTime, ZMod.card]) hp
  have hm : (u, v) ∈ blockBin A L z := by rw [ha]; exact Finset.mem_insert_self _ _
  have hn : (v, w) ∈ blockBin A L z := by rw [ha]; simp
  refine ⟨?_, (block_sizes hs.1 hs.2.2.1 hl hz hm).1, block_sizes hs.1 hs.2.2.1 hl hz hn⟩
  intro he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  have he := two_block_products hs hl hz
  simp only [ha, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), hb,
    Finset.card_singleton, Finset.card_empty] at he
  omega

/-- The shared-endpoint filter for a bin on the first row alone.
Exchange the two rows to apply the same result on the second. -/
theorem shared_endpoint (hp : (A, B) ∈ normalizedPairs (5 ^ (a + 1)) (CyclicTime 29))
    (hl : 5 ∣ L) (hz : z ≠ 1) (ha : blockBin A L z = {(u, v), (v, w)})
    (hb : blockBin B L z = ∅) :
    (physicalBlock A L u).card = (physicalBlock A L w).card ∧
    (u = 1 ↔ w = 1) ∧ ∀ t, edgeLag A L (u, u) t = edgeLag A L (w, w) t := by
  obtain ⟨hd, _, hv, _⟩ := chain_data hp hl hz ha hb
  have hω := Boundary.root_primitive 29 (by decide)
  have hc := edge_cancellation hp.1 hl hz hd ha hb
  obtain ⟨hsize, hmark⟩ := outer_sizes hω hp.1.1 hp.2.1 hl hv hc
  refine ⟨hsize, hmark, recover_block hω ?_⟩
  intro j
  by_cases hj : j = 0
  · subst j
    rw [principal_block _ _ hp.1.1 hp.2.1 hl, principal_block _ _ hp.1.1 hp.2.1 hl]
    simp only [hmark]
  exact outer_energy hω hp.1.1 hv hc j hj

end ConductorDescent
