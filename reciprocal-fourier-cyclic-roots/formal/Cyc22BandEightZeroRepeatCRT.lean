module

public import Cyc22SquareFullCounts

public import Cyc22BandEightConstantRank

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators Classical
open Legendre.Kary.Signed.Laurent.FourierNewton
open AdjFold.Twelve
local notation "keyResidue" => AdjFold.Twelve.residue
open AdjFold.Twelve.DoubleIndex (fork)

noncomputable section

namespace BandEight.ZeroRepeat

/-- Pull back the actual site coefficient on one parity; zeros are outside its keys. -/
@[expose] def layerPull {U : Shore} (w : ↥U → ℂ) (e : Fin 2) (x : K) : ℂ :=
  if h : x ∈ keys U e then w ⟨site e x, mem_keys.mp h⟩ else 0

private theorem layer_out {U : Shore} (w : ↥U → ℂ) (e : Fin 2) {x : K}
    (h : x ∉ keys U e) : layerPull w e x = 0 := by
  rw [layerPull, dite_eq_right h]

private theorem layer_at {U : Shore} (w : ↥U → ℂ) (i : ↥U) (e : Fin 2)
    (h : parity i.val = e) : layerPull w e (keyResidue i.val) = w i := by
  have k : keyResidue i.val ∈ keys U e := h ▸ key_read i
  rw [layerPull, dite_eq_left k]
  congr 1
  apply Subtype.ext
  change site e (keyResidue i.val) = i.val
  rw [← h, site_of_coord]

private theorem pull_exact {U : Shore} (w : ↥U → ℂ) (a : Fin 2) (i : ↥U) :
    ConstantFourier.pick a (layerPull w a) (layerPull w (opp a)) i.val = w i := by
  rcases fork (parity i.val) a with same | other
  · rw [ConstantFourier.pick, ite_eq_left same]
    exact layer_at w i a same
  · have different : parity i.val ≠ a := fun h => opp_ne a (other.symm.trans h)
    rw [ConstantFourier.pick, ite_eq_right different]
    exact layer_at w i (opp a) other

private theorem factor_wave (q : C22ProjectiveRoot) (f : K → ℂ)
    (t : ℂ) (v : K) :
    (∑ x : K, f x * (t * phase q (x*v))) = t * signal q f v := by
  rw [signal, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ac_rfl

private theorem scale_wave (q : C22ProjectiveRoot) (f : K → ℂ)
    (t : ℂ) (v : K) :
    signal q (fun x => t * f x) v = t * signal q f v := by
  simp only [signal, mul_assoc, Finset.mul_sum]

/-- Normalize one actual physical column of the original left kernel. -/
theorem projected_at (q : C22ProjectiveRoot) {U V : Shore} (w : ↥U → ℂ) (a : Fin 2)
    (kernel : ∀ j : ↥V, (∑ i : ↥U, w i * c22OrderedFourierMinor q U V i j) = 0)
    (j : ↥V) :
    signal q (layerPull w a) (keyResidue j.val) +
      bit (parity j.val) * signal q (layerPull w (opp a)) (keyResidue j.val) = 0 := by
  let F : Fin 2 → K → ℂ := fun e x =>
    sign e (parity j.val) * phase q (x * keyResidue j.val)
  have e : (∑ i : ↥U,
      ConstantFourier.pick a (layerPull w a) (layerPull w (opp a)) i.val *
        F (parity i.val) (keyResidue i.val)) = 0 := by
    simpa only [pull_exact, F, entry] using kernel j
  rw [ConstantFourier.gather (@layer_out U w a) (@layer_out U w (opp a)) F] at e
  dsimp only [F] at e
  rw [factor_wave, factor_wave, sign_opp, mul_assoc, ← mul_add] at e
  exact (mul_eq_zero.mp e).resolve_left (sign_ne a (parity j.val))

private theorem signed_wave_data (q : C22ProjectiveRoot) {U V : Shore}
    (w : ↥U → ℂ) (a beta : Fin 2)
    (kernel : ∀ j : ↥V, (∑ i : ↥U, w i * c22OrderedFourierMinor q U V i j) = 0) :
    ∃ R S : K → ℂ,
      (∀ x, x ∉ keys U a → R x = 0) ∧
      (∀ x, x ∉ keys U (opp a) → S x = 0) ∧
      (∀ v ∈ keys V beta, signal q R v + signal q S v = 0) ∧
      (∀ v ∈ keys V (opp beta), signal q R v - signal q S v = 0) ∧
      ((∃ i, w i ≠ 0) → ∃ x, R x ≠ 0 ∨ S x ≠ 0) := by
  let R := layerPull w a
  let S := fun x => bit beta * layerPull w (opp a) x
  refine ⟨R, S, @layer_out U w a, ?_, ?_, ?_, ?_⟩
  · intro x h
    simp [S, layer_out w (opp a) h]
  · intro v hv
    let j : ↥V := ⟨site beta v, mem_keys.mp hv⟩
    have e := projected_at q w a kernel j
    change signal q (layerPull w a) (keyResidue (site beta v)) +
      bit (parity (site beta v)) *
        signal q (layerPull w (opp a)) (keyResidue (site beta v)) = 0 at e
    rw [residue_site, parity_site] at e
    change signal q (layerPull w a) v +
      signal q (fun x => bit beta * layerPull w (opp a) x) v = 0
    rw [scale_wave]
    exact e
  · intro v hv
    let j : ↥V := ⟨site (opp beta) v, mem_keys.mp hv⟩
    have e := projected_at q w a kernel j
    change signal q (layerPull w a) (keyResidue (site (opp beta) v)) +
      bit (parity (site (opp beta) v)) *
        signal q (layerPull w (opp a)) (keyResidue (site (opp beta) v)) = 0 at e
    rw [residue_site, parity_site, ConstantFourier.opposite_bit, neg_mul, ← sub_eq_add_neg] at e
    change signal q (layerPull w a) v -
      signal q (fun x => bit beta * layerPull w (opp a) x) v = 0
    rw [scale_wave]
    exact e
  · rintro ⟨i, hi⟩
    refine ⟨keyResidue i.val, ?_⟩
    rcases fork (parity i.val) a with same | other
    · exact Or.inl (by rw [show R (keyResidue i.val) = w i from layer_at w i a same]; exact hi)
    · refine Or.inr (mul_ne_zero ?_ ?_)
      · exact pow_ne_zero beta.val (neg_ne_zero.mpr one_ne_zero : (-1 : ℂ) ≠ 0)
      · rwa [layer_at w i (opp a) other]

/-- A nonzero physical kernel has a nonzero entry on one of its two parity layers. -/
theorem positive_signed_wave (q : C22ProjectiveRoot) {U V : Shore}
    (positive : (U,V) ∈ positiveSites q 8 8) (a beta : Fin 2) :
    ∃ R S : K → ℂ,
      (∀ x, x ∉ keys U a → R x = 0) ∧
      (∀ x, x ∉ keys U (opp a) → S x = 0) ∧
      (∀ v ∈ keys V beta, signal q R v + signal q S v = 0) ∧
      (∀ v ∈ keys V (opp beta), signal q R v - signal q S v = 0) ∧
      (∃ x, R x ≠ 0 ∨ S x ≠ 0) := by
  rw [positiveSites, Finset.mem_filter, loss_sites] at positive
  have h := positive.2.2
  change 0 < (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ) at h
  have hd : (c22OrderedFourierMinor q U V).rank < Fintype.card ↥U := by
    rw [Fintype.card_coe]
    omega
  obtain ⟨w, nw, hw⟩ := (row_criterion (c22OrderedFourierMinor q U V)).mp hd
  obtain ⟨R, S, hr, hs, hc, hn, nz⟩ := signed_wave_data q w a beta hw
  exact ⟨R, S, hr, hs, hc, hn, nz nw⟩

end BandEight.ZeroRepeat

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
