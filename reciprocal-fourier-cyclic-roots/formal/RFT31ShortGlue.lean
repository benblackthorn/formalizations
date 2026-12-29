module

public import RFT31ShortStatement
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.ShortRelation

open scoped Classical

variable {ι : Type} {s : Finset ι} {a : ι → ℤ} {z : ι → ℂ} {N M p e : ℕ}

theorem gather (e : ℕ)
    (h : ∀ t ∈ s.image (fun i => z i ^ e), grouped (piece s z e t) a z M) :
    grouped s a z M := by
  intro c
  have hm : ∀ i ∈ s, z i ^ e ∈ s.image (fun j => z j ^ e) :=
    fun _ hi => Finset.mem_image_of_mem _ hi
  unfold weighted piece
  rw [Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_eq_zero ?_
  intro t ht
  rw [← Finset.sum_filter]
  exact h t ht c

theorem divide_weight (s : Finset ι) (a : ι → ℤ) (z : ι → ℂ) (u : ℂ) :
    weighted s a (fun i => z i / u) = weighted s a z / u := by
  unfold weighted
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl (fun _ _ => (mul_div_assoc _ _ _).symm)

theorem restore {u : ℂ} (hu : u ≠ 0) (h : grouped s a (fun i => z i / u) M) :
    grouped s a z M := by
  intro c
  have he : piece s (fun i => z i / u) M (c / u ^ M) = piece s z M c := by
    apply Finset.filter_congr
    intro i _
    rw [div_pow]
    constructor
    · intro he
      have hd := congrArg (fun w : ℂ => w * u ^ M) he
      simpa only [div_mul_cancel₀ _ (pow_ne_zero M hu)] using hd
    · intro he
      rw [he]
  have hz := h (c / u ^ M)
  rw [he, divide_weight] at hz
  exact (div_eq_zero_iff.mp hz).resolve_right hu

theorem one_class (hz : ∀ i ∈ s, z i ^ N = 1) (hw : weighted s a z = 0)
    (hd : N ∣ M) : grouped s a z M := by
  obtain ⟨r, rfl⟩ := hd
  intro c
  have he (i : ι) (hi : i ∈ s) : z i ^ (N * r) = 1 := by
    rw [pow_mul, hz i hi, one_pow]
  have hf : piece s z (N * r) c = s.filter (fun _ => (1 : ℂ) = c) := by
    apply Finset.filter_congr
    intro i hi
    rw [he i hi]
  rw [hf, Finset.filter_const]
  split
  · exact hw
  · simp [weighted]

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.ShortRelation
