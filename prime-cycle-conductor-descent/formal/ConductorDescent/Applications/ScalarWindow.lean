module

public import ConductorDescent.Applications.ScalarMarks

/-!
# Scalar comparisons give certified windows

The endpoints of the ordered list bound all its scores.
The set of entries has the claimed size by injectivity, and
every match among its entries has been retained.
-/

public section

namespace ConductorDescent.Pentagon.Scalar

variable {p lo hi n : ℕ} {xs ws : List ℕ} {f : ℕ → ℕ}

private theorem bounds (h : steps p n xs (stamp f ws) = true)
    (hl : lo*base ≤ stamp f ws 0) (hu : stamp f ws (n-1) < hi*base) {i : ℕ} (hi' : i < n) :
    lo ≤ f (record ws i) ∧ f (record ws i) < hi := by
  have ha := hl.trans (monotone h (Nat.zero_le i) hi')
  have hb := Nat.lt_of_le_of_lt (monotone h (show i ≤ n-1 by omega) (by omega)) hu
  rw [← stamp_score f ws i]
  unfold base at ha hb ⊢
  omega

theorem window (ws : List ℕ) (h : check p f lo hi n ws xs = true) :
    Scan.Window (test p f) lo hi n xs := by
  simp only [check, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | ⟨⟨⟨⟨hu,hl⟩,hr⟩,ha⟩,hs⟩
  · exact ⟨∅,rfl,by simp,by simp⟩
  refine ⟨(Finset.range n).image (record ws),?_,?_,?_⟩
  · rw [Finset.card_image_of_injOn (distinct hs), Finset.card_range]
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have hh := bounds hs hl hr (Finset.mem_range.mp hi)
    exact ⟨⟨record_lt _ _,hh.2.trans_le hu⟩,hh⟩
  intro x hx y hy hm
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
  exact retained hs ha (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hm

theorem opposite {x y : ℕ} (hx : x < p) (hy : p ≤ y) (hf : f x = f y) :
    Scan.Match (test p f) x y := by
  refine ⟨?_,?_,hf,Or.inl trivial⟩ <;> simp [test, side, hx, Nat.not_lt.mpr hy]

end ConductorDescent.Pentagon.Scalar
