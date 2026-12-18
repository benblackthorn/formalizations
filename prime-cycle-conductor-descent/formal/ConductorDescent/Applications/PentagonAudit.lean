module

public import ConductorDescent.Applications.PentagonWindow
public import ConductorDescent.Applications.PentagonTrace

/-!
# From a tested bank to a window

Once the row columns have been identified with admissible
codes and the key columns with their two projections, the
strict comparison proves both the size and the retention
claim of a window.
-/

public section

namespace ConductorDescent.Pentagon.Scan

open OddCatalog Nineteen.SignedKeys


variable {r f g out : ℕ → ℕ} {k n w b d i size : ℕ} {xs is : List ℕ}

private theorem expanded (r f g : ℕ → ℕ) (k n : ℕ) (hi : i < width) :
    stamp r f g k n i = value r k i + (if (gt f g n).testBit i then 2^k else 0) +
      2^(k+1) * min (value f n i) (value g n i) := by
  have hh (a : ℕ) : tag r f g k n (k+1+a) = canon f g n a := by
    rw [tag, ite_eq_right (by omega), beq_eq_false_iff_ne.mpr (by omega), Nat.add_sub_cancel_left]
    rfl
  have hb (a : ℕ) (ha : a < k) : tag r f g k n a = r a := ite_eq_left ha
  have he : tag r f g k n k = gt f g n := by simp [tag]
  rw [← minimum hi, stamp, value, rank_split, rank]
  simp only [hh, he]
  exact congrArg (fun u => u + _ + _) (rank_congr (fun a ha => by rw [hb a ha]))

/-- Identifying a candidate and its comparisons on a single row of the bank. -/
structure Entry (T : Test) (lo hi : ℕ) (r f g out : ℕ → ℕ) (k n d i size : ℕ) : Prop where
  admits : T.admits (value r k i)
  lower : lo ≤ T.zone (value r k i)
  upper : T.zone (value r k i) < hi
  left : value f n i = T.left (value r k i)
  right : value g n i = T.right (value r k i)
  active : T.active (value r k i) → d.testBit i = true
  emit : T.emit (value r k i) = value out size i

variable {T : Test} {lo hi : ℕ}

theorem distinct (h : Sorted r f g k n w (trace out size xs is) b d)
    (hv : ∀ i < w, Entry T lo hi r f g out k n d i size) :
    Set.InjOn (value r k) ↑(Finset.range w) := by
  intro i hi j hj he
  have ih := Finset.mem_range.mp hi
  have jh := Finset.mem_range.mp hj
  have hi' := ih.trans_le h.size
  have hj' := jh.trans_le h.size
  have hf := (hv i ih).left
  have hg := (hv i ih).right
  rw [he, ← (hv j jh).left] at hf
  rw [he, ← (hv j jh).right] at hg
  have hs : (gt f g n).testBit i = (gt f g n).testBit j := by
    apply Bool.eq_iff_iff.mpr
    rw [polarity hi', polarity hj', hf, hg]
  apply h.injective ih jh
  rw [expanded _ _ _ _ _ hi', expanded _ _ _ _ _ hj', he, hs, hf, hg]

theorem weighted_of_bank {μ : Finset ℕ → ℕ} {z : ℕ}
    (h : Sorted r f g k n w (trace out size xs is) b d)
    (hv : ∀ i < w, Entry T lo hi r f g out k n d i size)
    (hz : μ ((Finset.range w).image (value r k)) = z) : Weighted μ T lo hi z xs := by
  refine ⟨_, hz, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have ht := hv i (Finset.mem_range.mp hi)
    exact ⟨ht.admits, ht.lower, ht.upper⟩
  intro x hx y hy hp
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  rw [Finset.mem_range] at hi hj
  have ht := hv i hi
  have hu := hv j hj
  rw [ht.emit]
  refine in_report h hi hj ?_ ?_ (hp.active.imp ht.active hu.active)
  · rw [ht.left, hu.right, hp.left]
  rw [ht.right, hu.left, hp.right]

theorem window_of_bank (h : Sorted r f g k n w (trace out size xs is) b d)
    (hv : ∀ i < w, Entry T lo hi r f g out k n d i size) : Window T lo hi w xs :=
  weighted_of_bank (μ := Finset.card) h hv (by
    rw [Finset.card_image_of_injOn (distinct h hv), Finset.card_range])

end ConductorDescent.Pentagon.Scan
