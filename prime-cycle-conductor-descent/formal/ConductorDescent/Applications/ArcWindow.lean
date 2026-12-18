module

public import ConductorDescent.Applications.ArcRetain
public import ConductorDescent.Applications.PentagonAudit

/-!
# Weighted windows of parity arrays

Use the sum of the rotation weights as the size of a window.
Distinct codes in the bank give the indicated weight, and
consecutive intervals have disjoint sets of codes.
-/

public section

namespace ConductorDescent.Pentagon.Parity

open OddCatalog Nineteen.SignedKeys


/-- A window of parity arrays counted with their rotation weights. -/
@[expose]
def Region (lo hi n : ℕ) (xs : List ℕ) :=
  Scan.Weighted (fun S => ∑ x ∈ S, mass x) test lo hi n xs

variable {lo mid hi n m : ℕ} {xs ys : List ℕ}

theorem Region.join (h : Region lo mid n xs) (g : Region mid hi m ys)
    (h₁ : lo ≤ mid) (h₂ : mid ≤ hi) : Region lo hi (n+m) (xs ++ ys) :=
  Scan.Weighted.combine (fun _ _ hd => Finset.sum_union hd) h g h₁ h₂

theorem Region.complete (h : Region lo hi 17840040 xs) : Survives xs := by
  obtain ⟨S,hs,hS,hM⟩ := h
  exact retained S (fun x hx => (hS x hx).1) hs hM

theorem region_of_bank {r f g : ℕ → ℕ} {w b d : ℕ} {is : List ℕ}
    (h : Scan.Sorted r f g 150 48 w (Scan.trace r 150 xs is) b d)
    (hv : ∀ i < w, Scan.Entry test lo hi r f g r 150 48 d i 150)
    (hz : ∑ i ∈ Finset.range w, mass (value r 150 i) = n) : Region lo hi n xs := by
  apply Scan.weighted_of_bank (μ := fun S => ∑ x ∈ S, mass x) h hv
  rw [Finset.sum_image (Scan.distinct h hv)]
  exact hz

end ConductorDescent.Pentagon.Parity
