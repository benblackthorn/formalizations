module

public import ConductorDescent.Applications.TripleFrame
import ConductorDescent.Applications.RefinementSmall
import ConductorDescent.Applications.RowDilation
import ConductorDescent.Applications.RatioOrder

/-!
# Common-step triples force four distinct residues

The centred lift has radius two and agrees on all differences.
At exact conductor twenty-five it is active. The small-height
obstruction therefore supplies four distinct values modulo
four in one row.
-/

public section

namespace ConductorDescent.Triples

open Motion

/-- Centred lift of a residue. -/
def centre (x : ZMod 5) : ℤ := Dilation.center 5 x.val

variable {ξ : ℂ} {u v : ResidueWord} {A B : CyclicTime 29 → ℂ} {k c : ZMod 5}

private theorem respects (h : Inside (affineDigits k c u) 1) (hm : ModularRow u) :
    RespectsDifferences (fun x => centre (k * x)) u := by
  obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hm.zero_mem
  have hc := h z
  rw [affineDigits, hz, mul_zero, zero_add] at hc
  intro x y
  change centre (k * (u x - u y)) = _
  rw [mul_sub]
  exact (by decide : ∀ c a b : ZMod 5, Arc 1 c → Arc 1 (a + c) → Arc 1 (b + c) →
    centre (a - b) = centre a - centre b) _ _ _ hc (h x) (h y)

private theorem active (hξ : IsPrimitiveRoot ξ 25) (hc : rowConductor A = 25)
    (hu : IsResidueWord ξ A u) (hk : k ≠ 0) : Active ((fun x => centre (k * x)) ∘ u) := by
  by_contra hn
  unfold Active at hn
  push Not at hn
  obtain ⟨e, he⟩ := hu
  have hw : IsRow 5 A := by
    intro i
    have hz : u i = 0 := (by decide : ∀ k d : ZMod 5, k ≠ 0 →
      (5 : ℤ) ∣ centre (k * d) → d = 0) _ _ hk (hn i)
    have hd : 5 ∣ (e i).val := (ZMod.natCast_eq_zero_iff _ _).mp ((he i).2.symm.trans hz)
    obtain ⟨n, he'⟩ := hd
    change A i ^ 5 = 1
    rw [(he i).1, he', ← pow_mul, Nat.mul_comm 5 n, Nat.mul_assoc]
    exact (hξ.pow_eq_one_iff_dvd _).mpr (dvd_mul_left _ _)
  have hd := conductor_dvd_alphabet hw
  rw [hc] at hd
  exact (by decide : ¬25 ∣ (5 : ℕ)) hd

private theorem width {g : ZMod 5 → ℤ} (h : Refinement.Full (g ∘ u)) : 4 ≤ wordWidth u := by
  choose z hz using h
  let f : Fin 4 → ↥(occupiedResidues u) := fun i =>
    ⟨u (z i), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hi : Function.Injective f := by
    intro i j he
    have ht : u (z i) = u (z j) := congrArg Subtype.val he
    have hh := congrArg (fun d => g d % 4) ht
    change (g ∘ u) (z i) % 4 = (g ∘ u) (z j) % 4 at hh
    rw [hz, hz] at hh
    exact Fin.ext (by exact_mod_cast hh)
  simpa only [Fintype.card_fin, Fintype.card_coe, wordWidth] using Fintype.card_le_of_injective f hi

theorem Common.wide (h : Common u v) (hξ : IsPrimitiveRoot ξ 25)
    (hp : (A, B) ∈ normalizedPairs 25 (CyclicTime 29)) (hc : rowConductor A = 25)
    (hu : IsResidueWord ξ A u) (hv : IsResidueWord ξ B v) :
    4 ≤ wordWidth u ∨ 4 ≤ wordWidth v := by
  obtain ⟨k, c, e, hk, hx, hy⟩ := h
  have hl := (lift_tests hξ hp hu hv).1
  have hg : centre (k * 0) = 0 := by rw [mul_zero]; decide
  have hf := frame hξ hp hu hv (g := fun x => centre (k * x)) hg
    (respects hx hl.1) (respects hy hl.2.1)
  have hb : ∀ x : ZMod 5, |centre x| ≤ (2 : ℕ) := by decide
  exact (Refinement.full_of_small (a := 2) hf ⟨fun i => hb _, fun i => hb _⟩
    (active hξ hc hu hk)).imp width width

end ConductorDescent.Triples
