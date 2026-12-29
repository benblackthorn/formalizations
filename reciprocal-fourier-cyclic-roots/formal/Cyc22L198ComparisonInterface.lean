module

public import Cyc22L198RowsInterface

public section

namespace RF.CyclicRootRoles.At22.CompareAtlas
open scoped BigOperators Classical
open Cyc22.LengthInterface.Nonresonant (V origin atlas)
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Deletion
  (equation relations)
noncomputable section

theorem into_literal (w : Weight) (total : balanced w) :
    ∃ f : atlas zeta w →ₐ[ℂ] Fibre w,
      (∀ m : Mark, f (raw w (.inl m)) = value (fun i => literal w (.inl i)) m) ∧
      (∀ m : Mark, f (raw w (.inr m)) = weightBy w (fun j => literal w (.inr j)) m) := by
  let x : G → Fibre w := fun i => literal w (.inl i)
  let y : Mark → Fibre w := fun j => literal w (.inr j)
  let z := Sum.elim (value x) (weightBy w y)
  obtain ⟨anchor, prod, grad⟩ := literal_rows w
  have hprod := weighted_product w x y prod
  have allRows := complete w total x (weightBy w y) anchor hprod grad
  have cut : ∀ p ∈ Set.range (equation (V zeta) origin w), MvPolynomial.aeval z p = 0 := by
    apply (atlas_rows w z).mpr
    refine ⟨?_, hprod, off_value x, (gradient_iff _).mp allRows⟩
    change value x (.inl 0) = 1
    rw [time_value]
    exact anchor
  obtain ⟨f, hf⟩ := extend_slot _ z cut
  exact ⟨f, fun m => hf (.inl m), fun m => hf (.inr m)⟩

theorem into_atlas (w : Weight) (nz : ∀ m, w m ≠ 0) :
    ∃ g : Fibre w →ₐ[ℂ] atlas zeta w,
      (∀ i : G, g (literal w (.inl i)) = raw w (.inl (.inl i))) ∧
      (∀ m : Mark, g (literal w (.inr m)) = unweight w (fun j => raw w (.inr j)) m) := by
  let u : Mark → atlas zeta w := fun m => raw w (.inl m)
  let d : Mark → atlas zeta w := fun m => raw w (.inr m)
  let x : G → atlas zeta w := fun i => u (.inl i)
  let z := Sum.elim x (unweight w d)
  obtain ⟨anchor, prod, linear, dual⟩ := raw_rows w
  have restore : ∀ m, value x m = u m := recover u linear
  have cancel : weightBy w (unweight w d) = d := funext (cancel_weight w nz d)
  have cut : ∀ p ∈ chartRows w, MvPolynomial.aeval z p = 0 := by
    apply (chart_rows w z).mpr
    refine ⟨anchor, ?_, ?_⟩
    · intro m
      change value x m * unweight w d m = 1
      rw [restore]
      exact inverse_product w nz u d prod m
    · intro i _
      change gradient (weightBy w (unweight w d)) i = 0
      rw [cancel]
      exact (gradient_iff d).mpr dual i
  obtain ⟨g, hg⟩ := extend_slot _ z cut
  exact ⟨g, fun i => hg (.inl i), fun m => hg (.inr m)⟩

theorem identify (w : Weight) (total : balanced w) (nz : ∀ m, w m ≠ 0) :
    Nonempty (atlas zeta w ≃ₐ[ℂ] Fibre w) := by
  obtain ⟨f, fu, fd⟩ := into_literal w total
  obtain ⟨g, gx, gy⟩ := into_atlas w nz
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_⟩
  · apply on_slots (criticalIdeal w)
    intro j
    change f (g (literal w j)) = literal w j
    cases j with
    | inl i => rw [gx, fu, time_value]
    | inr m =>
      rw [gy, unweight, map_mul, f.commutes, fd]
      exact cancel_inverse w nz (fun n => literal w (.inr n)) m
  · apply on_slots (relations (V zeta) origin w)
    intro j
    change g (f (raw w j)) = raw w j
    cases j with
    | inl m =>
      rw [fu]
      simp only [value, map_sum, map_mul, g.commutes, gx]
      exact recover (fun l => raw w (.inl l)) (raw_rows w).2.2.1 m
    | inr m =>
      rw [fd, weightBy, map_mul, g.commutes, gy]
      exact cancel_weight w nz (fun n => raw w (.inr n)) m

end
end RF.CyclicRootRoles.At22.CompareAtlas
