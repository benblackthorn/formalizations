module

public import Cyc22EraseSwitch

public section

/- Literal subFourier uses positive frequency row j, time column i.
   The ambient vector is zero on the discarded columns. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving
open scoped BigOperators Classical

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

theorem block_entry (q : ℂ) (J U : Finset G) (j : ↥J) (i : ↥U) :
    subFourier q J U j i = phase q j.val i.val := rfl

theorem block_read (q : ℂ) (J U : Finset G) (v : G → ℂ)
    (off : ∀ i, i ∉ U → v i = 0) (j : ↥J) :
    (subFourier q J U).mulVec (fun i => v i.val) j = fwd q v j.val := by
  change (∑ i : ↥U, subFourier q J U j i * v i.val) =
    ∑ i : G, phase q j.val i * v i
  have outside : (∑ i ∈ Uᶜ, phase q j.val i * v i) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [off i (Finset.mem_compl.mp hi),mul_zero]
  rw [split_sum U (fun i => phase q j.val i * v i),outside,add_zero]
  refine Finset.sum_bij (fun (i : ↥U) _ => i.val) ?_ ?_ ?_ ?_
  · intro i _
    exact i.property
  · intro i _ l _ e
    exact Subtype.ext e
  · intro i hi
    exact ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩
  · intro i _
    rw [block_entry]

end Cyc22.LengthInterface.Erasure.Moving
end
