module

public import Cyc22RadialSolve

public section

/- Solve at the actual incident labels. The recovered row is the
   selected j, with nonzero factor u_j = −(Fh)_{−j}/22. -/
namespace Cyc22.LengthInterface.Boundary.Flux

variable {q : ℂ} {A V : Finset G} {h w : Vec}

theorem direction_at (hq : IsPrimitiveRoot q 22) (live : Live q A V)
    (s : Lines q A V h w) {j : G} (hj : j ∈ freqZeros V) :
    ∃ a : Vec, Direction q A V h a ∧ wave q a j = -(weightLine q h j)⁻¹ := by
  have t : Live q (freqZeros V) Aᶜ := (turn_iff hq (A,V)).mp live
  have u := units hq s
  let f : Vec := fun i => if i ∈ A then (h i)⁻¹ else 0
  let b : Vec := fun k => if k ∈ freqZeros V then -(weightLine q h k)⁻¹ - wave q f k else 0
  obtain ⟨y,onC,rest⟩ := interpolate hq t hj b
  let a : Vec := fun i => f i + y i
  have ha : ∀ i ∈ A, h i * a i = 1 := by
    intro i hi
    have off : i ∉ Aᶜ := fun hc => (Finset.mem_compl.mp hc) hi
    unfold a f
    rw [ite_eq_left hi,onC i off,add_zero,mul_inv_cancel₀ (u.1 i hi)]
  have eq : Direction q A V h a := by
    apply recover hq live s hj ha
    intro k hk
    have mem := (Finset.mem_erase.mp hk).2
    have row : wave q a k = -(weightLine q h k)⁻¹ := by
      unfold a
      rw [wave_add,rest k hk]
      unfold b
      rw [ite_eq_left mem,add_comm,sub_add_cancel]
    rw [row,mul_neg,mul_inv_cancel₀ (u.2.1 k mem)]
  refine ⟨a,eq,?_⟩
  apply mul_left_cancel₀ (u.2.1 j hj)
  rw [eq.2 j hj,mul_neg,mul_inv_cancel₀ (u.2.1 j hj)]

theorem direction (hq : IsPrimitiveRoot q 22) (live : Live q A V)
    (s : Lines q A V h w) : ∃ a : Vec, Direction q A V h a := by
  have t : Live q (freqZeros V) Aᶜ := (turn_iff hq (A,V)).mp live
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (freqZeros V).card by rw [t.1]; decide)
  obtain ⟨a,d,_⟩ := direction_at hq live s hj
  exact ⟨a,d⟩

end Cyc22.LengthInterface.Boundary.Flux
