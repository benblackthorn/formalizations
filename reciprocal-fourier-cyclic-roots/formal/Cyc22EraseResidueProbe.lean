module

public import Cyc22EraseSlopeFree
public import Cyc22ErasePatchGenerators

public section

/- The divided row vanishes on After, not merely on its
   residue field. Passing to the actual special quotient
   therefore supplies every derivative test including this row. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
open scoped BigOperators Classical
open scoped Classical Pointwise

namespace Residue

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}
variable {c : Choice q k h w} {p : special c →ₐ[ℂ] ℂ}

theorem clear_on_after (c : Choice q k h w) (m : Marks q k h w) :
    intoAfter c (clearedRow c) = 0 := by
  apply regular c
  have e := congrArg (intoAfter c) (fixed_rows c m)
  simp only [map_add,map_mul,map_sum,killed c,mul_zero,Finset.sum_const_zero,
    zero_add] at e
  exact e

theorem cut_on_special (c : Choice q k h w) (m : Marks q k h w)
    (j : Tag) : project c (trimmed c j) = 0 := by
  have e : intoAfter c (trimmed c j) = 0 := by
    rcases j with _ | (i | (j | i))
    · exact clear_on_after c m
    · by_cases hl : i = c.L
      · rw [trimmed,ite_eq_left hl,killed]
      · by_cases hi : i = c.I
        · rw [trimmed,ite_eq_right hl,ite_eq_left hi,killed]
        · rw [trimmed,ite_eq_right hl,ite_eq_right hi,killed]
    · exact killed c (.freq j)
    · exact killed c (.annihilate i)
  change specialize (base c) (intoAfter c (trimmed c j)) = 0
  rw [e,map_zero]

theorem at_slot (u : Site c p) (i : Slot) : p (project c (varAt i)) = pt q h w (varAt i) := by
  rw [pt_slot q h w]
  cases i with
  | base =>
    change p (specialize (base c) (base c)) = 0
    rw [parameter_zero,map_zero]
  | radial => exact u.markR
  | time i => exact u.markX i
  | first i => exact u.markD i
  | second j => exact u.markU j

theorem at_point (u : Site c p) (f : Poly) : p (project c f) = pt q h w f := by
  induction f using MvPolynomial.induction_on with
  | C b =>
    change p (project c (scalar b)) = pt q h w (scalar b)
    rw [scalar,(project c).commutes,p.commutes,(pt q h w).commutes]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | mul_X x j hx =>
    change p (project c (x*varAt j)) = pt q h w (x*varAt j)
    rw [map_mul,map_mul,map_mul,hx,at_slot u]

theorem unique (u : Site c p) {p' : special c →ₐ[ℂ] ℂ} (u' : Site c p') :
    p = p' := by
  apply AlgHom.ext
  intro z
  obtain ⟨f,rfl⟩ := cover c z
  rw [at_point u,at_point u']

/-- Point derivation obtained by composing the residue test with fibre projection. -/
@[expose] def witness (u : Site c p) (m : Marks q k h w) (l : First p →ₗ[ℂ] ℂ) :
    Probe c where
  d := (test p l).comp (project c).toLinearMap
  product x y := by
    change test p l (project c (x*y)) =
      pt q h w x * test p l (project c y) + pt q h w y * test p l (project c x)
    rw [map_mul,test_mul,at_point u,at_point u]
  kills j := by
    change test p l (project c (trimmed c j)) = 0
    rw [cut_on_special c m,map_zero]

theorem zero_probe (u : Site c p) (m : Marks q k h w) (hq : IsPrimitiveRoot q 22)
    (data : radialData q k h w a) (l : First p →ₗ[ℂ] ℂ) (z : special c) :
    test p l z = 0 := by
  let v := witness u m l
  have stopped : v.d vs = 0 := by
    change test p l (specialize (base c) (base c)) = 0
    rw [parameter_zero,map_zero]
  have slot_eq := v.all_zero m hq data stopped
  obtain ⟨f,rfl⟩ := cover c z
  change v.d f = 0
  induction f using MvPolynomial.induction_on with
  | C b => exact v.constant b
  | add x y hx hy => rw [map_add,hx,hy,zero_add]
  | mul_X x i hx =>
    change v.d (x*varAt i) = 0
    rw [v.product,hx,slot_eq,mul_zero,mul_zero,zero_add]

end Residue

end Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
end
