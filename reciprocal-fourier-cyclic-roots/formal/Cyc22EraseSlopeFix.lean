module

public import Cyc22EraseSlopeLaw

public section

/- Homogeneous tangent to the 67-row system with ds=0.
   Kill the primal multiple at L and the dual multiple at I. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
open scoped BigOperators Classical

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}

variable {c : Choice q k h w}

theorem Probe.all_zero (v : Probe c) (m : Marks q k h w) (hq : IsPrimitiveRoot q 22)
    (data : radialData q k h w a) (hbase : v.d vs = 0) :
    ∀ i, v.d (varAt i) = 0 := by
  have dr := v.stationary m hq data hbase
  obtain ⟨dxL,ddI⟩ := v.gauge m hq
  obtain ⟨b,hb⟩ := v.response m hq data
  have bz : b = 0 := by
    have e := hb c.L
    rw [dxL,dr,zero_mul,zero_add] at e
    exact (mul_eq_zero.mp e.symm).resolve_right c.nzX
  have dx (i : G) : v.d (Xv i) = 0 := by rw [hb i,dr,bz,zero_mul,zero_mul,zero_add]
  have dy (j : G) : fwd q (v.d ∘ Xv) j = 0 := by
    rw [fwd]
    apply Finset.sum_eq_zero
    intro i _
    rw [Function.comp_apply,dx,mul_zero]
  have offD (i : G) (hi : i ∈ (A q k)ᶜ) : v.d (Dv i) = 0 := by
    have e := v.time m hq i
    rw [dx i,dr,mul_zero,add_zero] at e
    exact (mul_eq_zero.mp e).resolve_left
      (fun z => Finset.mem_compl.mp hi ((m.time i).mp z))
  have offU (j : G) (hj : j ∈ (B q k)ᶜ) : v.d (Uv j) = 0 := by
    have e := v.freq m hq j
    rw [dy j,dr,neg_zero,mul_zero,add_zero] at e
    exact (mul_eq_zero.mp e).resolve_left
      (fun z => Finset.mem_compl.mp hj ((m.freq j).mp z))
  obtain ⟨d,ed,eu⟩ := (raw_lines c m hq).secondary (v.d ∘ Dv) (v.d ∘ Uv)
    (v.dual_row m hq) offD offU
  have dz : d = 0 := by
    have e := ed c.I
    rw [Function.comp_apply,ddI] at e
    exact (mul_eq_zero.mp e.symm).resolve_right c.nzD
  intro i
  cases i with
  | base => exact hbase
  | radial => exact dr
  | time i => exact dx i
  | first i => exact (ed i).trans (by rw [dz,zero_mul])
  | second j => exact (eu j).trans (by rw [dz,zero_mul])

end Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
end
