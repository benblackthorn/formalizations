module

public import Cyc22EraseSlopeLight

public section

/- Exact signed directional coefficient on the original masks.
   The sign uses +1 on time and −1 on frequency. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
open scoped BigOperators Classical

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}

/-- Sum of the time and frequency weights on their zero sets. -/
@[expose] def charge (c : Choice q k h w) : ℂ :=
  (∑ i ∈ A q k, c.μ i) + ∑ j ∈ B q k, c.ν j

/-- Difference of frequency and time ratio sums outside the zero sets. -/
@[expose] def slopeR (q : ℂ) (k : ↥(roster q)) (w a : G → ℂ) : ℂ :=
  -(∑ i ∈ (A q k)ᶜ, a i / wave q w i) +
    ∑ j ∈ (B q k)ᶜ, wave q a j / wave q (wave q w) j

theorem light_charge (c : Choice q k h w) :
    (∑ i ∈ (A q k)ᶜ, c.μ i) + (∑ j ∈ (B q k)ᶜ, c.ν j) = -charge c := by
  calc
    _ = ((∑ i, c.μ i) + ∑ j, c.ν j) - charge c := by
      rw [split_sum (A q k) c.μ,split_sum (B q k) c.ν,charge]
      ring
    _ = _ := by rw [c.balanced,zero_sub]

variable {c : Choice q k h w}

theorem Probe.response (v : Probe c) (m : Marks q k h w) (hq : IsPrimitiveRoot q 22)
    (data : radialData q k h w a) :
    ∃ b : ℂ, ∀ i, v.d (Xv i) = v.d vr*a i + b*wave q w i := by
  refine scalar_response (raw_lines c m hq) data (wave_read q a)
    (v.d ∘ Xv) (v.d vr) ?_ ?_
  · intro i hi
    have e := v.time m hq i
    rw [(m.time i).mpr hi,zero_mul,zero_add] at e
    exact e
  · intro j hj
    have e := v.freq m hq j
    rw [(m.freq j).mpr hj,zero_mul,zero_add] at e
    exact e

theorem Probe.direction (v : Probe c) (m : Marks q k h w) (hq : IsPrimitiveRoot q 22)
    (data : radialData q k h w a) :
    slopeR q k w a * v.d vr = charge c * v.d vs := by
  obtain ⟨ca,cb,_⟩ := actual_masks q k
  have n : ((A q k)ᶜ).card = ((B q k)ᶜ).card := by
    rw [Finset.card_compl,Finset.card_compl,ca,cb]
  obtain ⟨b,bx⟩ := v.response m hq data
  have by' (j : G) : fwd q (v.d ∘ Xv) j =
      v.d vr*wave q a j + b*wave q (wave q w) j := by
    rw [mix_wave q (v.d ∘ Xv) a (wave q w) (v.d vr) b bx,wave_read,wave_read]
  have nx (i : G) (hi : i ∈ (A q k)ᶜ) : wave q w i ≠ 0 :=
    fun z => Finset.mem_compl.mp hi ((m.time i).mp z)
  have ny (j : G) (hj : j ∈ (B q k)ᶜ) : wave q (wave q w) j ≠ 0 :=
    fun z => Finset.mem_compl.mp hj ((m.freq j).mp z)
  have sx := light_shift (A q k) (fun i => v.d (Xv i)) a (wave q w) (v.d vr) b bx nx
  have sy := light_shift (B q k) (fwd q (v.d ∘ Xv)) (wave q a)
    (wave q (wave q w)) (v.d vr) b by' ny
  have e : v.d (clearedRow c) = 0 := v.kills (.inl ())
  rw [clearedRow,map_add,map_sum,map_sum,v.left_sum m,v.right_sum m,sx,sy,n] at e
  have z : pt q h w (den q k) * (slopeR q k w a * v.d vr - charge c * v.d vs) = 0 := by
    calc
      _ = pt q h w (den q k) * (slopeR q k w a * v.d vr +
          ((∑ i ∈ (A q k)ᶜ, c.μ i) + (∑ j ∈ (B q k)ᶜ, c.ν j))*v.d vs) := by
        rw [light_charge]
        ring
      _ = 0 := by
        refine Eq.trans ?_ e
        rw [slopeR]
        ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (pt_den m))

theorem Probe.stationary (v : Probe c) (m : Marks q k h w) (hq : IsPrimitiveRoot q 22)
    (data : radialData q k h w a) (hbase : v.d vs = 0) : v.d vr = 0 := by
  have e := v.direction m hq data
  rw [hbase,mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_left data.2.2.2

theorem Probe.moves (v : Probe c) (m : Marks q k h w) (hq : IsPrimitiveRoot q 22)
    (data : radialData q k h w a) (b : charge c ≠ 0)
    (hbase : v.d vs ≠ 0) : v.d vr ≠ 0 := by
  intro hz
  have e := v.direction m hq data
  rw [hz,mul_zero] at e
  exact mul_ne_zero b hbase e.symm

end Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
end
