module

public import Cyc22EraseLiveThreeBinet

public section

/- No repeated key on the wider side. The 11δ term is lifted before
   taking the determinant even for an overlapping pair of triples. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Lifts
open scoped BigOperators Classical
open First (Packet value)
open Split.Dyad

/-- Convolution of the key waves attached to two triples. -/
@[expose] def blade (l r t s : Triad) :=
  times (Triple.keyWave l.2 t l.1) (Triple.keyWave r.2 s r.1)

/-- Negation of all three entries in a lifted triple. -/
@[expose] def reflected (x y z : Axis) : Triad := (-x,-y,-z)

/-- Sum of wave convolutions over triples and their negatives. -/
@[expose] def body (M : Finset Axis) (t s : Triad) : Packet :=
  gather M (fun x => gather M (fun y => gather M
    (fun z => blade (x,y,z) (reflected x y z) t s)))

/-- Character table entry at a product of residues. -/
@[expose] def table (q : ℂ) (x i : Axis) := chi q (x*i)

variable {q : ℂ} {R : Finset G} {t s : Triad}
  {f B D : Axis → ℂ} {b : ℂ}

theorem at_blade (hq : IsPrimitiveRoot q 22) (l t : Triad) :
    value q (Triple.keyWave l.2 t l.1) = minor t l (table q) := by
  simp only [tone hq,cross hq,minor,table]
  ring

theorem ordered_body (hq : IsPrimitiveRoot q 22) (M : Finset Axis) (t s : Triad) :
    value q (body M t s) = 6 * minor t s (Half.summed q false M) := by
  let u (x j : Axis) := table q (-x) j
  have e : Half.summed q false M = combine M u (table q) := by
    funext j i
    apply Finset.sum_congr rfl
    intro x _
    change chi q (x*(i-j)) = chi q (-x*j)*chi q (x*i)
    rw [← chi_add hq,show -x*j+x*i=x*(i-j) by ring]
  rw [e,← binet3]
  simp only [body,together,blade,multiply hq]
  unfold cube
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  rw [at_blade hq (x,y,z),at_blade hq (reflected x y z)]; rfl

theorem ordinary (hq : IsPrimitiveRoot q 22) (st : Separate t)
    (w : Probe.View q false R t s f B D b) (v0 : (doubled R).card = 0) :
    ∀ n : ℕ, Moment.m n (body (alone R) t s) = 0 := by
  let M := alone R
  let r := Probe.raw false M
  obtain ⟨out,zeros⟩ := Half.basic w
  have z (j : Axis) (mem : j ∈ Triple.triple s) : Probe.act q f (r j) = 0 := by
    have e := Probe.read_raw hq w.slots w.readout j
    rw [zeros j mem,w.none (fun e => (by decide : (0:ℕ) ≠ 1) (v0.symm.trans e)),
      mul_zero,add_zero] at e
    exact e.symm
  have nz := (w.input t.1).mpr (by simp [Triple.triple])
  have kill := Probe.killed hq st out nz (z s.1 (by simp [Triple.triple]))
    (z s.2.1 (by simp [Triple.triple])) (z s.2.2 (by simp [Triple.triple]))
  have a : minor t s (fun j i => value q (r j i)) = 0 := by
    have h := (First.value_zero hq _).mpr kill
    simpa only [minor,Probe.volume,Probe.pivot,add,multiply hq,Probe.area_read hq] using h
  have p := minor_tag hq t s (entry hq M)
  have d : minor t s (fun j i => 2 * Half.summed q false M j i) =
      8 * minor t s (Half.summed q false M) := by simp only [minor]; ring
  change minor t s (fun j i => value q (Probe.raw false M j i)) = 0 at a
  rw [a,d] at p
  have paid := (p.plus p).plus (((p.plus p).plus p).plus p)
  have six : (8:ℂ)*minor t s (Half.summed q false M) +
      8*minor t s (Half.summed q false M) +
      (8*minor t s (Half.summed q false M) + 8*minor t s (Half.summed q false M) +
       8*minor t s (Half.summed q false M) + 8*minor t s (Half.summed q false M)) =
      ((8:ℤ):ℂ)*value q (body M t s) := by
    rw [ordered_body hq]
    norm_num; ring
  rw [six] at paid
  simp only [add_zero] at paid
  refine harvest hq paid ?_ (by decide) ?_
  · simp only [body,blade,Parity.weight_gather,Parity.weight_times,Parity.weight_beam,
      zero_mul,Finset.sum_const_zero]
  obtain ⟨k,eq⟩ := minor_big t s (2*(M.card:ℤ)) (fun j i => if i=j then 1 else 0)
  exact ⟨6*k, by linarith only [eq]⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Lifts
end
