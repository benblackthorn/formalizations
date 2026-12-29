module

public import RFT31TwinClosed
public import RFT31TwinRows
public import Mathlib.Topology.ClusterPt

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Twin

open BoundaryFibre Filter Topology

variable {I K : Type} [Fintype I] [Fintype K]
  {A B : K → I → ℂ} {w : K → ℂ} {o : I} {x : I → ℂ}
  {k l : K} {q : Slots I}

/-- The exact zero-mask equality applies also when the opposite list
is not bounded in the chosen normalization. -/
theorem limitBalance (hd : dual A B) (hx : x ∈ closure (spherical A B w)) :
    (∑ k ∈ zeros (read A x), w k) = (Fintype.card I : ℂ) * ((zeros x).card : ℂ) := by
  let : NeBot (𝓝[spherical A B w] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  have ht : Tendsto id (𝓝[spherical A B w] x) (𝓝 x) := tendsto_id.mono_left nhdsWithin_le_nhds
  apply balance hd ht
  exact Filter.eventually_of_mem self_mem_nhdsWithin fun _ h => h.2

theorem nonzeroLimit (hd : dual A B) (hx : x ∈ closure (spherical A B w)) :
    read A x ≠ 0 := by
  apply dual_ne hd
  intro he
  have hn := closureUnit hx
  rw [he,norm_zero] at hn
  exact zero_ne_one hn

omit [Fintype K] in
theorem vanishesEither (hq : q ∈ joint A B w o) (hr : radial o q = 0) (k : K) :
    read A q.1 k = 0 ∨ read B q.2 k = 0 := by
  apply mul_eq_zero.mp
  rw [hq.2.2.2 k,hr,zero_mul]

omit [Fintype K] in
theorem swapJoint (hq : q ∈ joint A B w o) : q.swap ∈ joint B A w o := by
  refine ⟨hq.2.1,hq.1,?_,?_⟩
  · intro i
    change q.2 i * q.1 i = q.2 o * q.1 o
    rw [mul_comm,hq.2.2.1 i,radial,mul_comm]
  · intro j
    change read B q.2 j * read A q.1 j = q.2 o * q.1 o * w j
    rw [mul_comm,hq.2.2.2 j,radial,mul_comm (q.1 o)]

omit [Fintype I] in
theorem radialSwap (hr : radial o q = 0) : radial o q.swap = 0 :=
  (mul_comm (q.2 o) (q.1 o)).trans hr

theorem maskNonempty (hd : dual A B) (hq : q ∈ joint A B w o)
    (hr : radial o q = 0) : (zeros (read A q.1)).Nonempty := by
  by_contra hn
  apply nonzeroLimit (dualSwap hd) hq.2.1
  funext j
  exact (vanishesEither hq hr j).resolve_left (fun h =>
    hn ⟨j,(mem_zeros _ _).mpr h⟩)

theorem maskCover [DecidableEq K] (hq : q ∈ joint A B w o) (hr : radial o q = 0) :
    zeros (read A q.1) ∪ zeros (read B q.2) = Finset.univ := by
  apply Finset.eq_univ_iff_forall.mpr
  intro j
  rw [Finset.mem_union,mem_zeros,mem_zeros]
  exact vanishesEither hq hr j

end Legendre.Kary.Signed.Laurent.FourierNewton.Twin
