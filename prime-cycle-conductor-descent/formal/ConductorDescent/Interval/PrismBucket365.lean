module

public import ConductorDescent.Interval.PrismPrefix

/-!
# Marked words opposite the unmarked profile 365

Both leading colours are fixed within each test to
limit the size of each kernel reduction.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

private theorem step00 : leading (3,6,5) (1,0,0) (2,0,0) = true := by
  decide +kernel

private theorem step01 : leading (3,6,5) (1,0,0) (0,2,0) = true := by
  decide +kernel

private theorem step02 : leading (3,6,5) (1,0,0) (0,0,2) = true := by
  decide +kernel

private theorem step03 : leading (3,6,5) (1,0,0) (1,1,0) = true := by
  decide +kernel

private theorem step04 : leading (3,6,5) (1,0,0) (1,0,1) = true := by
  decide +kernel

private theorem step05 : leading (3,6,5) (1,0,0) (0,1,1) = true := by
  decide +kernel

private theorem step10 : leading (3,6,5) (0,1,0) (2,0,0) = true := by
  decide +kernel

private theorem step11 : leading (3,6,5) (0,1,0) (0,2,0) = true := by
  decide +kernel

private theorem step12 : leading (3,6,5) (0,1,0) (0,0,2) = true := by
  decide +kernel

private theorem step13 : leading (3,6,5) (0,1,0) (1,1,0) = true := by
  decide +kernel

private theorem step14 : leading (3,6,5) (0,1,0) (1,0,1) = true := by
  decide +kernel

private theorem step15 : leading (3,6,5) (0,1,0) (0,1,1) = true := by
  decide +kernel

private theorem step20 : leading (3,6,5) (0,0,1) (2,0,0) = true := by
  decide +kernel

private theorem step21 : leading (3,6,5) (0,0,1) (0,2,0) = true := by
  decide +kernel

private theorem step22 : leading (3,6,5) (0,0,1) (0,0,2) = true := by
  decide +kernel

private theorem step23 : leading (3,6,5) (0,0,1) (1,1,0) = true := by
  decide +kernel

private theorem step24 : leading (3,6,5) (0,0,1) (1,0,1) = true := by
  decide +kernel

private theorem step25 : leading (3,6,5) (0,0,1) (0,1,1) = true := by
  decide +kernel

theorem checked365 : Checked (3,6,5) := by
  apply by_prefix
  intro x hx y hy
  simp only [choices,ite_true,ite_false,List.mem_cons,List.not_mem_nil,or_false,
    show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide] at hx hy
  rcases hx with rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
  · exact step00
  · exact step01
  · exact step02
  · exact step03
  · exact step04
  · exact step05
  · exact step10
  · exact step11
  · exact step12
  · exact step13
  · exact step14
  · exact step15
  · exact step20
  · exact step21
  · exact step22
  · exact step23
  · exact step24
  · exact step25

end ConductorDescent.Interval.Prism
