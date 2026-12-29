module

public import RFT31A31Cycles

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open CyclotomicBank OddBanks

private theorem read_mu (x : Six) (F : ℕ → ℂ) :
    dots31 (mu31 x) F =
      -2*dots31 x F + dots31 (div3 x) F - dots31 (div4 x) F - dots31 (div5 x) F := by
  let y := div3 x
  let z := div4 x
  let w := div5 x
  have hx : mu31 x =
      ⟨-2*x.a+y.a-z.a-w.a, -2*x.b+y.b-z.b-w.b, -2*x.c+y.c-z.c-w.c,
        -2*x.d+y.d-z.d-w.d, -2*x.e+y.e-z.e-w.e, -2*x.f+y.f-z.f-w.f⟩ := rfl
  rw [hx]
  have two : scalar31 2 = 2 := by
    rw [show (2 : ℚ) = 1+1 by norm_num, map_add, map_one]; norm_num
  simp only [dots31, y, z, w, map_add, map_sub, map_neg, map_mul, two]
  ring

private theorem read_nu (x : Six) (F : ℕ → ℂ) :
    dots31 (nu31 x) F =
      -2*dots31 (div2 x) F + dots31 (div3 x) F - dots31 (div4 x) F +
        dots31 (div5 x) F := by
  let a := div2 x
  let y := div3 x
  let z := div4 x
  let w := div5 x
  have hx : nu31 x =
      ⟨-2*a.a+y.a-z.a+w.a, -2*a.b+y.b-z.b+w.b, -2*a.c+y.c-z.c+w.c,
        -2*a.d+y.d-z.d+w.d, -2*a.e+y.e-z.e+w.e, -2*a.f+y.f-z.f+w.f⟩ := rfl
  rw [hx]
  have two : scalar31 2 = 2 := by
    rw [show (2 : ℚ) = 1+1 by norm_num, map_add, map_one]; norm_num
  simp only [dots31, a, y, z, w, map_add, map_sub, map_neg, map_mul, two]
  ring

theorem transport_m {η : ℂ} (h : η^13 = 1) (x : Six) :
    dots31 x (fun i => kernelM (η^i)) = dots31 (mu31 x) (rod31 η) := by
  rw [read_mu, ← stride_one h x, ← stride_three h x, ← stride_four h x,
    ← stride_five h x]
  simp only [dots31, kernelM]
  ring

theorem transport_n {η : ℂ} (h : η^13 = 1) (x : Six) :
    dots31 x (fun i => kernelN (η^i)) = dots31 (nu31 x) (rod31 η) := by
  rw [read_nu, ← stride_two h x, ← stride_three h x, ← stride_four h x,
    ← stride_five h x]
  simp only [dots31, kernelN]
  ring

end RFT31.OriginalSix.Pilot
