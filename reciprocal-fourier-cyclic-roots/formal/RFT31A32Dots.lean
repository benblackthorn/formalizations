module

public import RFT31A32Bits

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open CyclotomicBank OddBanks

private theorem mix_M32 (x : Six) (F : ℕ → ℂ) :
    dots31 (mu32 x) F =
      -dots31 x F - dots31 (div3 x) F + dots31 (div4 x) F + dots31 (div5 x) F := by
  let y := div3 x
  let z := div4 x
  let w := div5 x
  have hx : mu32 x =
      ⟨-x.a-y.a+z.a+w.a, -x.b-y.b+z.b+w.b, -x.c-y.c+z.c+w.c,
       -x.d-y.d+z.d+w.d, -x.e-y.e+z.e+w.e, -x.f-y.f+z.f+w.f⟩ := rfl
  rw [hx]
  simp only [dots31, y, z, w, map_add, map_sub, map_neg]
  ring

private theorem mix_N32 (x : Six) (F : ℕ → ℂ) :
    dots31 (nu32 x) F =
      -dots31 x F - dots31 (div3 x) F - dots31 (div4 x) F - dots31 (div5 x) F := by
  let y := div3 x
  let z := div4 x
  let w := div5 x
  have hx : nu32 x =
      ⟨-x.a-y.a-z.a-w.a, -x.b-y.b-z.b-w.b, -x.c-y.c-z.c-w.c,
       -x.d-y.d-z.d-w.d, -x.e-y.e-z.e-w.e, -x.f-y.f-z.f-w.f⟩ := rfl
  rw [hx]
  simp only [dots31, y, z, w, map_sub, map_neg]
  ring

theorem transport_M32 {η : ℂ} (h : η^13 = 1) (x : Six) :
    dots31 x (fun i => kM32 (η^i)) = dots31 (mu32 x) (rod31 η) := by
  rw [mix_M32, ← stride_one h x, ← stride_three h x, ← stride_four h x,
    ← stride_five h x]
  simp only [dots31, kM32]
  ring

theorem transport_N32 {η : ℂ} (h : η^13 = 1) (x : Six) :
    dots31 x (fun i => kN32 (η^i)) = dots31 (nu32 x) (rod31 η) := by
  rw [mix_N32, ← stride_one h x, ← stride_three h x, ← stride_four h x,
    ← stride_five h x]
  simp only [dots31, kN32]
  ring

end RFT31.OriginalSix.Pilot
