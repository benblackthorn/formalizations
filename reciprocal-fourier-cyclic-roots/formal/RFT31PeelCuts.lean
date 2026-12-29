module

public import RFT31PeelStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower

variable {ρ δ ε x y u v : ℂ} {s : ℕ}

theorem cut.zero (ρ δ : ℂ) : cut ρ δ 0 :=
  ⟨0, (palette ρ).zero_mem, (mul_zero _).symm⟩

theorem cut.self (ρ δ : ℂ) : cut ρ δ δ :=
  ⟨1, (palette ρ).one_mem, (mul_one _).symm⟩

theorem cut.add (hx : cut ρ δ x) (hy : cut ρ δ y) : cut ρ δ (x + y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  exact ⟨a+b, (palette ρ).add_mem ha hb, (mul_add _ _ _).symm⟩

theorem cut.neg (hx : cut ρ δ x) : cut ρ δ (-x) := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨-a, (palette ρ).neg_mem ha, (mul_neg _ _).symm⟩

theorem cut.sub (hx : cut ρ δ x) (hy : cut ρ δ y) : cut ρ δ (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem cut.mul (hx : cut ρ δ x) (hy : y ∈ palette ρ) : cut ρ δ (x * y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨a*y, (palette ρ).mul_mem ha hy, mul_assoc _ _ _⟩

theorem cut.left (hx : x ∈ palette ρ) (hy : cut ρ δ y) : cut ρ δ (x * y) := by
  rw [mul_comm]
  exact hy.mul hx

theorem cut.prod (hx : x ∈ palette ρ) (hv : v ∈ palette ρ)
    (hu : cut ρ δ (x - u)) (hy : cut ρ δ (y - v)) :
    cut ρ δ (x * y - u * v) := by
  rw [show x*y-u*v = x*(y-v)+(x-u)*v by ring]
  exact (cut.left hx hy).add (hu.mul hv)

theorem cut.pow (hx : x ∈ palette ρ) (hy : cut ρ δ (x - 1)) (m : ℕ) :
    cut ρ δ (x ^ m - 1) := by
  induction m with
  | zero =>
    rw [pow_zero, sub_self]
    exact cut.zero _ _
  | succ m ih =>
    rw [pow_succ, show x^m*x-1 = (x^m-1)*x+(x-1) by ring]
    exact (ih.mul hx).add hy

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower
