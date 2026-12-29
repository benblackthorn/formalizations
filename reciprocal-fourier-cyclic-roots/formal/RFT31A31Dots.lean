module

public import RFT31A31Paley

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open CyclotomicBank OddBanks

/-- Linear combination of six values with the odd coefficients. -/
@[expose] def dots31 (x : Six) (F : ℕ → ℂ) : ℂ :=
  scalar31 x.a * F 1 + scalar31 x.b * F 2 + scalar31 x.c * F 3 +
  scalar31 x.d * F 4 + scalar31 x.e * F 5 + scalar31 x.f * F 6

theorem reverse_rod {t : ℂ} (ht : t^13 = 1) {k : ℕ} (hk : k ≤ 13) :
    rod31 (star t) k = -rod31 t k := by
  have inv (a b : ℕ) (he : a+b=13) : (star t)^a = t^b :=
    (map_pow (starRingEnd ℂ) t a).symm.trans (star_pair ht (by decide) he)
  unfold rod31
  rw [inv k (13-k) (by omega), inv (13-k) k (by omega)]
  ring

theorem use_odd (S : Mask) (b : Slot) {η : ℂ} (h : η^13 = 1)
    (F : ℂ → ℂ) (hf : ∀ t : ℂ, t^13 = 1 → F (star t) = -F t) :
    use31 η (diff S b) F = dots31 (oddBits S b) (fun i => F (η^i)) := by
  have mv (i j : ℕ) (he : i+j=13) : F (η^j) = -F (η^i) := by
    rw [← star_pair h (by decide) he]
    exact hf _ (power13 h i)
  rw [use31, pair_sum31 (fun i => scalar31 (diff S b i)*F (η^i))]
  rw [mv 1 12 rfl, mv 2 11 rfl, mv 3 10 rfl, mv 4 9 rfl,
    mv 5 8 rfl, mv 6 7 rfl]
  simp only [dots31, oddBits, map_sub]
  ring

theorem use_m (S : Mask) (b : Slot) {η : ℂ} (h : η^13 = 1) :
    use31 η (diff S b) kernelM = dots31 (oddBits S b) (fun i => kernelM (η^i)) := by
  apply use_odd S b h
  intro t ht
  simp only [kernelM, reverse_rod (k:=1) ht (by decide), reverse_rod (k:=3) ht (by decide),
    reverse_rod (k:=4) ht (by decide), reverse_rod (k:=5) ht (by decide)]
  ring

theorem use_n (S : Mask) (b : Slot) {η : ℂ} (h : η^13 = 1) :
    use31 η (diff S b) kernelN = dots31 (oddBits S b) (fun i => kernelN (η^i)) := by
  apply use_odd S b h
  intro t ht
  simp only [kernelN, reverse_rod (k:=2) ht (by decide), reverse_rod (k:=3) ht (by decide),
    reverse_rod (k:=4) ht (by decide), reverse_rod (k:=5) ht (by decide)]
  ring

end RFT31.OriginalSix.Pilot
