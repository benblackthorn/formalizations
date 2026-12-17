module

public import PSGridScales

/-! List lengths and the counting cost at one grid scale. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {d n k e t u m a b v R S : ℕ}

/-- Four equal shares of the cells pay for the two lists, the dimensions and the tail. -/
private theorem grid_cost_of_bounds (ha : a ≤ n)
    (hR : 4 * 2 ^ (2 * e + 4) * (b + k + 1) ≤ R)
    (hS : 4 * 2 ^ (2 * e + 4) * (a + k + 1) ≤ S)
    (hdim : 4 * 2 ^ (2 * e + 4) * (n * (a + b + b) + 8 * n + 1) ≤ R * S)
    (ht : 4 * 2 ^ (2 * e + 4) * t ≤ R * S) :
    GridCost n k a b R S e t := by
  have hbits : gridBits n k a b R S + 8 * n + t + 1 ≤
      n * (a + b + b) + 8 * n + 1 + (a + k + 1) * R + (b + k + 1) * S + t := by
    have := Nat.mul_le_mul_right b ha
    simp only [gridBits, Nat.mul_add, Nat.add_mul, Nat.one_mul]
    omega
  have hrow := Nat.mul_le_mul_right R hS
  have hcol := Nat.mul_le_mul_right S hR
  rw [Nat.mul_assoc, Nat.mul_comm S R] at hrow
  rw [Nat.mul_assoc] at hcol
  unfold GridCost
  refine Nat.le_of_mul_le_mul_left (c := 4) ?_ (by decide)
  rw [Nat.mul_comm _ (2 ^ _), ← Nat.mul_assoc]
  refine (Nat.mul_le_mul_left _ hbits).trans ?_
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
  omega

/-- Each list covers both the opposite span and the rank. Adding these bounds
charges twice the list length, so we double the corresponding share as well. -/
private theorem grid_cost_of_lengths (ha : 8 ≤ a)
    (hav : a ≤ v) (hbv : b ≤ v) (hvn : v ≤ n)
    (hR : 2 ^ (2 * e + 10) * v ≤ R) (hS : 2 ^ (2 * e + 10) * a ≤ S)
    (hRk : 2 ^ (2 * e + 10) * k ≤ R) (hSk : 2 ^ (2 * e + 10) * k ≤ S)
    (hdim : 2 ^ (2 * e + 10) * (n * v) ≤ R * S)
    (ht : 2 ^ (2 * e + 10) * t ≤ R * S) :
    GridCost n k a b R S e t := by
  have share (x y : ℕ) (h : x ≤ 16 * y) :
      4 * 2 ^ (2 * e + 4) * x ≤ 2 ^ (2 * e + 10) * y := by
    refine (Nat.mul_le_mul_left _ h).trans_eq ?_
    rw [← Nat.mul_assoc, Nat.mul_comm 4, Nat.mul_assoc (2 ^ _),
      show 4 * 16 = 2 ^ 6 from rfl, ← Nat.pow_add]
  have list_share {x y L : ℕ} (hx : x ≤ y) (hy : 8 ≤ y)
      (hL : 2 ^ (2 * e + 10) * y ≤ L) (hk : 2 ^ (2 * e + 10) * k ≤ L) :
      4 * 2 ^ (2 * e + 4) * (x + k + 1) ≤ L := by
    have h := share (2 * (x + k + 1)) (y + k) (by omega)
    rw [Nat.mul_left_comm _ 2, Nat.mul_add _ y k] at h
    omega
  refine grid_cost_of_bounds (hav.trans hvn)
    (list_share hbv (ha.trans hav) hR hRk) (list_share le_rfl ha hS hSk)
    ((share _ (n * v) ?_).trans hdim) ((share t t (by omega)).trans ht)
  have h := Nat.mul_le_mul_left n (show a + b + b + 9 ≤ 16 * v by omega)
  rw [Nat.mul_add, Nat.mul_left_comm n 16] at h
  omega

private theorem label_budget {i : ℕ} (hi : i ≤ d) (hm : 1 ≤ m) (he : e ≤ 4 * d * m) :
    (m ^ i + 1) * 2 ^ (2 * d * m + 2 * e + 12) ≤ 2 ^ (16 * (d + 2) * m) := by
  have hlabel : m ^ i ≤ 2 ^ (d * m) := calc
    m ^ i ≤ (2 ^ m) ^ i := Nat.pow_le_pow_left Nat.lt_two_pow_self.le i
    _ = 2 ^ (i * m) := (Nat.pow_mul' _ _ _).symm
    _ ≤ 2 ^ (d * m) := Nat.pow_le_pow_right Nat.two_pos (Nat.mul_le_mul_right m hi)
  have hplus : m ^ i + 1 ≤ 2 ^ (d * m + 1) := by
    rw [Nat.pow_succ]
    have : 0 < 2 ^ (d * m) := Nat.pow_pos Nat.two_pos
    omega
  refine (Nat.mul_le_mul_right _ hplus).trans ?_
  rw [← Nat.pow_add]
  apply Nat.pow_le_pow_right Nat.two_pos
  rw [Nat.mul_assoc] at he
  rw [Nat.mul_assoc 2, Nat.mul_assoc 16, Nat.add_mul]
  omega

variable {c p i j r s : ℕ}

private theorem grid_volume {σ : ℕ} (hc : 8 * c ≤ p) (hv : v ≤ p * u * σ)
    (hp : p ^ 3 * (σ * n) ≤ u * m ^ d) :
    (8 * c) ^ 2 * (n * v) ≤ u * (u * m ^ d) := by
  calc
    _ ≤ p ^ 2 * (n * (p * u * σ)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hc 2) (Nat.mul_le_mul_left _ hv)
    _ = u * (p ^ 3 * (σ * n)) := by rw [Nat.pow_succ p 2]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hp

private theorem row_length (hm : 1 ≤ m) (hi : d ≤ i * 2) (hr : u ≤ 8 * r)
    (hvn : v ≤ n) (hvol : (8 * c) ^ 2 * (n * v) ≤ u * (u * m ^ d)) :
    c * v ≤ r * m ^ i := by
  refine Nat.le_of_mul_le_mul_left (c := 8) ?_ (by decide)
  apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
  calc
    (8 * (c * v)) ^ 2 = (8 * c) ^ 2 * (v * v) := by
      rw [← Nat.mul_assoc, Nat.mul_pow, pow_two v]
    _ ≤ (8 * c) ^ 2 * (n * v) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hvn)
    _ ≤ u * (u * m ^ d) := hvol
    _ = u ^ 2 * m ^ d := by rw [pow_two, Nat.mul_assoc]
    _ ≤ (8 * r) ^ 2 * m ^ (i * 2) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hr 2) (Nat.pow_le_pow_right hm hi)
    _ = _ := by rw [Nat.pow_mul, ← Nat.mul_pow, Nat.mul_assoc]

private theorem column_labels (hm : 1 ≤ m) (hj : d ≤ j * 3) (hu : 0 < u) (hun : u ≤ n)
    (hp : p ^ 3 * n ≤ u * m ^ d) : p ≤ m ^ j := by
  apply (Nat.pow_le_pow_iff_left (n := 3) (by decide)).mp
  rw [← Nat.pow_mul]
  refine le_trans ?_ (Nat.pow_le_pow_right hm hj)
  refine Nat.le_of_mul_le_mul_left ?_ hu
  rw [Nat.mul_comm u (p ^ 3)]
  exact (Nat.mul_le_mul_left _ hun).trans hp

private theorem cell_count (hij : i + j = d) (hr : u ≤ 8 * r) (hs : u ≤ 8 * s) :
    u * (u * m ^ d) ≤ 64 * (r * m ^ i * (s * m ^ j)) := by
  refine (Nat.mul_le_mul hr (Nat.mul_le_mul_right _ hs)).trans_eq ?_
  rw [← hij, Nat.pow_add, show 64 = 8 * 8 from rfl]
  ac_rfl

private theorem scale_cube (hd : 2 ≤ d) :
    (8 * 2 ^ (2 * e + 10) * 2 ^ (2 * d)) ^ 3 ≤ 2 ^ (60 * d) * 2 ^ (6 * e) := by
  rw [show 8 = 2 ^ 3 from rfl, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_mul, ← Nat.pow_add]
  exact Nat.pow_le_pow_right Nat.two_pos (by omega)

private theorem tail_volume (hd : 2 ≤ d)
    (ht : 2 ^ (60 * d) * 2 ^ (2 * e) * t ≤ u * (u * m ^ d)) :
    64 * (2 ^ (2 * e + 10) * t) ≤ u * (u * m ^ d) := by
  rw [← Nat.mul_assoc]
  refine (Nat.mul_le_mul_right _ ?_).trans ht
  rw [show 64 = 2 ^ 6 from rfl, ← Nat.pow_add, ← Nat.pow_add]
  exact Nat.pow_le_pow_right Nat.two_pos (by omega)

private theorem dimension_volume
    (hvol : (8 * c) ^ 2 * (n * v) ≤ u * (u * m ^ d)) :
    64 * (c * (n * v)) ≤ u * (u * m ^ d) := by
  rw [← Nat.mul_assoc]
  refine (Nat.mul_le_mul_right _ ?_).trans hvol
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)

/-- The shorter balanced list pays for the rank even when it exceeds `n`.
If the intermediate cap is below `n`, its factor `σ` lets a single column group
pay for the rank while all blocks index rows. -/
theorem grid_size_cost : GridSizeCost := by
  intro d n k e t u m σ hd hu hun hσ hk hm he hn hrank ht
  let B := 2 ^ (2 * d)
  let c := 2 ^ (2 * e + 10)
  let p := 8 * c * B
  let w := B * u
  let a := min n w
  let v := min n (4 * c * w * σ)
  let r₀ := u / 4
  have hB16 : 16 ≤ B := by
    change 2 ^ 4 ≤ 2 ^ (2 * d)
    exact Nat.pow_le_pow_right Nat.two_pos (by omega)
  have hB : 0 < B := by omega
  have hc : 0 < c := Nat.pow_pos Nat.two_pos
  have hua : u ≤ a := le_min hun (Nat.le_mul_of_pos_left _ hB)
  have haw : a ≤ w := min_le_right _ _
  have hawσ : a ≤ w * σ := haw.trans (Nat.le_mul_of_pos_right _ hσ)
  have hav : a ≤ v := by
    refine le_min (min_le_left _ _) ?_
    rw [Nat.mul_assoc (4 * c)]
    exact hawσ.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hc))
  have hvn : v ≤ n := min_le_left _ _
  have hvp : v ≤ p * u * σ := by
    refine (min_le_right _ _).trans (Nat.mul_le_mul_right σ ?_)
    calc
      4 * c * w ≤ 8 * c * w := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      _ = p * u := (Nat.mul_assoc _ _ _).symm
  have hcp : 8 * c ≤ p := Nat.le_mul_of_pos_right _ hB
  have hp : p ^ 3 * (σ * n) ≤ u * m ^ d :=
    (Nat.mul_le_mul_right (σ * n) (scale_cube hd)).trans hn
  have hvol := grid_volume hcp hvp hp
  have hpn : p ^ 3 * n ≤ u * m ^ d :=
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hσ)).trans hp
  have hr : u ≤ 8 * r₀ := by omega
  have fits {b q i j s : ℕ} (hij : i + j = d) (hs : u ≤ 8 * s) (hq : r₀ + s ≤ q)
      (hb : min b (s * m ^ j) ≤ v) (hR : c * v ≤ r₀ * m ^ i) (hS : c * a ≤ s * m ^ j)
      (hSk : c * k ≤ s * m ^ j) (hSR : s * m ^ j ≤ r₀ * m ^ i) :
      GridFits d n k e t a b u q (16 * (d + 2) * m) := by
    refine ⟨m, i, j, r₀, s, hm, hij, by omega, by omega, by omega, hq,
      label_budget (by omega) hm he, ?_⟩
    have hcells := cell_count (m := m) hij hr hs
    exact grid_cost_of_lengths (hu.trans hua) hav hb hvn hR hS (hSk.trans hSR) hSk
      (Nat.le_of_mul_le_mul_left ((dimension_volume hvol).trans hcells) (by decide))
      (Nat.le_of_mul_le_mul_left ((tail_volume hd ht).trans hcells) (by decide))
  refine ⟨v, hvn, ?_, ?_⟩
  · let i := (d + 1) / 2
    let j := d / 2
    have hSk : c * k ≤ r₀ * m ^ j := by
      refine Nat.le_of_mul_le_mul_left (c := 8) ?_ (by decide)
      calc
        8 * (c * k) = 2 ^ (2 * e + 13) * k := by
          unfold c
          rw [← Nat.mul_assoc, Nat.mul_comm 8, show 8 = 2 ^ 3 from rfl, ← Nat.pow_add]
        _ ≤ u * m ^ j := hrank
        _ ≤ 8 * (r₀ * m ^ j) := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hr
    refine fits (i := i) (j := j) (by omega) hr (by omega) (min_le_left _ _)
      (row_length hm (by omega) hr hvn hvol) ?_ hSk
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm (by omega)))
    have hj : p ≤ m ^ j := column_labels hm (by omega) (by omega) hun hpn
    refine Nat.le_of_mul_le_mul_left (c := 8) ?_ (by decide)
    calc
      8 * (c * a) ≤ 8 * (c * w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ haw)
      _ = p * u := by unfold p w; ac_rfl
      _ ≤ m ^ j * (8 * r₀) := Nat.mul_le_mul hj hr
      _ = _ := by ac_rfl
  · intro hlt
    have hv : v = 4 * c * w * σ := min_eq_right (by omega)
    have hR : c * n ≤ r₀ * m ^ d := by
      refine Nat.le_of_mul_le_mul_left (c := 8) ?_ (by decide)
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      have hpow := hcp.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)
      exact ((Nat.mul_le_mul_right n hpow).trans hpn).trans (Nat.mul_le_mul_right _ hr)
    have hkwσ : k ≤ w * σ := calc
      k ≤ 16 * σ * u := hk
      _ ≤ B * σ * u := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hB16)
      _ = w * σ := Nat.mul_right_comm B σ u
    have hS {x : ℕ} (hx : x ≤ w * σ) : c * x ≤ v / 2 * m ^ 0 := by
      have h : 4 * (c * x) ≤ v := by
        rw [hv, ← Nat.mul_assoc, Nat.mul_assoc (4 * c)]
        exact Nat.mul_le_mul_left _ hx
      rw [pow_zero, Nat.mul_one]
      omega
    have hSv : v / 2 * m ^ 0 ≤ v := by
      rw [pow_zero, Nat.mul_one]
      exact Nat.div_le_self _ _
    have hRv := (Nat.mul_le_mul_left c hvn).trans hR
    have hvR : v ≤ r₀ * m ^ d := (Nat.le_mul_of_pos_left _ hc).trans hRv
    exact fits (i := d) (j := 0) (s := v / 2) rfl (by omega) (by omega)
      ((min_le_right _ _).trans hSv) hRv (hS hawσ) (hS hkwσ) (hSv.trans hvR)

end PolynomialSums
