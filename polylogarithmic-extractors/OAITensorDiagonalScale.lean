module

/- Adapted from OpenAI Math (Apache-2.0), d8a83e95f. Changes listed in PROVENANCE.md. -/

public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Data.Nat.Basic
public import Mathlib.Order.Monotone.Defs

/-!
# Scale book for the modular tensor-network diagonal

One centralized parameter hierarchy. Towers and all budgets are natural
numbers. We are free to take `T` arbitrarily large. A compression will take
`T` rounds; `B i` denotes `2^(i*T)`; `L` is log number of processors;
`N` is number of processors; `n` is slots per cable. Typically a bound
polynomial in `n` is written as a `B` budget with an index somewhat larger
than `peak`, while a "low-degree" polynomial bound in `L` loses very
little on the `peak` scale. The parameters have extreme slack.

Even when using very large *concrete* budget indices in Lean we intend
*symbolic* manipulations (e.g. `B_add`). In particular avoid explicit
`x ^ d` for concrete huge `d`!
-/

public section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- Top index of interest (cable volume). -/
@[expose]
def peak : ℕ := 10^1000

/-- Exponent budget to gain by sparsification. -/
@[expose]
def gap : ℕ := 10^900

/-- A faraway constant; convenience for generic order-of-growth estimates. -/
@[expose]
def horizon : ℕ := 10^5000

/-- Compression parameters with an exponential budget family and bounds on the round count. -/
structure Scale where
  /-- The number of rounds in a compression at this scale. -/
  T : ℕ
  /-- The natural-number budget `2^(i*T)` at index `i`. -/
  B : ℕ → ℕ
  B_eq (i) : B i = 2^(i*T)
  /-- An auxiliary exponent at least `horizon` and below `T` with `T^far < B 1`. -/
  far : ℕ
  far_large : horizon ≤ far
  T_large : far < T
  T_small : T ^ far < B 1

namespace Scale

variable (s : Scale)

/-- The number of slots per cable, given by `s.B peak`. -/
abbrev n := s.B peak
/-- The processor address length in bits, given by `s.B 1000000`. -/
abbrev L := s.B 1000000
/-- The number of processors, equal to `2^s.L`. -/
@[expose]
def N := 2 ^ s.L
/-- The type of processor addresses, each with `s.L` Boolean coordinates. -/
abbrev pid := Fin s.L → Bool

/-- The processor whose address bits are all false. -/
def origin : s.pid := fun _ => false

/-- The type of inputs assigning one Boolean value to each processor. -/
abbrev Input := s.pid → Bool
/-- The square of the processor count, `s.N^2`. -/
abbrev D := s.N ^ 2

/-- Bound on the size of mesoscopic blocks and recut groups. -/
abbrev mesoSize := s.B (10^950)

/-- Gate fan-in for mesoscopic certificates and local recognition before recut. -/
abbrev mesoWidth := s.B 1000

/-- Gate fan-in for host packets and the output of the recut. -/
abbrev gateWidth := s.B 30000

/-- There is a scale with arbitrarily many rounds. -/
theorem exists_large (t : ℕ) : ∃ s : Scale, t ≤ s.T := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ, horizon ≤ f := ⟨_, le_rfl⟩
  obtain ⟨u, hu, hu'⟩ : ∃ u : ℕ, t ≤ u ∧ 2*f ≤ u := ⟨max _ _, le_max_left .., le_max_right ..⟩
  let a := 2^(u*2)
  have h : u < a := lt_of_le_of_lt (show u ≤ u*2 by omega) Nat.lt_two_pow_self
  refine ⟨⟨a, fun i => 2^(i*a), fun _ => rfl, f, hf, by omega, ?_⟩, hu.trans h.le⟩
  change (2^(u*2))^f < 2^(1*a)
  rw [← Nat.pow_mul, Nat.one_mul]
  apply Nat.pow_lt_pow_right (by decide)
  rw [Nat.mul_assoc]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left u hu')
  calc
    u * u < 2^u * 2^u := Nat.mul_self_lt_mul_self Nat.lt_two_pow_self
    _ = a := by rw [← Nat.pow_add, ← Nat.mul_two]

theorem horizon_lt_T : horizon < s.T :=
  s.far_large.trans_lt s.T_large

theorem T_pos : 0 < s.T := Nat.zero_le _ |>.trans_lt s.T_large

theorem B_zero : s.B 0 = 1 := by rw [s.B_eq, Nat.zero_mul, Nat.pow_zero]

theorem B_one : s.B 1 = 2^s.T := by rw [s.B_eq, Nat.one_mul]

theorem B_pos (i : ℕ) : 0 < s.B i := s.B_eq i ▸ Nat.pow_pos (by decide)

theorem B_add (i j : ℕ) : s.B (i+j) = s.B i * s.B j := by
  rw [s.B_eq, s.B_eq i, s.B_eq j, Nat.add_mul, Nat.pow_add]

theorem B_mul (i j : ℕ) : s.B (i*j) = s.B i ^ j := by
  rw [s.B_eq, s.B_eq i, ← Nat.pow_mul, Nat.mul_assoc, Nat.mul_comm j s.T, ← Nat.mul_assoc]

theorem B_strictMono : StrictMono s.B := by
  intro i j h
  rw [s.B_eq i, s.B_eq j]
  exact Nat.pow_lt_pow_right (by decide) ((Nat.mul_lt_mul_right s.T_pos).mpr h)

theorem B_mono : Monotone s.B := s.B_strictMono.monotone

theorem L_pos : 0 < s.L := s.B_pos _

theorem n_pos : 0 < s.n := s.B_pos _

theorem N_pos : 0 < s.N := Nat.pow_pos (by decide)

theorem B_far_lt_N : s.B s.far < s.N := by
  rw [s.B_eq]
  apply Nat.pow_lt_pow_right (by decide)
  calc
    s.far * s.T < s.B 1 * s.B 1 := by
      have ht : s.T < s.B 1 := s.B_one ▸ Nat.lt_two_pow_self
      exact (Nat.mul_le_mul_right s.T s.T_large.le).trans_lt (Nat.mul_self_lt_mul_self ht)
    _ ≤ s.L := by rw [← s.B_add]; exact s.B_mono (by decide)

end Scale
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
