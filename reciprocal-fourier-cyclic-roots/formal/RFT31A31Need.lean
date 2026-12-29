module

public import RFT31A31Anchor

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

open CyclotomicBank OddBanks

/-- The witnesses must precede the integer and both arbitrary rational
banks. Their complex evaluations belong to ℚ(η), not ℚ(η,u) with
unrestricted cubic coefficients. Y=1 still uses η=y for evaluation. -/
@[expose] def Forces31 (u y v : ℂ) : Prop :=
  ∃ (k : Slot) (ε j : Bool), ∀ (A : ℤ) (m c : Bank), A ≠ 0 →
    let η := y^(anchor31 k).val
    let M := value η m
    let C := value η c
    (A : ℂ) + (u^2-u)*(M + (v*C - v⁻¹*star C)) = 0 →
      y^k.val * (scalar31 (sign ε) * C) =
        M - (sign j * (A : ℚ) / 3) • (1 : ℂ)

/-- Open cyclotomic obligation, not a theorem or axiom. -/
@[expose] def Conductor31 : Prop :=
  ∀ (u y v : ℂ), IsPrimitiveRoot u 3 → IsPrimitiveRoot y 13 →
    v ≠ 0 → (∃ n : ℕ, 0 < n ∧ v^n = 1) → Forces31 u y v

theorem original_cubic {q : ℂ} (hq : IsPrimitiveRoot q 12) :
    IsPrimitiveRoot (q^4) 3 := by
  constructor
  · rw [← pow_mul]
    exact hq.pow_eq_one
  · intro m hm
    rw [← pow_mul] at hm
    obtain ⟨a,ha⟩ := hq.dvd_of_pow_eq_one (4*m) hm
    exact ⟨a, by omega⟩

theorem torsion_phase {q z : ℂ} (hq : IsPrimitiveRoot q 12)
    (hz : ∃ n : ℕ, 0 < n ∧ z^n = 1) :
    z ≠ 0 ∧ q^3*z ≠ 0 ∧ ∃ m : ℕ, 0 < m ∧ (q^3*z)^m = 1 := by
  obtain ⟨n,hn,he⟩ := hz
  have nz : z ≠ 0 := by
    intro h
    rw [h, zero_pow hn.ne'] at he
    exact zero_ne_one he
  have hp : (q^3)^12 = 1 := by
    rw [← pow_mul, Nat.mul_comm 3 12, pow_mul, hq.pow_eq_one, one_pow]
  refine ⟨nz, mul_ne_zero (pow_ne_zero 3 (hq.ne_zero (by decide))) nz,
    12*n, by omega, ?_⟩
  rw [mul_pow, pow_mul, hp, one_pow, one_mul, Nat.mul_comm 12 n,
    pow_mul, he, one_pow]

/-- A hypothetical physical zero would refute the independent
cyclotomic obligation. Nothing here supplies that obligation. -/
theorem zero_refutes31 {q ω z : ℂ} (hq : IsPrimitiveRoot q 12)
    (hω : IsPrimitiveRoot ω 26) (hz : ∃ n : ℕ, 0 < n ∧ z^n = 1)
    (S : Mask) (hs : 0 < S.card) (hl : S.card < 26) (tgt : ℤ)
    (hzero : residual p31A q ω z S tgt = 0) : ¬ Conductor31 := by
  intro actual
  obtain ⟨nz,nv,tv⟩ := torsion_phase hq hz
  obtain ⟨k,ε,j,H⟩ := actual (q^4) (ω^2) (q^3*z)
    (original_cubic hq) (fourier_square hω) nv tv
  let b := anchor31 k
  let m := odd (mu31 (oddBits S b))
  let c := lhs (paley S b) (nu31 (oddBits S b))
  have E := H (mass S tgt) m c (mass_ne S tgt hs hl)
  have eb := original_banks hq hω nz S tgt (anchor_ne k)
  dsimp only at eb
  have eq := eb.symm.trans hzero
  have hd : (q^4)^2-q^4 = skew31 q :=
    congrArg (fun a : ℂ => a-q^4) (pow_mul q 4 2).symm
  dsimp only at E
  rw [hd] at E
  exact (both_ends31 hω S tgt hs hl k ε j) (E eq)

end RFT31.OriginalSix.Pilot
