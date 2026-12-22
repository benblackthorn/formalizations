module

public import PEBookResults
import PESharpOrdinary
import PESharpReserves

/-! # The effect of a uniform summand at error one quarter -/

public section
noncomputable section

namespace PolylogExtractors.Sample

/-- At error one quarter and `n ≥ 3`, a sum map gives `n−1` bits given the uniform
    summand at thresholds `n−1` and `n`. With both thresholds `n−1`, at most `n−2` bits
    are possible with disclosure. -/
theorem quarter_boundary :
  ∀ n ρ : ℕ, 3 ≤ n →
    (∃ F : Word n → Word (n-1),
      Highest.secure ⟨n,n-1,n,0,ρ⟩ .sum (1/4) (fun z => F z.1)) ∧
    ∀ (m : ℕ) (F : Word n → Word m),
      Highest.secure ⟨n,n-1,n-1,0,ρ⟩ .sum (1/4) (fun z => F z.1) → m ≤ n-2 := by
  intro n ρ hn
  constructor
  · have d : n - (n-1) + 0 = 1 := by omega
    let i : Shortfall.QuarterCases .sum :=
      ⟨⟨n,n-1,n,0,ρ⟩,hn,Nat.sub_le n 1,le_rfl,rfl,d,fun _ => rfl⟩
    exact ⟨fun z => Shortfall.bucket (n-1) z, Shortfall.write_secure i⟩
  intro m F h
  by_contra hm
  have hk : 2 ≤ n-1 := by omega
  have size : n = n-1+1 := by omega
  have len : n-1 ≤ m := by omega
  obtain ⟨μ,ν,f,hμ,hν,ho,hb⟩ :=
    Shortfall.quarter_forbidden (p := ⟨n,n-1,n-1,0,ρ⟩) hk size le_rfl len F
  exact not_lt_of_ge (h μ ν (fun x _ => f x) hμ hν ho).1 hb

end PolylogExtractors.Sample
