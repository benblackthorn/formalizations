module

public import ConductorDescent.SmallNorm.FibreAllC
public import ConductorDescent.SmallNorm.FibreAllD
import ConductorDescent.SmallNorm.FibreWalk
import ConductorDescent.SmallNorm.FibreComparison

/-!
# The fifth-power obstruction for arbitrary short lags

A pair with the projected inventories would pass both single-row
checks. The complementary multiplicities rule this out.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre

universe u

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ} {k : ℕ}

theorem Data.false (p : Data k A B) (dvd : 3 ∣ k) : False := by
  obtain ⟨d, e, c⟩ := clock p.card
  have all : ∀ t, check (seed t) d = true := by
    cases d
    · exact passesC
    exact passesD
  obtain ⟨x, m, H, w, a, u, hw⟩ := tested c p.odd dvd p.first all
  obtain ⟨y, n, K, v, b, z, hv⟩ := tested c p.odd dvd p.second all
  exact incompatible p c a b u z hw hv

end ConductorDescent.SmallNorm.Time.Ten.Fibre
