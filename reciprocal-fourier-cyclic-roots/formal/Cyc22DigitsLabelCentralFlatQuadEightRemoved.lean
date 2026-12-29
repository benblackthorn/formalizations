module

public import Cyc22DigitsLabelCentralFlatQuadEightTests

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

variable {x w a₀ d : F} {p : Masks} {b₀ c₀ : Bool} {y t : Quartet} {N : Keys}

theorem aligned_forbidden (i : Fin 4) : edgeVolume (cloud i) (cloud i) (flags 0) ≠ 0 := by
  apply veto point23 point23_char
  change check23 (cloud i) (cloud i) (flags 0) ≠ 0
  have he : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases he with rfl|rfl|rfl|rfl
  · rw [aligned0]; decide +kernel
  · rw [aligned1]; decide +kernel
  · rw [aligned2]; decide +kernel
  rw [aligned3]; decide +kernel

theorem radial_forbidden (i : Fin 4) (hi : i.val < 2) :
    edgeVolume (cloud i) (raised i) (flags 1) ≠ 0 := by
  apply veto point23 point23_char
  change check23 (cloud i) (raised i) (flags 1) ≠ 0
  have he : i = 0 ∨ i = 1 := by omega
  rcases he with rfl|rfl
  · rw [radial0]; decide +kernel
  rw [radial1]; decide +kernel

theorem shared_forbidden (he : N = flags 3 ∨ N = flags 4) :
    edgeVolume (cloud 1) (cloud 0) N ≠ 0 := by
  apply veto point23 point23_char
  change check23 (cloud 1) (cloud 0) N ≠ 0
  rcases he with rfl|rfl
  · rw [shared3]; decide +kernel
  rw [shared4]; decide +kernel

theorem survivors (hf : MatchFace N y t) (hz : edgeVolume y t N = 0) :
    (N = flags 3 ∨ N = flags 4) ∧ y = cloud 0 ∧ t = wide := by
  rcases hf with ⟨rfl,i,rfl,rfl⟩|⟨rfl,i,hi,rfl,rfl⟩|⟨hn,h⟩
  · exact (aligned_forbidden i hz).elim
  · exact (radial_forbidden i hi hz).elim
  rcases h with he|⟨rfl,rfl⟩
  · exact ⟨hn,he⟩
  exact (shared_forbidden hn hz).elim

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
