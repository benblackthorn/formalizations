module

public import RFT41CaptureLimit
public import RFT41CapturePolynomial
public import RFAllRootsConservation
import Mathlib.Topology.NhdsWithin

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Filter Topology Decone Loss Deletion Compactness Fibre Escape
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)

/-- Pairs of parameter values and critical points for the deletion pencil. -/
abbrev live := {q : ℂ × E | critical L (weights P d q.1) q.2}

theorem local_window (hd : rows L (Finset.univ.erase d) = ⊤)
    (hj : P.j ≠ d) (hn : L d ≠ 0) {U : Set (P.J → ℂ)} (hU : IsOpen U)
    (hc : solutions (ProductPencil.centre P d) ⊆ U) (u : E) (hu : u ∈ unitSet E) :
    ∀ᶠ q in 𝓝 ((0 : ℂ), u),
      critical L (weights P d q.1) q.2 → reading P d q.1 q.2 ∈ U := by
  refine (eventually_nhdsWithin_iff (a := ((0 : ℂ), u)) (s := live P d)
    (p := fun q => reading P d q.1 q.2 ∈ U)).mp ?_
  let l := 𝓝[live P d] ((0 : ℂ), u)
  by_cases hl : l.NeBot
  · let : l.NeBot := hl
    have he : Tendsto Prod.fst l (𝓝 0) := continuous_fst.continuousWithinAt.tendsto
    have hz : Tendsto Prod.snd l (𝓝 u) := continuous_snd.continuousWithinAt.tendsto
    have ho : ∀ᶠ q in l, q ∈ live P d := self_mem_nhdsWithin
    have ha : Approach L (base d P.j) u l (weights P d ∘ Prod.fst) Prod.snd :=
      of_norm L ((pencil_tendsto (base d P.j) (pulse d P.j)).comp he) hz ho
    obtain ⟨v, hv⟩ := choose_test d hn
    have h := converge P d hd hj hv (unit_ne hu) ha
    have hs : atLimit P d v u ∈ solutions (ProductPencil.centre P d) :=
      close_rows (H := increment P d) he h (ho.mono fun _ hq => reading_solves P d hj hq)
    exact h.eventually (hU.eventually_mem (hc hs))
  · rw [show 𝓝[live P d] ((0 : ℂ), u) = ⊥ from not_neBot.mp hl]
    exact eventually_bot

/-- All nearby points of the one-coordinate pencil are captured. -/
theorem captures (hd : rows L (Finset.univ.erase d) = ⊤)
    (hj : P.j ≠ d) (hn : L d ≠ 0) :
    AllRoots.Captures (ProductPencil.centre P d) (increment P d) := by
  intro U hU hc
  have hb : ∀ᶠ ε : ℂ in 𝓝 0, ∀ z ∈ unitSet E,
      critical L (weights P d ε) z → reading P d ε z ∈ U :=
    unit_compact.eventually_forall_of_forall_eventually
      (P := fun ε z => critical L (weights P d ε) z → reading P d ε z ∈ U)
      (local_window P d hd hj hn hU hc)
  filter_upwards [hb.filter_mono nhdsWithin_le_nhds, away_event] with ε hε he
  change solutions (moving P d ε) ⊆ U
  rw [image_sphere P d hj he]
  rintro _ ⟨z, hz, rfl⟩
  exact hε z hz.1 hz.2

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
