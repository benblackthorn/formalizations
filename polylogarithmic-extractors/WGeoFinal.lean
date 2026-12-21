module

public import OAITensorPrice
public import WGeoBase

import OAITensorPriceBasic
import WGeoDiscount
import WGeoExact
import WGeoObstruction
import WGeoPack
import WGeoParseval
import WGeoPrice
import WGeoRemote
import WGeoTwist

/-! # The unconditional rectangle bound from the wire obstruction -/

public section
noncomputable section
open Classical OAI.NumberTheory.Transcendence.Tensor Filter

namespace WalshRank.Bridge
namespace Grid

/-- No realization of the charged matrix can violate the Walsh angle bound. -/
theorem forced {A : Type} [AddCommGroup A] [Fintype A]
    (b : Walsh A) (X : PhaseMat A) (s P : ℝ) (hs : 0 < s) (hn : 0 < bits A)
    (hX : TP (rectangle s A) (charged X) P) :
    ‖coeff b X 0 0‖^2 / mass2 (coeff b X) ≤
      (2:ℝ)^((P - (3 + Real.sqrt (1+s^2))*bits A)/(1+s)) := by
  by_contra! hb
  obtain ⟨p,q,d,g,a,C,hp,hq,hd,hadd,hg,ha,hC,hev⟩ :=
    discounted_crossings b X s P hs hn hX hb
  obtain ⟨P',Q,D,hr⟩ := remote p q d hp hq hd (g/(4*bits A)) (by positivity)
  obtain ⟨m₀,hm⟩ := Filter.eventually_atTop.1 hev
  obtain ⟨r₀,hr₀⟩ := exists_nat_ge (4*dist P' Q*bits A/g)
  let C' := max C (10*bits A+2)
  refine no_grid_discount (links P' Q D A) C' ha (g:=g/2) (by positivity) ?_
  refine ⟨m₀+r₀+1, ?_⟩
  intro r m hrmin hrm
  have : NeZero r := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  obtain ⟨f,hf,hgood,hbad,lo,hi⟩ := hm m (by omega)
  obtain ⟨σ,hσ⟩ := choose_twist hrm (b.repeat m) f hgood hbad
  have hcontrol : 4*dist P' Q*bits A ≤ g*r := by
    rw [mul_comm g]
    exact (div_le_iff₀ hg).mp (hr₀.trans (Nat.cast_le.mpr (by omega)))
  let W := links P' Q D A
  let z (e : Cell r → Bool) (x : Fin r × Fin m → W.Index) :=
    run (b.repeat m) (branch (b.repeat m) f σ e)
      (pack (P:=P') (Q:=Q) (D:=D) (A:=A) x)
  let price (e : Cell r → Bool) := (bulk P' Q D * bits A - g/2)*r*m + C*m/r*bad e
  refine ⟨Fin r × Fin m, Cell r → Bool, inferInstance, inferInstance,
    inferInstance, inferInstance, z, price, bad, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp [bits_fun, Cell, sq]
  · intro e
    let : Fintype (Board (Fin m → A) r) := instFintypeProd _ _
    exact (price_pattern p q d P' Q D hadd g C hn (hr r) hcontrol
      (b.repeat m) f lo hi σ e).pull (pack_local P' Q D A r m)
  · intro x
    exact (grid_exact (b.repeat m) f (by
      intro i j
      rw [hf i j]
      split <;> simp_all only) σ (pack (P:=P') (Q:=Q) (D:=D) (A:=A) x)).trans
        (pack_identity P' Q D A r m x)
  · intro e
    rw [links_cost]
    dsimp [price]
    gcongr
    exact le_max_left _ _
  · intro e x
    apply (hσ e (pack (P:=P') (Q:=Q) (D:=D) (A:=A) x)).trans
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    gcongr
    exact le_max_right _ _

end Grid

theorem charged_test : ChargedTest := by
  intro n X s P hn _ hs hX
  rw [cosSq_coeff, ← bits_word n]
  exact Grid.forced (wordWalsh n) X s P hs (by rw [bits_word]; positivity) hX

end WalshRank.Bridge
