module

public import RFT31HalfTrace
public import RFT31PacketPrinted

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

open CongruenceTorus AnchorSlot

variable {u t ω : ℂ} {i : Fin 29} {b : Bool} {p m r : ℕ}

theorem packed_narrow (hu : IsPrimitiveRoot u 3) (p : ℕ) : narrow 0 2 (raised p u) := by
  have hh := reindex (s := 0) (c := start p u) ⟨by decide, sixth hu p⟩ (bounds p)
  rwa [same_chart] at hh

theorem packed_tests (hu : IsPrimitiveRoot u 3) (i : Fin 29) :
    tested 0 (raised (ordered i).1 u) (raised (ordered i).2 u) := by
  intro z hz
  have hn := ShortRelation.nonzero (period_pos 0) hz
  have he := legal hu (complete i) hn
  unfold Indexed.mating at he ⊢
  rw [unshift _ _ hn, unshift _ _ hn] at he
  exact he

theorem real_anchors (hu : IsPrimitiveRoot u 3) (hw : IsPrimitiveRoot ω 26) (ht : t ≠ 0)
    (i : Fin 29) (b : Bool) : Amplitude.anchors ω (atPhase (raised (word i b) u) t) := by
  have H := (six_to_all hw (packed_narrow hu _) (packed_narrow hu _)
    (packed_tests hu i)).1 t ht
  cases b
  · exact H.2.1
  · exact H.2.2

theorem signed_pins (hu : IsPrimitiveRoot u 3) (hw : IsPrimitiveRoot ω 26) (ht : t ≠ 0)
    (i : Fin 29) (b : Bool) : pinned ω (lag (member i b u t)) 1 := by
  obtain ⟨h0, h13⟩ := real_anchors hu hw ht i b
  refine ⟨?_, ?_, ?_⟩
  · have hne (j : Label) : member i b u t j ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (hu.ne_zero (by decide))) (zpow_ne_zero _ ht)
    simp [lag, fun j => div_self (hne j), ZMod.card]
  · rw [member, unshift _ _ ht]
    exact h0
  · rw [member, unshift _ _ ht]
    change profile ω (atPhase (raised (word i b) u) t) (Amplitude.middle 26) = 27*1
    rw [h13]
    norm_num

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard
