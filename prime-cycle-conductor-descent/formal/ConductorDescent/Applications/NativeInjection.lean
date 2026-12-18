module

public import ConductorDescent.Applications.NativeRecovery

/-!
# Recovering the representative

The zero class determines the shift. A reversal left after that
would require the smaller zero mask to equal the larger one.
-/

public section

namespace ConductorDescent.Nineteen

private theorem directions_eq {u v : Word} {s r : Bool}
    (hu : Canonical u) (hv : Canonical v) (hs : s ∈ directions u) (hr : r ∈ directions v)
    (he : reflect u s = reflect v r) : u = v ∧ s = r := by
  cases s <;> cases r
  · exact ⟨he, rfl⟩
  · change u = reverse v at he
    have h := hu.2.2.1
    rw [he, reverse_reverse] at h
    exact (Nat.not_lt_of_ge h (dir_lt hr)).elim
  · change reverse u = v at he
    have h := hv.2.2.1
    rw [← he, reverse_reverse] at h
    exact (Nat.not_lt_of_ge h (dir_lt hs)).elim
  refine ⟨?_, rfl⟩
  change reverse u = reverse v at he
  rw [← reverse_reverse u, he, reverse_reverse]

private theorem place_eq {u v : Word} {a c d : ZMod 19} {s r b : Bool}
    (hu : Canonical u) (hv : Canonical v) (ha : a ≠ 0)
    (he : place u a c b s = place v a d b r) :
    c = d ∧ reflect u s = reflect v r := by
  have h₃ : (3 : ZMod 19) ≠ 0 := by decide
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  have hc : c = d := by
    have h := congrArg (fun w => centre w 0) he
    change centre (place u a c b s) 0 = centre (place v a d b r) 0 at h
    rw [centre_place hu.1 hu.2.1 ha, centre_place hv.1 hv.2.1 ha] at h
    exact mul_left_cancel₀ h₃ h
  subst d
  refine ⟨rfl, ?_⟩
  funext j
  have h := congrArg (undo b) (congrFun he (j/a+c))
  simp only [place, undo_letter, add_sub_cancel_right, mul_div_cancel₀ _ ha] at h
  exact h

theorem seated_injective {u v : Word} {w z : Coordinates}
    (hu : Canonical u) (hv : Canonical v) (hw : w ∈ seats u) (hz : z ∈ seats v)
    (he : seated u w = seated v z) : u = v ∧ w = z := by
  have hm := same_multipliers hu hv hw hz (fun d => by rw [he])
  obtain ⟨⟨a, b⟩, c, s⟩ := w
  obtain ⟨⟨a', b'⟩, d, r⟩ := z
  change (a, b) = (a', b') at hm
  cases hm
  have ha : a ≠ 0 := seat_ne hw
  obtain ⟨hc, he'⟩ := place_eq hu hv ha he
  obtain ⟨h, hs⟩ := directions_eq hu hv (seat_labels hw).2 (seat_labels hz).2 he'
  dsimp only at hc hs
  exact ⟨h, by rw [hc, hs]⟩

theorem seated_flat {u : Word} {w : Coordinates} (hu : Canonical u)
    (hw : w ∈ seats u) : Flat (seated u w) :=
  hu.1.place (seat_ne hw) _ _ _

theorem Paired.original {u v : Word} {w z : Coordinates}
    (h : Paired (seated u w) (seated v z)) (hu : Canonical u) (hv : Canonical v)
    (hw : w ∈ seats u) (hz : z ∈ seats v) : Paired u v := by
  have he := same_multipliers hu hv hw hz h.linear
  have ha : w.1.1 ≠ 0 := seat_ne hw
  unfold seated at h
  rw [← he] at h
  exact h.undo_placement ha

end ConductorDescent.Nineteen
