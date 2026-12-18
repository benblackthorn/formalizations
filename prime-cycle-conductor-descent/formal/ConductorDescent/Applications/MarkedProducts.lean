module

public import ConductorDescent.Applications.MarkedRows
import ConductorDescent.Applications.CriticalProducts
import ConductorDescent.Applications.SlotDivisibility

/-!
# An isolated product on each side

When each row contributes one product to a difference, compare
the total number of edges with five times the minimum support
of either table. The two small cases of mass 65 violate this
strict inequality on opposite sides.
-/

public section

namespace ConductorDescent

variable {A B : CyclicTime 29 → ℂ} {L : ℕ} {ζ : ℂ} {u v : Fin 6 → Fin 25}

/-- Ordered pairs of occupied labels at the given digit difference. -/
@[expose]
def digitProducts (u : Fin 6 → Fin 25) (d : Fin 25) : Finset (Fin 25 × Fin 25) :=
  let S := Finset.univ.image u
  (S ×ˢ S).filter fun p => p.1 - p.2 = d

theorem MarkedRow.products (h : MarkedRow A L ζ u) (hζ : IsPrimitiveRoot ζ 25)
    (d : Fin 25) :
    blockBin A L (SharpData.phase ζ d) = (digitProducts u d).image
      (fun p => (SharpData.phase ζ p.1, SharpData.phase ζ p.2)) :=
  SharpData.digit_bin hζ (h.labels hζ) d

theorem isolated_products (hp : SplitPair 6 A B) (hl : 5 ∣ L) (hζ : IsPrimitiveRoot ζ 25)
    (ha : MarkedRow A L ζ u) (hb : MarkedRow B L ζ v)
    {d i j k m : Fin 25} (hd : d ≠ 0) (hu : digitProducts u d = {(i, j)})
    (hv : digitProducts v d = {(k, m)}) :
    let a := blockCard u i
    let b := blockCard u j
    let c := blockCard v k
    let e := blockCard v m
    (2 ≤ a → 2 ≤ b → a + b ≤ 16 → (a + b - 1) * 5 < a * b + c * e) ∧
    (2 ≤ c → 2 ≤ e → c + e ≤ 16 → (c + e - 1) * 5 < a * b + c * e) := by
  let f := SharpData.phase ζ
  have h₁ : blockBin A L (f d) = {(f i, f j)} := by
    rw [ha.products hζ, hu, Finset.image_singleton]
  have h₂ : blockBin B L (f d) = {(f k, f m)} := by
    rw [hb.products hζ, hv, Finset.image_singleton]
  have hh (t : ZMod 29) :
      5 ∣ differenceCount (physicalBlock A L (f i)) (physicalBlock A L (f j)) t +
        differenceCount (physicalBlock B L (f k)) (physicalBlock B L (f m)) t := by
    obtain ⟨t, rfl⟩ := neg_surjective t
    rw [← singleton_bin h₁ t, ← singleton_bin h₂ t]
    exact physical_bins hp hl _ (SharpData.phase_nonzero hζ hd)
  dsimp only
  rw [← ha.card hζ, ← ha.card hζ, ← hb.card hζ, ← hb.card hζ]
  refine ⟨fun h h' hr => critical_products h h' hr hh, fun h h' hr => ?_⟩
  rw [add_comm (_ * _) (_ * _)]
  exact critical_products h h' hr (fun t => by rw [add_comm]; exact hh t)

/-- The first marked class has a 5 by 5 and a 4 by 10 table. -/
theorem no_four_ten (hp : SplitPair 6 A B) (hl : 5 ∣ L) (hζ : IsPrimitiveRoot ζ 25)
    (ha : MarkedRow A L ζ ![0, 1, 3, 7, 22, 24])
    (hb : MarkedRow B L ζ ![0, 1, 7, 15, 15, 18]) : False :=
  (by decide : ¬ _)
    (isolated_products (d := 10) (i := 7) (j := 22) (k := 0) (m := 15)
      hp hl hζ ha hb (by decide) (by decide) (by decide))

/-- The second marked class has a 5 by 9 and a 5 by 4 table. -/
theorem no_five_nine (hp : SplitPair 6 A B) (hl : 5 ∣ L) (hζ : IsPrimitiveRoot ζ 25)
    (ha : MarkedRow A L ζ ![0, 0, 1, 3, 8, 19])
    (hb : MarkedRow B L ζ ![0, 1, 3, 6, 8, 17]) : False :=
  (by decide : ¬ _)
    (isolated_products (d := 1) (i := 1) (j := 0) (k := 1) (m := 0)
      hp hl hζ ha hb (by decide) (by decide) (by decide))

end ConductorDescent
