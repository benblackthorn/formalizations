module

public import ConductorDescent.Interval.Small.SeptetHighSeven
public import ConductorDescent.Interval.Small.SeptetBlocks
import ConductorDescent.Interval.Small.SeptetHighFive
import ConductorDescent.SmallNorm.LagProduct

/-!
# Only the first layer can occur on seven sites
-/

public section

namespace ConductorDescent.Interval.Small.Septet

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}


theorem high_five (hk : 0 < k) (n : Fintype.card G = 7)
    (pair : (A,B) ∈ legendrePairs k G) (l : Row k A) (r : Row k B)
    (h : Pattern k 5 A B) (lay : Layer 5 m A B) (fd : 5 ∣ m) : False := by
  obtain ⟨t, ne, hit⟩ := three_hits hk n pair.1 pair.2.1 l r
  obtain ⟨_, a, ha, b, hb, c, hc, d, hd, eq⟩ := h t ne
  rw [show 10 - 5 = 5 by decide] at eq
  have prod := two_labels (lag_product hk pair.1 pair.2.1 t) (lay.powers t) eq
  obtain ⟨am, bm⟩ := caught hk hc hd hit lay.1 eq prod
  obtain ⟨cm, dm⟩ := both_move lay.1 fd eq am bm
    (lay.moves hk n pair l r (by decide) (by decide) fd fd ne)
  have few := fifth_few hk ha hb fd eq cm dm
  rw [corrected_count] at few
  rcases l with l|l
  · rcases r with r|r
    · exact cannot_fit (t := t) hk n pair l r lay fd hc cm
        (fun _ hz => by rw [eq]; simp [hz])
    have := fifth_overlap (A := B) hk n pair.2.1 r t
    omega
  have := fifth_overlap (A := A) hk n pair.1 l t
  omega

theorem pentagon_layer (hk : 0 < k) (n : Fintype.card G = 7)
    (pair : (A,B) ∈ legendrePairs k G) (l : Row k A) (r : Row k B)
    (h : Pattern k 5 A B) : ∃ m, Layer 5 m A B ∧ ¬5 ∣ m := by
  obtain ⟨m, _, lay⟩ := choose hk pair.1 pair.2.1 (by decide : Nat.Prime 5)
    (by decide : 0 < 3) (by decide) (by decide)
  exact ⟨m, lay, high_five hk n pair l r h lay⟩

theorem heptagon_layer (hk : 0 < k) (dv : 3 ∣ k) (n : Fintype.card G = 7)
    (pair : (A,B) ∈ legendrePairs k G) (l : Row k A) (r : Row k B)
    (h : Pattern k 7 A B) : ∃ m, Layer 7 m A B ∧ ¬7 ∣ m := by
  obtain ⟨m, d, lay⟩ := choose hk pair.1 pair.2.1 (by decide : Nat.Prime 7)
    (by decide : 0 < 15) (by decide) (by decide)
  exact ⟨m, lay, high_seven hk dv n pair l r h lay ((by decide : 5 ∣ 15).trans d)⟩

end ConductorDescent.Interval.Small.Septet
