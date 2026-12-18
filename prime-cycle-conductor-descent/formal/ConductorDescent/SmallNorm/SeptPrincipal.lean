module

public import ConductorDescent.SmallNorm.SeptMinimal
import ConductorDescent.SmallNorm.SeptChoice
public import ConductorDescent.SmallNorm.SeptAlignment
import ConductorDescent.SmallNorm.SeptPanels

/-!
# The principal congruence in the presence of seven

Choose a common direction, then a common set of lag coordinates.
All three contrasts are complementary in those coordinates. The
validated comparisons imply the same for the principal columns,
including the two corrections.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

open Boundary

universe u

variable {G : Type u} [Group G] [Fintype G] {e : Fin 10 ≃ G} {d : Bool}
  {k : ℕ} {A B : G → ℂ}

theorem principal_clock (odd : Odd k) (three : 3 ∣ k) (seven : 7 ∣ k)
    (c : Clock d e) (left : Inventory k (rowBag A)) (right : Inventory k (rowBag B))
    (h : Uniform A B) (all : Complete d) :
    ∃ f : Fin 10 ≃ G, Clock d f ∧ ∀ x y : G,
      Balanced 1 (ratios (based f x A) d 1) (ratios (based f y B) d 1) := by
  obtain ⟨x, g, m, H, w, u, a, sp, hp⟩ := minimal_word c odd three left all
  obtain ⟨y, k', n, K, v, t, b, sq, hq⟩ := minimal_word c odd three right all
  have member (i : Fin 3) : arm i ∈ roots k := letter_of_dvd seven (seventh i)
  choose l ls using fun i => route_for a (member i) (arm_cube i)
  choose r rs using fun i => route_for b (member i) (arm_cube i)
  obtain ⟨i, x0, y0⟩ := first_choice a b hp hq ls rs
  obtain ⟨j, z, ij, iz, jz⟩ := (by decide : ∀ i : Fin 3, ∃ j z, i ≠ j ∧ i ≠ z ∧ j ≠ z) i
  have p := read_loops d a sp
  have q := read_loops d b sq
  have pa (i) := read_gather d a sp (ls i).select
  have qb (i) := read_gather d b sq (rs i).select
  obtain ⟨g', good⟩ := chosen d (delta (record d w) (l i))
  obtain ⟨h', same⟩ := align_clocks e g k' g'
  have link (j : Fin 3) := matched h (changed c g) (changed c k') same (seventh j) (arm_ne j)
    p q (pa j) (qb j)
  obtain ⟨_, _, x1⟩ := delta_packed p (pa i)
  obtain ⟨_, _, y1⟩ := delta_packed q (qb i)
  have next := good.transfer x1 y1 (link i)
  have sum := agreement (panel good x0) (panel next y0) (three_routes a ls ij iz jz)
    (three_routes b rs ij iz jz) (link i) (link j) (link z)
  have ok := recover_principal (changed c g) (changed c k') same p q sum
  have final := changed (changed c k') h'
  refine ⟨_, final, fun u v => ?_⟩
  rw [starting_site final A 1 u x, starting_site final B 1 v y]
  exact ok

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
