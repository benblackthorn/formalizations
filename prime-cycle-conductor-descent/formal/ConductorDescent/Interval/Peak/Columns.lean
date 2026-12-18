module

public import ConductorDescent.Interval.Peak.Full
import ConductorDescent.Interval.CrossTotals

/-!
# Two products with just one short factor
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Uneven

/-- A column of two sets, with the rows kept separate. -/
structure Column (G : Type u) where
  /-- Sites at the chosen endpoint of the first transition. -/
  a : Finset G
  /-- Sites at the chosen endpoint of the second transition. -/
  b : Finset G

namespace Column

variable (X Y : Column G)

/-- Sum of the two transition counts from X to Y at right lag t. -/
@[expose] noncomputable def entry (t : G) : ℕ :=
  cuts X.a Y.a t + cuts X.b Y.b t

omit [Fintype G] in
theorem inv (t : G) : Y.entry X t⁻¹ = X.entry Y t := by
  rw [entry,entry,cuts_inv,cuts_inv]

theorem total : ∑ t, X.entry Y t = X.a.card * Y.a.card + X.b.card * Y.b.card := by
  unfold entry
  rw [sum_add_distrib,cuts_sum,cuts_sum]

theorem diag : X.entry X 1 = X.a.card + X.b.card := by
  have h := cross_add_overlap X.a 1
  have g := cross_add_overlap X.b 1
  rw [cross_one,zero_add] at h g
  rw [entry,h,g]

variable {X Y}

theorem bound (hp : 0 < p) (n : Fintype.card G = 4*p-1)
    (mass : (∑ t, Y.entry X t) + p = 2*p*p)
    (bin : ∀ t, Y.entry X t = 0 ∨ Y.entry X t = p) {t : G} (nt : t ≠ 1) :
    X.entry X t + p ≤ X.a.card + X.b.card := by
  let K := univ.filter (fun g => Y.entry X g = p)
  have e (g : G) : g ∈ K ↔ Y.entry X g = p := by simp [K]
  have b (g : G) : Y.entry X g = if g ∈ K then p else 0 := by
    split
    · exact (e g).mp (by assumption)
    exact (bin g).resolve_right (mt (e g).mpr (by assumption))
  rw [sum_congr rfl (fun g _ => b g),← sum_filter] at mass
  simp only [sum_const,filter_mem_eq_inter,univ_inter,nsmul_eq_mul,Nat.cast_id] at mass
  have size : K.card + 1 = 2*p := by
    apply Nat.eq_of_mul_eq_mul_right hp
    rw [add_mul,one_mul,mass]
  have cop : K.card.Coprime (Fintype.card G) := by
    have d : K.card.gcd (Fintype.card G) ∣ 2 * K.card :=
      (Nat.gcd_dvd_left _ _).trans (dvd_mul_left _ _)
    have g := Nat.gcd_dvd_right K.card (Fintype.card G)
    rw [show Fintype.card G = 2*K.card + 1 by omega] at g
    rw [show Fintype.card G = 2*K.card + 1 by omega] at d
    rw [show Fintype.card G = 2*K.card + 1 by omega]
    exact Nat.dvd_one.mp ((Nat.dvd_add_right d).mp g)
  obtain ⟨g,hg⟩ := card_pos.mp (cross_pos cop nt)
  obtain ⟨m,o⟩ := mem_filter.mp hg
  have yes := b g
  rw [ite_eq_left m,← inv] at yes
  have no := b (g*t)
  rw [ite_eq_right (mem_compl.mp o),← inv,mul_inv_rev] at no
  unfold entry at no yes ⊢
  have l := cuts_le_cross_of_eq_zero (S := X.a) (T := Y.a) (t := t) (g := g⁻¹) (by omega)
  have r := cuts_le_cross_of_eq_zero (S := X.b) (T := Y.b) (t := t) (g := g⁻¹) (by omega)
  have := cross_add_overlap X.a t
  have := cross_add_overlap X.b t
  omega

end Column

/-- One product has a short source. The other has two full factors. -/
structure Data (p : ℕ) (X Y : Column G) : Prop where
  short : X.a.card + 1 = p
  other : X.b.card = p
  one : Y.a.card = p
  two : Y.b.card = p
  dvd : ∀ t, p ∣ X.entry Y t

variable {X Y : Column G}

omit [Fintype G] in
theorem Data.binary (d : Data p X Y) (t : G) :
    X.entry Y t = 0 ∨ X.entry Y t = p := by
  have a : cuts X.a Y.a t ≤ X.a.card := card_filter_le _ _
  have b : cuts X.b Y.b t ≤ X.b.card := card_filter_le _ _
  apply cross_small (d.dvd t)
  have := d.short
  have := d.other
  unfold Column.entry
  omega

theorem Data.bounds (hp : 0 < p) (n : Fintype.card G = 4*p-1)
    (d : Data p X Y) {t : G} (nt : t ≠ 1) :
    X.entry X t + 1 ≤ p ∧ Y.entry Y t ≤ p := by
  have mass : (∑ g, X.entry Y g) + p = 2*p*p := by
    rw [Column.total,d.other,d.one,d.two]
    have eq := congrArg (· * p) d.short
    rw [add_mul,one_mul] at eq
    rw [mul_assoc]
    omega
  have mass' : (∑ g, Y.entry X g) + p = 2*p*p := by
    rwa [Column.total,mul_comm Y.a.card,mul_comm Y.b.card,← Column.total]
  have bin (g : G) : Y.entry X g = 0 ∨ Y.entry X g = p := by
    rw [← Column.inv]
    exact d.binary _
  have := Column.bound hp n mass' bin nt
  have := Column.bound hp n mass d.binary nt
  have := d.one
  have := d.two
  have := d.short
  have := d.other
  omega

end Uneven

end ConductorDescent.Interval.Peak
