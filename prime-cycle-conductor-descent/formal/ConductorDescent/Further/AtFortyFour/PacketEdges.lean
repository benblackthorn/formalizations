module

public import ConductorDescent.Further.AtFortyFour.NoPart
public import ConductorDescent.Further.AtFortyFour.Packet
public import ConductorDescent.Further.AtFortyFour.Intersections

/-!
# Grouping the edges of a packet

An active difference that identifies an ordered pair of classes
makes their translates orthogonal. Two possible pairs give the
sum of the two correlations instead.
-/

public section

namespace ConductorDescent.FortyFour

open MonoidAlgebra Finset

variable {p n m : ℕ} {G : Type*} [Fintype G] [CommGroup G]

/-- The exponent of the higher row at a site, reduced modulo the packet modulus `m`. -/
@[expose]
def label (H : Higher p n G) (m : ℕ) (x : G) : ZMod m := (H.high x).val

/-- A difference class modulo `m` containing no multiple of `p`. -/
@[expose]
def Active (p : ℕ) (s : ZMod m) : Prop :=
  ∀ a : ℕ, p ∣ a → (a : ZMod m) ≠ s

variable (H : Higher p n G) (U V W : G → Prop) [DecidablePred U] [DecidablePred V]
    [DecidablePred W]

private theorem edge_sum (t : G) :
    (part H U * adj (part H V)).coeff t =
      ∑ i, (if U i ∧ V (i*t⁻¹) then
        powerRow H.root H.high i * star (powerRow H.root H.high (i*t⁻¹)) else 0) := by
  rw [read_convolution]
  apply Finset.sum_congr rfl
  intro i _
  rw [read_adj, mul_inv_rev, inv_inv, mul_comm t⁻¹]
  by_cases a : U i <;> by_cases b : V (i*t⁻¹) <;> simp [part, read_direct, powerRow, a, b]

theorem one_edge (hm : m ∣ p ^ (n+1)) {s : ZMod m} (hs : Active p s)
    (eq : ∀ i j, label H m i - label H m j = s ↔ U i ∧ V j) :
    part H U * adj (part H V) = 0 := by
  apply MonoidAlgebra.ext
  ext t
  rw [edge_sum]
  refine Eq.trans ?_ (packet H hm s hs t⁻¹)
  apply Finset.sum_congr rfl
  intro i _
  exact if_congr (eq _ _).symm rfl rfl

theorem two_edges (hm : m ∣ p ^ (n+1)) {s : ZMod m} (hs : Active p s)
    (dis : ∀ i, U i → ¬V i)
    (eq : ∀ i j, label H m i - label H m j = s ↔ (U i ∧ V j) ∨ (V i ∧ W j)) :
    part H U * adj (part H V) + part H V * adj (part H W) = 0 := by
  apply MonoidAlgebra.ext
  ext t
  rw [coeff_add, add_apply, edge_sum, edge_sum, ← sum_add_distrib]
  refine Eq.trans ?_ (packet H hm s hs t⁻¹)
  apply Finset.sum_congr rfl
  intro i _
  have e := eq i (i*t⁻¹)
  unfold label at e
  by_cases a : U i
  · simp [e, a, dis _ a]
  · simp [e, a]

theorem size_label (hm : m ∣ p ^ (n+1)) {s : ZMod m} (hs : s ≠ 0) :
    p ∣ (univ.filter fun x => label H m x = s).card := by
  let f : ℕ → ZMod p := fun a => if (a : ZMod m) = s then 1 else 0
  have rule (e : Option G → ℕ) (h : ∑ i, H.root ^ e i = 0) :
      ∑ i, f (e i) = 0 := by
    have hq : m ∣ p ^ (n+2) := hm.trans (pow_dvd_pow _ (by omega))
    refine transfer_prime_power H.prime H.primitive f ?_ ?_ e h
    · intro a
      have ha : ((a % p ^ (n+2) : ℕ) : ZMod m) = a :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_mod_of_dvd _ hq)
      simp [f, ha]
    intro a _
    have hd := (ZMod.natCast_eq_zero_iff _ _).mpr hm
    simp only [f, Nat.cast_add, Nat.cast_mul, hd, zero_mul, add_zero, Finset.sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, ZMod.natCast_self]
  have h := transfer_row H.pair.2.2 (fun x => (H.high x).val) (ζ := H.root)
    (fun _ => rfl) f rule
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [f, Nat.cast_zero, ite_eq_right (Ne.symm hs), zero_add, sum_boole] at h
  exact h

end ConductorDescent.FortyFour
