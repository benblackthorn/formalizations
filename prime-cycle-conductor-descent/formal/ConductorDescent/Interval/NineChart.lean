module

public import ConductorDescent.Interval.NineQuotients

/-!
# Two time digits for a quotient of order nine

Choose a section over the first digit using powers of
a lift of one. The cube of this lift belongs to the
kernel. Its coordinate gives the carry, including
the possibility that the carry is zero.
-/

public section

namespace ConductorDescent.Interval.Nine

universe u v

/-- Coefficients and high time digits over the prime field. -/
abbrev F := ZMod 3

/-- The high digit correction when subtracting two low digits. -/
@[expose]
def debt (c : F) (x y : Fin 3) : F := if x < y then -c else 0

variable {H : Type v} [CommGroup H]

/-- Coordinates adapted to the given order-three quotient. -/
structure Chart (π : H →* Three) where
  /-- A bijection from the two digits to the time group. -/
  cell : Fin 3 × F ≃ H
  /-- High digit of the cube of the chosen lift. -/
  carry : F
  base : cell (0,0) = 1
  tag : ∀ x u, π (cell (x,u)) = .ofAdd x
  difference : ∀ x y u v, cell (x,u) * (cell (y,v))⁻¹ =
    cell (x-y,u-v + debt carry x y)

variable {π : H →* Three}

private theorem low (t : H) (h : π t = .ofAdd 1) (x : Fin 3) :
    π (t^x.val) = .ofAdd x := by
  rw [map_pow,h]
  fin_cases x <;> rfl

private theorem change (t : H) (k : Multiplicative F →* H)
    (c : F) (cube : k (.ofAdd c) = t^3) (x y : Fin 3) :
    t^(x-y).val * k (.ofAdd (debt c x y)) * t^y.val = t^x.val := by
  rw [mul_right_comm,← pow_add]
  have sub : (x-y).val + y.val = if x < y then x.val + 3 else x.val :=
    (by decide : ∀ i j : Fin 3, (i-j).val + j.val =
      if i < j then i.val + 3 else i.val) x y
  rw [sub,debt]
  split
  · rw [pow_add,← cube,ofAdd_neg,map_inv,mul_inv_cancel_right]
  rw [ofAdd_zero,map_one,mul_one]

variable [Fintype H]

theorem chart (n : Fintype.card H = 9) (onto : Function.Surjective π) :
    Nonempty (Chart π) := by
  have h := π.ker.card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π onto).toEquiv,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card (α := Three),n,
    Fintype.card_multiplicative,Fintype.card_fin] at h
  have size : Nat.card (Multiplicative F) = 3 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_multiplicative,ZMod.card]
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let e := mulEquivOfPrimeCardEq size (show Nat.card π.ker = 3 by omega)
  let k := π.ker.subtype.comp e.toMonoidHom
  obtain ⟨t,ht⟩ := onto (.ofAdd 1)
  have cube : t^3 ∈ π.ker := by
    rw [MonoidHom.mem_ker,map_pow,ht]
    rfl
  obtain ⟨d,hd⟩ := e.surjective ⟨_,cube⟩
  have eq : k (.ofAdd d.toAdd) = t^3 := congrArg Subtype.val hd
  let P := fun w : Fin 3 × F => t^w.1.val * k (.ofAdd w.2)
  have tag (x : Fin 3) (u : F) : π (P (x,u)) = .ofAdd x := by
    have ker : π (k (.ofAdd u)) = 1 := (e (.ofAdd u)).property
    unfold P
    rw [map_mul,low t ht,ker,mul_one]
  have inj : Function.Injective P := by
    rintro ⟨x,u⟩ ⟨y,v⟩ a
    have same := congrArg π a
    rw [tag,tag] at same
    have xy : x = y := congrArg Multiplicative.toAdd same
    subst y
    have uv := mul_left_cancel a
    have q : e (.ofAdd u) = e (.ofAdd v) := Subtype.ext uv
    exact Prod.ext rfl (congrArg Multiplicative.toAdd (e.injective q))
  have bij : Function.Bijective P :=
    (Fintype.bijective_iff_injective_and_card P).mpr ⟨inj,by
      rw [Fintype.card_prod,Fintype.card_fin,ZMod.card,n]⟩
  refine ⟨Equiv.ofBijective P bij,d.toAdd,?_,tag,?_⟩
  · change t^0 * k 1 = 1
    rw [pow_zero,map_one,mul_one]
  intro x y u v
  change P (x,u) * (P (y,v))⁻¹ = P (x-y,u-v + debt d.toAdd x y)
  apply mul_right_cancel (b := P (y,v))
  rw [inv_mul_cancel_right]
  unfold P
  dsimp only
  rw [ofAdd_add,map_mul,ofAdd_sub,map_div]
  have step := change t k d.toAdd eq x y
  calc
    _ = t^(x-y).val * k (.ofAdd (debt d.toAdd x y)) * t^y.val * k (.ofAdd u) :=
      congrArg (· * k (.ofAdd u)) step.symm
    _ = _ := by
      rw [mul_comm (_/_),← mul_assoc _ _ (_/_),mul_mul_mul_comm,div_mul_cancel]

end ConductorDescent.Interval.Nine
