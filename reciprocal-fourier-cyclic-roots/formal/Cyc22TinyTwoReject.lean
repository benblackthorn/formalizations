module

public import Cyc22TinyTwoCells
public import Cyc22TinyPlaceRoot

public section

noncomputable section
namespace Cyc22Tiny11.TwoHits
open scoped BigOperators Classical

variable {K L : Type} [Field K] [Field L] {w : L} {p : F → Bool}
  {a b c : F} {C : Fin 3 → L} {H : F → Prop}

attribute [local instance] Cyc22Tiny11.primeFactTwo

private theorem sub_right_injective_at {u v l : F} (h : u-l = v-l) : u = v := by
  calc
    _ = u-l+l := (sub_add_cancel u l).symm
    _ = v := by rw [h,sub_add_cancel]

theorem hole_signs (P : Place K) (e : ℤ →+* L) (inj : Function.Injective e)
    (r : ℤ →+* K) (eq : Equations w p a b c C H) (split : SplitMask p)
    (ab : a ≠ b) (ac : a ≠ c) (cb : c ≠ b)
    (out : ∀ l, H l → a ≠ l ∧ b ≠ l ∧ c ≠ l) :
    ∀ l, H l → Signs a b c l := by
  obtain ⟨Q,common⟩ := common_test P e inj r eq
  intro l hl
  obtain ⟨al,bl,cl⟩ := out l hl
  have na := sub_ne_zero.mpr al
  have nb := sub_ne_zero.mpr bl
  have nc := sub_ne_zero.mpr cl
  have bc := same_mask Q nb nc (common l hl)
  have real_bc := mask_value w nb nc bc
  have diff : (value w p (a-l) - value w p (b-l)) * C 0 = 0 := by
    calc
      _ = moment w p a b c C l - value w p (b-l) * (C 0 + C 1 + C 2) := by
        unfold moment
        rw [← real_bc]
        ring
      _ = 0 := by rw [eq.holes l hl,eq.mean,mul_zero,sub_zero]
  have real_ab := sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_right eq.solo)
  exact key_signs split na nb nc
    (fun h => ab (sub_right_injective_at h)) (fun h => cb (sub_right_injective_at h))
    (fun h => ac (sub_right_injective_at h))
    (source_mask P e inj r eq.period eq.live na nb real_ab) (fun j => (bc j).symm)

/-- The inverse-equation cut. No supplied place, exact-rank certificate,
    scalar embedding, irreducibility proof or complex-to-binary ring map. -/
theorem impossible [CharZero L] (eq : Equations w p a b c C H) (split : SplitMask p)
    (ab : a ≠ b) (ac : a ≠ c) (cb : c ≠ b)
    (out : ∀ l, H l → a ≠ l ∧ b ≠ l ∧ c ≠ l)
    {i j k : F} (hi : H i) (hj : H j) (hk : H k)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : False := by
  obtain ⟨P⟩ := binary_place
  have inj : Function.Injective (Int.castRingHom L) := by
    intro x y h
    change (x : L) = (y : L) at h
    exact Int.cast_injective h
  have signs := hole_signs P (Int.castRingHom L) inj
    (Int.castRingHom (AlgebraicClosure (ZMod 2))) eq split ab ac cb out
  exact three_impossible ab ac cb ij ik jk (signs i hi) (signs j hj) (signs k hk)

end Cyc22Tiny11.TwoHits
end
