module

public import RFT41C14TrimEquiv
public import Mathlib.Data.Fintype.BigOperators

public section

/- Use the central frame itself, not a zero-set comparison or a
   guessed implementation of zFourier or zTangent. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Chirp.Isolate.Trim
open RF.T41.RootSlots
open CyclicLocalizationFragment.LogChart

variable {q : ℂ}

theorem original_entry14 (hq : q^14 = 1) (j i : Key) :
    (central 14 q).row (.inr j) i = q^(j.val*i.val) := by
  have cast : ((j.val*i.val : ℕ) : Key) = j*i := by
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  have h : (central 14 q).row (.inr j) i = q^(j*i).val := central_power14 q j i
  rw [h,← cast,ZMod.val_natCast]
  let m := j.val*i.val
  change q^(m%14) = q^m
  calc
    _ = q^(m%14 + 14*(m/14)) := by rw [pow_add,pow_mul,hq,one_pow,mul_one]
    _ = q^m := by rw [Nat.mod_add_div]

variable {R : Type*} [CommRing R] [Algebra ℂ R]

theorem time_form (q : ℂ) (x : Key → R) (i : Key) :
    form (central 14 q) x (.inl i) = x i := by
  change (∑ k : Key, algebraMap ℂ R (if i=k then 1 else 0) * x k) = x i
  calc
    _ = ∑ k : Key, if i=k then x k else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases h : i=k <;> simp [h]
    _ = _ := by simp

theorem freq_form (hq : q^14 = 1) (x : Key → R) (j : Key) :
    form (central 14 q) x (.inr j) = RF.T41.RootSlots.frequency q x j := by
  unfold form RF.T41.RootSlots.frequency
  exact Finset.sum_congr rfl fun i _ => by rw [original_entry14 hq]

theorem signed_coeff (hq : q^14 = 1) (z : Chart14 R) (i : Key) :
    coeff (central 14 q) (put z) i =
      RF.T41.RootSlots.tangent q (chartY14 z) (chartT14 z) i := by
  rw [coeff,Fintype.sum_sum_type]
  change (∑ a : Key, algebraMap ℂ R (-1) * chartY14 z a *
      algebraMap ℂ R (if a=i then 1 else 0)) +
    (∑ j : Key, algebraMap ℂ R 1 * chartT14 z j *
      algebraMap ℂ R ((central 14 q).row (.inr j) i)) = _
  have a : (∑ l : Key, algebraMap ℂ R (-1) * chartY14 z l *
      algebraMap ℂ R (if l=i then 1 else 0)) = -chartY14 z i := by
    calc
      _ = ∑ l : Key, if l=i then -chartY14 z l else 0 := by
        apply Finset.sum_congr rfl
        intro l _
        by_cases h : l=i <;> simp [h]
      _ = _ := by simp
  have b : (∑ j : Key, algebraMap ℂ R 1 * chartT14 z j *
      algebraMap ℂ R ((central 14 q).row (.inr j) i)) =
      ∑ j : Key, algebraMap ℂ R (q^(j.val*i.val)) * chartT14 z j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [map_one,one_mul,original_entry14 hq,mul_comm]
  rw [a,b,RF.T41.RootSlots.tangent,sub_eq_add_neg,add_comm]

theorem direct_rows (hq : q^14 = 1) (z : Chart14 R) :
    reduced (central 14 q) (0 : Key) z = test q z := by
  funext k
  rcases k with (i | j) | i
  · change form (central 14 q) (chartX14 z) (.inl i) * chartY14 z i - 1 =
      chartX14 z i * chartY14 z i - 1
    rw [time_form]
  · change form (central 14 q) (chartX14 z) (.inr j) * chartT14 z j - 1 =
      RF.T41.RootSlots.frequency q (chartX14 z) j * chartT14 z j - 1
    rw [freq_form hq]
  · exact signed_coeff hq z i.val

/-- Direct identification of the isolation algebra with the reduced time-zero chart. -/
@[expose] def directTime (hq : q^14 = 1) : Carrier q ≃ₐ[ℂ] TimeZero 14 q :=
  let r := direct_rows hq indets
  AlgEquiv.ofAlgHom (down r) (up r) (down_up r) (up_down r)

end RF.T41.Fourteen.PhysicalLength.Chirp.Isolate.Trim
