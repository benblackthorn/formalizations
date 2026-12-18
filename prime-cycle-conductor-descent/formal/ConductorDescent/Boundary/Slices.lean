module

public import ConductorDescent.Boundary.Shortage
import ConductorDescent.Boundary.Trace

/-!
# Slicing the alphabet by a prime factor

Write `k = r * m` with `r` prime. In a vanishing sum of `k`th roots, group terms by
the first exponent in a two-index enumeration. In each of the `r` slices, remove its common
multiplier to obtain a multiset over `μₘ`.

* If `r ∣ m`, the exponents are `i + rj`. Conjugates that fix `μₘ` show that
  every Fourier coefficient of the weighted slice sums vanishes.
* Otherwise use `mi + rj`. The same conjugates force the Fourier coefficients
  away from zero to vanish, so the slice sums are equal.

The last two lemmas about cycles describe how to put the slices back together.
-/

public section

namespace ConductorDescent.Boundary

open Finset

/-! ## Fourier inversion and the two exponent systems -/

private noncomputable def primeFourier {r : ℕ} (η : ℂ) (c : Fin r → ℂ) (t : Fin r) : ℂ :=
  ∑ i : Fin r, c i * η ^ (i.val * t.val)

private theorem reverse_character_sum {r : ℕ} (hr : r.Prime) {η : ℂ}
    (hη : IsPrimitiveRoot η r) (i j : Fin r) :
    (∑ t : Fin r, η ^ ((j.val + (r - i.val)) * t.val)) =
      if j = i then (r : ℂ) else 0 := by
  by_cases h : j = i
  · subst j
    have hsub : i.val + (r - i.val) = r := by omega
    simp [hsub, pow_mul, hη.pow_eq_one]
  · rw [ite_eq_right h]
    have hn : ¬ r ∣ j.val + (r - i.val) := by
      intro hdiv
      apply h
      apply Fin.ext
      apply hη.pow_inj j.isLt i.isLt
      calc
        _ = η ^ (j.val + (r - i.val) + i.val) := by
          rw [Nat.add_assoc, Nat.sub_add_cancel i.isLt.le, pow_add, hη.pow_eq_one, mul_one]
        _ = _ := by rw [pow_add, (hη.pow_eq_one_iff_dvd _).mpr hdiv, one_mul]
    have hcop := ((hr.coprime_iff_not_dvd).mpr hn).symm
    have hprim := hη.pow_of_coprime _ hcop
    rw [← hprim.geom_sum_eq_zero hr.one_lt, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro t _
    rw [pow_mul]

private theorem prime_fourier_reconstruct {r : ℕ} (hr : r.Prime) {η : ℂ}
    (hη : IsPrimitiveRoot η r) (c : Fin r → ℂ) (i : Fin r) :
    (∑ t, η ^ ((r - i.val) * t.val) * primeFourier η c t) = (r : ℂ) * c i := by
  classical
  calc
    _ = ∑ t : Fin r, ∑ j : Fin r, c j * η ^ ((j.val + (r - i.val)) * t.val) := by
      simp only [primeFourier, mul_sum]
      apply sum_congr rfl
      intro t _
      apply sum_congr rfl
      intro j _
      rw [Nat.add_mul, pow_add]
      ring
    _ = ∑ j : Fin r, c j * (∑ t : Fin r, η ^ ((j.val + (r - i.val)) * t.val)) := by
      rw [sum_comm]
      simp only [mul_sum]
    _ = _ := by
      simp only [reverse_character_sum hr hη, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
      ring

private theorem prime_fourier_all_zero {r : ℕ} (hr : r.Prime) {η : ℂ} (hη : IsPrimitiveRoot η r)
    (c : Fin r → ℂ) (h : ∀ t, primeFourier η c t = 0) (i : Fin r) : c i = 0 := by
  have he := prime_fourier_reconstruct hr hη c i
  simp only [h, mul_zero, sum_const_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr hr.ne_zero)

private theorem prime_fourier_away_zero {r : ℕ} (hr : r.Prime) {η : ℂ} (hη : IsPrimitiveRoot η r)
    (c : Fin r → ℂ) (h : ∀ t : Fin r, t.val ≠ 0 → primeFourier η c t = 0)
    (i j : Fin r) : c i = c j := by
  classical
  let z : Fin r := ⟨0, hr.pos⟩
  have he (i : Fin r) : (r : ℂ) * c i = primeFourier η c z := by
    rw [← prime_fourier_reconstruct hr hη c i]
    rw [sum_eq_single_of_mem z (mem_univ z) (fun t _ ht => ?_)]
    · simp [z]
    · rw [h t (fun hz => ht (Fin.ext hz)), mul_zero]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hr.ne_zero) ((he i).trans (he j).symm)

/-- Sum of a slice after removing its multiplier. -/
private noncomputable def relativeCoefficient {r m : ℕ} (ξ : ℂ) (c : Fin r → Fin m → ℤ)
    (i : Fin r) : ℂ :=
  ∑ j : Fin m, (c i j : ℂ) * ξ ^ j.val

private theorem split_sum {r m : ℕ} (ζ : ℂ) (a b : ℕ) (c : Fin r → Fin m → ℤ) :
    (∑ i : Fin r, ∑ j : Fin m, (c i j : ℂ) * ζ ^ (a * i.val + b * j.val)) =
      ∑ i : Fin r, relativeCoefficient (ζ ^ b) c i * (ζ ^ a) ^ i.val := by
  apply sum_congr rfl
  intro i _
  rw [relativeCoefficient, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [pow_add, pow_mul ζ a, pow_mul ζ b]
  ring

private theorem transfer_sum {r m k : ℕ} [NeZero k] {ζ ξ : ℂ}
    (hζ : IsPrimitiveRoot ζ k) (hξ : IsPrimitiveRoot ξ k) (a b : ℕ)
    (c : Fin r → Fin m → ℤ)
    (h : ∑ i : Fin r, ∑ j : Fin m, (c i j : ℂ) * ζ ^ (a * i.val + b * j.val) = 0) :
    ∑ i : Fin r, ∑ j : Fin m, (c i j : ℂ) * ξ ^ (a * i.val + b * j.val) = 0 := by
  let ex (ij : Fin r × Fin m) := a * ij.1.val + b * ij.2.val
  let wt (ij : Fin r × Fin m) := c ij.1 ij.2
  have he : ∑ ij, (wt ij : ℂ) * ζ ^ (ex ij) = 0 := by
    rw [Fintype.sum_prod_type]
    exact h
  have hx := signed_power_sum_transfer hζ hξ ex wt he
  rw [Fintype.sum_prod_type] at hx
  exact hx

theorem coprime_of_modEq {u v m : ℕ} (he : u ≡ v [MOD m]) (hv : v.Coprime m) :
    u.Coprime m := by
  apply (ZMod.coprime_mod_iff_coprime u m).mp
  rw [show u % m = v % m from he]
  exact (ZMod.coprime_mod_iff_coprime v m).mpr hv

/-- When `r ∣ m`, all exponents `1 + mt` are units modulo `rm`. -/
private theorem relative_coefficients_zero_of_repeated {r m : ℕ} (hr : r.Prime) (hm : 0 < m)
    (hrm : r ∣ m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (r * m)) (c : Fin r → Fin m → ℤ)
    (h : ∑ i : Fin r, ∑ j : Fin m, (c i j : ℂ) * ζ ^ (i.val + r * j.val) = 0) (i : Fin r) :
    relativeCoefficient (ζ ^ r) c i = 0 := by
  have hp : 0 < r * m := Nat.mul_pos hr.pos hm
  have : NeZero (r * m) := ⟨hp.ne'⟩
  have hη : IsPrimitiveRoot (ζ ^ m) r := hζ.pow hp (Nat.mul_comm r m)
  have hβ : IsPrimitiveRoot (ζ ^ r) m := hζ.pow hp rfl
  let C (j : Fin r) := relativeCoefficient (ζ ^ r) c j * ζ ^ j.val
  have hFourier (t : Fin r) : primeFourier (ζ ^ m) C t = 0 := by
    let u := 1 + m * t.val
    have hmod : u ≡ 1 [MOD m] := by
      change (1 + m * t.val) % m = (1 : ℕ) % m
      simp [Nat.mul_comm m t.val]
    have hcm := coprime_of_modEq hmod (Nat.coprime_one_left m)
    have hcu := (Nat.Coprime.coprime_dvd_right hrm hcm).mul_right hcm
    have he := transfer_sum hζ (hζ.pow_of_coprime u hcu) 1 r c (by simpa only [one_mul] using h)
    rw [split_sum, pow_one] at he
    have hLow : (ζ ^ u) ^ r = ζ ^ r := by
      rw [pow_right_comm, pow_eq_pow_of_modEq hmod hβ.pow_eq_one, pow_one]
    have hHigh : ζ ^ u = ζ * (ζ ^ m) ^ t.val := by
      dsimp [u]
      rw [pow_add, pow_one, pow_mul]
    rw [hLow] at he
    calc
      _ = ∑ j : Fin r, relativeCoefficient (ζ ^ r) c j * (ζ ^ u) ^ j.val := by
        apply sum_congr rfl
        intro j _
        rw [hHigh, mul_pow, ← pow_mul (ζ ^ m) t.val j.val, Nat.mul_comm t.val j.val]
        simp only [C, mul_assoc]
      _ = 0 := he
  have hzero : relativeCoefficient (ζ ^ r) c i * ζ ^ i.val = 0 :=
    prime_fourier_all_zero hr hη C hFourier i
  exact (mul_eq_zero.mp hzero).resolve_right (pow_ne_zero _ (hζ.ne_zero hp.ne'))

/-- When `r` and `m` are coprime, prescribe an arbitrary nonzero residue
modulo `r` while fixing the residue one modulo `m`. -/
private theorem relative_coefficients_equal_of_simple {r m : ℕ} (hr : r.Prime) (hm : 0 < m)
    (hrm : r.Coprime m) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (r * m)) (c : Fin r → Fin m → ℤ)
    (h : ∑ i : Fin r, ∑ j : Fin m, (c i j : ℂ) * ζ ^ (m * i.val + r * j.val) = 0)
    (i j : Fin r) : relativeCoefficient (ζ ^ r) c i = relativeCoefficient (ζ ^ r) c j := by
  have hp : 0 < r * m := Nat.mul_pos hr.pos hm
  have : NeZero (r * m) := ⟨hp.ne'⟩
  have hη : IsPrimitiveRoot (ζ ^ m) r := hζ.pow hp (Nat.mul_comm r m)
  have hβ : IsPrimitiveRoot (ζ ^ r) m := hζ.pow hp rfl
  apply prime_fourier_away_zero hr hη
  intro t ht
  let u := Nat.chineseRemainder hrm.symm 1 t.val
  have hmodm : u.val ≡ 1 [MOD m] := u.property.1
  have hmodr : u.val ≡ t.val [MOD r] := u.property.2
  have hct : t.val.Coprime r := ((hr.coprime_iff_not_dvd).mpr (fun hdiv =>
    (not_le_of_gt t.isLt) (Nat.le_of_dvd (Nat.pos_of_ne_zero ht) hdiv))).symm
  have hcu := (coprime_of_modEq hmodr hct).mul_right
    (coprime_of_modEq hmodm (Nat.coprime_one_left m))
  have he := transfer_sum hζ (hζ.pow_of_coprime u.val hcu) m r c h
  rw [split_sum] at he
  have hLow : (ζ ^ u.val) ^ r = ζ ^ r := by
    rw [pow_right_comm, pow_eq_pow_of_modEq hmodm hβ.pow_eq_one, pow_one]
  have hHigh : (ζ ^ u.val) ^ m = (ζ ^ m) ^ t.val := by
    rw [pow_right_comm, pow_eq_pow_of_modEq hmodr hη.pow_eq_one]
  rw [hLow, hHigh] at he
  calc
    _ = ∑ i : Fin r, relativeCoefficient (ζ ^ r) c i * ((ζ ^ m) ^ t.val) ^ i.val := by
      apply sum_congr rfl
      intro i _
      rw [← pow_mul (ζ ^ m) t.val i.val, Nat.mul_comm t.val i.val]
    _ = 0 := he

/-! ## Count each occurrence in its slice -/

private noncomputable def countedBag {I : Type*} [Fintype I] (a : I → ℂ) (c : I → ℕ) : Multiset ℂ :=
  ∑ i, Multiset.replicate (c i) (a i)

@[simp] private theorem countedBag_sum {I : Type*} [Fintype I] (a : I → ℂ) (c : I → ℕ) :
    (countedBag a c).sum = ∑ i, (c i : ℂ) * a i := by
  have h := map_sum (Multiset.sumAddMonoidHom : Multiset ℂ →+ ℂ)
    (fun i : I => Multiset.replicate (c i) (a i)) univ
  change (countedBag a c).sum = ∑ i, (Multiset.replicate (c i) (a i)).sum at h
  simpa only [Multiset.sum_replicate, nsmul_eq_mul] using h

private theorem countedBag_map {I : Type*} [Fintype I] (f : ℂ → ℂ) (a : I → ℂ) (c : I → ℕ) :
    (countedBag a c).map f = countedBag (fun i => f (a i)) c := by
  have h := map_sum (Multiset.mapAddMonoidHom f) (fun i : I => Multiset.replicate (c i) (a i)) univ
  change (countedBag a c).map f = ∑ i, (Multiset.replicate (c i) (a i)).map f at h
  simpa only [countedBag, Multiset.map_replicate] using h

private theorem countedBag_positive {I : Type*} [Fintype I] {m : ℕ} (a : I → ℂ) (c : I → ℕ)
    (h : IsRow m a) : AllLetters m (countedBag a c) := by
  intro z hz
  obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hz
  rw [(Multiset.mem_replicate.mp hi).2]
  exact h i

private theorem countedBag_reconstruct {I : Type*} [Fintype I] (a : I → ℂ) (X : Multiset ℂ)
    (hinj : Function.Injective a) (hcover : ∀ z ∈ X, ∃ i, a i = z) :
    countedBag a (fun i => X.count (a i)) = X := by
  classical
  apply Multiset.ext.mpr
  intro z
  change (Multiset.map (fun i => Multiset.replicate (X.count (a i)) (a i)) univ.val).sum.count z =
    X.count z
  rw [Multiset.count_sum]
  change (∑ i, (Multiset.replicate (X.count (a i)) (a i)).count z) = X.count z
  simp only [Multiset.count_replicate]
  by_cases hz : z ∈ X
  · obtain ⟨i, rfl⟩ := hcover z hz
    exact (sum_eq_single_of_mem i (mem_univ i) (fun j _ hj => by
      simp [show a j ≠ a i from fun e => hj (hinj e)])).trans (by simp)
  · have hn (i : I) : (if a i = z then X.count (a i) else 0) = 0 := by
      split_ifs with he
      · rw [he, Multiset.count_eq_zero_of_notMem hz]
      · rfl
    simp [hn, Multiset.count_eq_zero_of_notMem hz]

private theorem rowBag_singleton_sum {I : Type*} [Fintype I] (a : I → ℂ) :
    (∑ i, ({a i} : Multiset ℂ)) = rowBag a := by
  change (univ.val.map (fun i => ({a i} : Multiset ℂ))).sum = univ.val.map a
  calc
    _ = ((univ.val.map a).map (fun z => ({z} : Multiset ℂ))).sum := by rw [Multiset.map_map]; rfl
    _ = _ := Multiset.sum_map_singleton _

private theorem consecutive_exponents (r m : ℕ) :
    ∃ e : Fin r × Fin m ≃ Fin (r * m), ∀ i j, (e (i, j)).val = i.val + r * j.val := by
  let e : Fin r × Fin m ≃ Fin (r * m) :=
    (Equiv.prodComm _ _).trans (finProdFinEquiv.trans (finCongr (Nat.mul_comm m r)))
  refine ⟨e, fun i j => ?_⟩
  rfl

private theorem coprime_exponents {r m : ℕ} (hr : 0 < r) (hm : 0 < m) (hc : r.Coprime m) :
    ∃ e : Fin r × Fin m ≃ Fin (r * m),
      ∀ i j, (e (i, j)).val = (m * i.val + r * j.val) % (r * m) := by
  let f (ij : Fin r × Fin m) : Fin (r * m) := ⟨(m * ij.1.val + r * ij.2.val) % (r * m),
    Nat.mod_lt _ (Nat.mul_pos hr hm)⟩
  have hbij : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).2
    refine ⟨?_, by simp⟩
    intro x y he
    have hh : (m * x.1.val + r * x.2.val) ≡ (m * y.1.val + r * y.2.val) [MOD r * m] :=
      congrArg Fin.val he
    have hmodr := hh.of_dvd (Nat.dvd_mul_right r m)
    have hmodm := hh.of_dvd (Nat.dvd_mul_left m r)
    have hr0 (a : ℕ) : r * a ≡ 0 [MOD r] := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right r a)
    have hm0 (a : ℕ) : m * a ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_right m a)
    have hxr := (hr0 x.2.val).trans (hr0 y.2.val).symm |>.add_right_cancel hmodr
    have hxm := (hm0 x.1.val).trans (hm0 y.1.val).symm |>.add_left_cancel hmodm
    exact Prod.ext
      (Fin.ext ((Nat.ModEq.cancel_left_of_coprime hc hxr).eq_of_lt_of_lt x.1.isLt y.1.isLt))
      (Fin.ext ((Nat.ModEq.cancel_left_of_coprime hc.symm hxm).eq_of_lt_of_lt x.2.isLt y.2.isLt))
  exact ⟨Equiv.ofBijective f hbij, fun _ _ => rfl⟩

private theorem count_exponents {r m : ℕ} (hr : 0 < r) (hm : 0 < m)
    (e : Fin r × Fin m ≃ Fin (r * m)) (X : Multiset ℂ) (hX : AllLetters (r * m) X) :
    ∃ c : Fin r → Fin m → ℕ,
      X = ∑ i, countedBag (fun j => root (r * m) ^ (e (i, j)).val) (c i) := by
  classical
  have hz := root_primitive (r * m) (Nat.mul_pos hr hm).ne'
  let a (ij : Fin r × Fin m) := root (r * m) ^ (e ij).val
  have hinj : Function.Injective a := fun _ _ h => e.injective <|
    Fin.ext (hz.pow_inj (e _).isLt (e _).isLt h)
  have hcover : ∀ z ∈ X, ∃ i, a i = z := by
    intro z h
    have : NeZero (r * m) := ⟨(Nat.mul_pos hr hm).ne'⟩
    obtain ⟨d, hd, he⟩ := hz.eq_pow_of_pow_eq_one (hX z h)
    obtain ⟨ij, hij⟩ := e.surjective (⟨d, hd⟩ : Fin (r * m))
    refine ⟨ij, ?_⟩
    change root (r * m) ^ (e ij).val = z
    rw [hij]
    exact he
  refine ⟨fun i j => X.count (a (i, j)), ?_⟩
  calc
    X = countedBag a (fun ij => X.count (a ij)) := (countedBag_reconstruct a X hinj hcover).symm
    _ = _ := by simp only [countedBag, Fintype.sum_prod_type, a]

private noncomputable def lowerSlice (r m : ℕ) (c : Fin r → Fin m → ℕ) (i : Fin r) : Multiset ℂ :=
  countedBag (fun j : Fin m => (root (r * m) ^ r) ^ j.val) (c i)

private theorem lowerSlice_sum {r m : ℕ} (c : Fin r → Fin m → ℕ) (i : Fin r) :
    (lowerSlice r m c i).sum =
      relativeCoefficient (root (r * m) ^ r) (fun i j => (c i j : ℤ)) i := by
  simp only [lowerSlice, countedBag_sum, relativeCoefficient, Int.cast_natCast]

private theorem lowerSlice_letters {r m : ℕ} (hr : 0 < r) (hm : 0 < m)
    (c : Fin r → Fin m → ℕ) (i : Fin r) : AllLetters m (lowerSlice r m c i) := by
  have hk := Nat.mul_pos hr hm
  have h := (root_primitive (r * m) hk.ne').pow hk (a := r) (b := m) rfl
  exact countedBag_positive _ _ (fun j => letter_pow (j := j.val) h.pow_eq_one)

private theorem finite_multiset_sum {I : Type*} [Fintype I] (f : I → Multiset ℂ) :
    (∑ i, f i).sum = ∑ i, (f i).sum :=
  map_sum (Multiset.sumAddMonoidHom : Multiset ℂ →+ ℂ) f univ

private theorem finite_multiset_card {I : Type*} [Fintype I] (f : I → Multiset ℂ) :
    (∑ i, f i).card = ∑ i, (f i).card :=
  map_sum ({ toFun := Multiset.card, map_zero' := rfl, map_add' := Multiset.card_add } :
    Multiset ℂ →+ ℕ) f univ

private theorem split_multiset {r m : ℕ} (hr : 0 < r) (hm : 0 < m) (a : ℕ)
    (e : Fin r × Fin m ≃ Fin (r * m))
    (he : ∀ i : Fin r, ∀ j : Fin m,
      root (r * m) ^ (e (i, j)).val = root (r * m) ^ (a * i.val + r * j.val))
    (X : Multiset ℂ) (hX : AllLetters (r * m) X) :
    ∃ c : Fin r → Fin m → ℕ,
      X = (∑ i : Fin r, (lowerSlice r m c i).map (fun z => (root (r * m) ^ a) ^ i.val * z)) ∧
      X.sum = ∑ i : Fin r, ∑ j : Fin m, (c i j : ℂ) * root (r * m) ^ (a * i.val + r * j.val) := by
  obtain ⟨c, hc⟩ := count_exponents hr hm e X hX
  refine ⟨c, ?_, ?_⟩
  · rw [hc]
    apply sum_congr rfl
    intro i _
    rw [lowerSlice, countedBag_map]
    congr 1
    funext j
    rw [he i j, pow_add, pow_mul (root (r * m)) a, pow_mul (root (r * m)) r]
  · rw [hc, finite_multiset_sum]
    simp only [countedBag_sum, he]

/-- Removing one copy of a repeated prime gives vanishing slices. -/
theorem split_repeated {r m : ℕ} (hr : r.Prime) (hm : 0 < m) (hd : r ∣ m)
    {X : Multiset ℂ} (hX : AllLetters (r * m) X) (hz : X.sum = 0) :
    ∃ Y : Fin r → Multiset ℂ,
      X = (∑ i, (Y i).map (fun z => root (r * m) ^ i.val * z)) ∧
      (∀ i, AllLetters m (Y i)) ∧ ∀ i, (Y i).sum = 0 := by
  obtain ⟨e, he⟩ := consecutive_exponents r m
  have hex (i : Fin r) (j : Fin m) :
      root (r * m) ^ (e (i, j)).val = root (r * m) ^ (1 * i.val + r * j.val) := by
    rw [he, one_mul]
  obtain ⟨c, split, hs⟩ := split_multiset hr.pos hm 1 e hex X hX
  refine ⟨lowerSlice r m c, by simpa only [pow_one] using split, lowerSlice_letters hr.pos hm c, ?_⟩
  intro i
  rw [lowerSlice_sum]
  have hζ := root_primitive (r * m) (Nat.mul_pos hr.pos hm).ne'
  apply relative_coefficients_zero_of_repeated hr hm hd hζ
  simpa only [Int.cast_natCast, one_mul] using (hs.symm.trans hz)

/-- Removing a prime that occurs just once gives slices with a common sum. -/
theorem split_coprime {r m : ℕ} (hr : r.Prime) (hm : 0 < m) (hc : r.Coprime m)
    {X : Multiset ℂ} (hX : AllLetters (r * m) X) (hz : X.sum = 0) :
    ∃ Y : Fin r → Multiset ℂ,
      X = (∑ i, (Y i).map (fun z => (root (r * m) ^ m) ^ i.val * z)) ∧
      (∀ i, AllLetters m (Y i)) ∧ ∀ i j, (Y i).sum = (Y j).sum := by
  have hζ := root_primitive (r * m) (Nat.mul_pos hr.pos hm).ne'
  obtain ⟨e, he⟩ := coprime_exponents hr.pos hm hc
  have hex (i : Fin r) (j : Fin m) :
      root (r * m) ^ (e (i, j)).val = root (r * m) ^ (m * i.val + r * j.val) := by
    rw [he]
    exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hζ.pow_eq_one
  obtain ⟨c, split, hs⟩ := split_multiset hr.pos hm m e hex X hX
  refine ⟨lowerSlice r m c, split, lowerSlice_letters hr.pos hm c, ?_⟩
  intro i j
  simp only [lowerSlice_sum]
  apply relative_coefficients_equal_of_simple hr hm hc hζ
  simpa only [Int.cast_natCast] using (hs.symm.trans hz)

/-- Recombining the slices preserves their total length. -/
theorem weight_of_slices {r : ℕ} {X : Multiset ℂ} (Y : Fin r → Multiset ℂ)
    (s : Fin r → ℂ) (h : X = ∑ i, (Y i).map (fun z => s i * z)) :
    X.card = ∑ i, (Y i).card := by
  rw [h, finite_multiset_card]
  simp

/-! ## Reassemble prime cycles -/

/-- Disjoint unions of occurrences preserve decompositions into cycles. -/
theorem Cycles.add {k : ℕ} {X Y : Multiset ℂ} (hx : Cycles k X) (hy : Cycles k Y) :
    Cycles k (X + Y) := by
  induction hx with
  | nil => simpa using hy
  | cons q θ hq dv ph tail ih => simpa only [add_assoc] using Cycles.cons q θ hq dv ph ih

private theorem Cycles.finite_sum {I : Type*} {k : ℕ} (S : Finset I) (X : I → Multiset ℂ)
    (hX : ∀ i ∈ S, Cycles k (X i)) : Cycles k (∑ i ∈ S, X i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Cycles.nil : Cycles k 0)
  | insert i T hi ih =>
    rw [sum_insert hi]
    exact (hX i (mem_insert_self i T)).add (ih fun j hj => hX j (mem_insert_of_mem hj))

private theorem Cycles.scale_into {k m : ℕ} {X : Multiset ℂ} (hm : m ∣ k) (θ : ℂ)
    (hθ : IsLetter k θ) (hX : Cycles m X) : Cycles k (X.map fun z => θ * z) := by
  induction hX with
  | nil => simpa using (Cycles.nil : Cycles k 0)
  | cons q ψ hq dv ph tail ih =>
    rw [Multiset.map_add]
    have he : (cycleBag q ψ).map (fun z => θ * z) = cycleBag q (θ * ψ) := by
      simp [cycleBag, rowBag, Function.comp_def, mul_assoc]
    rw [he]
    exact Cycles.cons q (θ * ψ) hq (dvd_trans dv hm) (by
      change (θ * ψ) ^ k = 1
      rw [mul_pow, hθ, letter_of_dvd hm ph, one_mul]) ih

private theorem root_mul_cancel (r m : ℕ) (hr : 0 < r) (hm : 0 < m) :
    root (r * m) ^ m = root r := by
  unfold root
  rw [← Complex.exp_natCast_mul, Nat.cast_mul]
  congr 1
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp

/-- One occurrence in every slice, at the same letter after removal of
the slice multipliers, gives a full `r`-cycle. -/
theorem parallel_prime_cycles {r m : ℕ} (hr : r.Prime) (hm : 0 < m)
    (X : Multiset ℂ) (hX : AllLetters (r * m) X) :
    Cycles (r * m) (∑ i : Fin r, X.map (fun z => (root (r * m) ^ m) ^ i.val * z)) := by
  simp only [root_mul_cancel r m hr.pos hm]
  induction X using Multiset.induction_on with
  | empty => simpa using (Cycles.nil : Cycles (r * m) 0)
  | cons z T ih =>
    have hz := hX z (Multiset.mem_cons_self ..)
    have he : (∑ i : Fin r, (z ::ₘ T).map (fun y => root r ^ i.val * y)) =
        cycleBag r z + ∑ i : Fin r, T.map (fun y => root r ^ i.val * y) := by
      simp only [← Multiset.singleton_add, Multiset.map_add, Multiset.map_singleton,
        sum_add_distrib]
      rw [rowBag_singleton_sum]
      congr 1
      exact congrArg rowBag (funext fun i : Fin r => mul_comm _ _)
    rw [he]
    exact Cycles.cons r z hr (Nat.dvd_mul_right r m) hz
      (ih (fun y hy => hX y (Multiset.mem_cons_of_mem hy)))

/-- Translate each lower-alphabet cycle by its slice multiplier. -/
theorem lift_cycles {r m a : ℕ} (hr : 0 < r) (hm : 0 < m)
    (Y : Fin r → Multiset ℂ) (hY : ∀ i, Cycles m (Y i)) :
    Cycles (r * m) (∑ i : Fin r, (Y i).map (fun z => (root (r * m) ^ a) ^ i.val * z)) := by
  apply Cycles.finite_sum _ _
  intro i _
  refine (hY i).scale_into (Nat.dvd_mul_left m r) _ ?_
  exact letter_pow (letter_pow (root_primitive (r * m) (Nat.mul_pos hr hm).ne').pow_eq_one)

end ConductorDescent.Boundary
