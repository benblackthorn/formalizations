module

public import ConductorDescent.Applications.PlaneRead

/-!
# Detecting every failed integer lift

A centered residue plus twelve is the residue of the translated
integer. Two equal differences modulo 25 agree as ordinary
integers unless one pair is increasing and the other is not.
This comparison is unchanged on reversing both pairs.
-/

public section

namespace ConductorDescent.Plane

open SharpData

/-- The twelve possible positive differences suffice. -/
@[expose]
def bins (x : ℕ → ℕ) : List (List (ℕ × ℕ)) :=
  (List.range 12).map fun d => edges x (d + 1)

variable {u v : Fin 5 → Fin 25} {x : ℕ → ℕ} {t d : ℕ}

private theorem clash_of_opposite {E : List (ℕ × ℕ)} {e f : ℕ × ℕ}
    (he : e ∈ E) (hf : f ∈ E)
    (hu : (together e.1 e.2).testBit t = true)
    (hv : (together f.1 f.2).testBit t = true)
    (hr : rising x d e ≠ rising x d f) :
    (clash x d E).testBit t = true := by
  rw [clash, Nat.testBit_and, Bool.and_eq_true, union_iff, union_iff]
  by_cases h : rising x d e = true
  · have h' : ¬ rising x d f = true := fun h' => hr (h.trans h'.symm)
    exact ⟨⟨e, he, by rw [ite_eq_left h, hu]⟩, ⟨f, hf, by rw [ite_eq_right h', hv]⟩⟩
  have h' : rising x d f = true := by cases h₁ : rising x d f <;> simp_all
  exact ⟨⟨f, hf, by rw [ite_eq_left h', hv]⟩, ⟨e, he, by rw [ite_eq_right h, hu]⟩⟩

private theorem center_eq (x d : ℕ) :
    Dilation.center 25 (x * d) = ↑((d * x + 12) % 25) - (12 : ℤ) := by
  rw [Nat.mul_comm x]
  unfold Dilation.center
  split <;> omega

theorem different_order {i j k l : ℕ}
    (hc : (25 : ℤ) ∣ ((x i : ℤ) - x j) - ((x k : ℤ) - x l))
    (hne : Dilation.center 25 (x i * d) - Dilation.center 25 (x j * d) ≠
      Dilation.center 25 (x k * d) - Dilation.center 25 (x l * d)) :
    rising x d (i, j) ≠ rising x d (k, l) := by
  have hg := dvd_mul_of_dvd_right hc (d : ℤ)
  rw [mul_sub, mul_sub, mul_sub, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_mul,
    ← Nat.cast_mul] at hg
  simp only [center_eq, rising, ne_eq, decide_eq_decide] at hne ⊢
  omega

private theorem select_bin (h : Allocation u v x t) {i j k l : ℕ} (hi : i < 9) (hj : j < 9)
    (hk : k < 9) (hl : l < 9) (hm : (together i j).testBit t = true)
    (hn : (together k l).testBit t = true)
    (hc : (25 : ℤ) ∣ ((x i : ℤ) - x j) - ((x k : ℤ) - x l))
    (hne : Dilation.center 25 (x i * d) - Dilation.center 25 (x j * d) ≠
      Dilation.center 25 (x k * d) - Dilation.center 25 (x l * d))
    (hpos : (x i + 25 - x j) % 25 ≤ 12) :
    (unionList (clash x d) (bins x)).testBit t = true := by
  have h₁ := h.bound _ hi
  have h₂ := h.bound _ hj
  have h₃ := h.bound _ hk
  have h₄ := h.bound _ hl
  let b := (x i + 25 - x j) % 25
  have hb : 0 < b := by
    by_contra hg
    unfold b at hg
    exact hne (by rw [show x i = x j by omega, show x k = x l by omega, sub_self, sub_self])
  have hmem : edges x b ∈ bins x :=
    List.mem_map.mpr ⟨b - 1, List.mem_range.mpr (by unfold b; omega),
      by rw [Nat.sub_add_cancel hb]⟩
  refine union_iff.mpr ⟨_, hmem, clash_of_opposite (e := (i, j)) (f := (k, l)) ?_ ?_
    hm hn (different_order hc hne)⟩
  · exact edges_iff.mpr ⟨hi, hj, rfl⟩
  exact edges_iff.mpr ⟨hk, hl, by dsimp only [b]; omega⟩

theorem flag_clash (h : Allocation u v x t) {i j k l : ℕ}
    (hi : i < 9) (hj : j < 9) (hk : k < 9) (hl : l < 9)
    (hm : (together i j).testBit t = true) (hn : (together k l).testBit t = true)
    (hc : (25 : ℤ) ∣ ((x i : ℤ) - x j) - ((x k : ℤ) - x l))
    (hne : Dilation.center 25 (x i * d) - Dilation.center 25 (x j * d) ≠
      Dilation.center 25 (x k * d) - Dilation.center 25 (x l * d)) :
    (unionList (clash x d) (bins x)).testBit t = true := by
  by_cases hpos : (x i + 25 - x j) % 25 ≤ 12
  · exact select_bin h hi hj hk hl hm hn hc hne hpos
  have rev (a b : ℕ) : together b a = together a b := by
    rw [together, together, Nat.and_comm (present 0 b), Nat.and_comm (present 1 b)]
  have h₁ := h.bound _ hi
  have h₂ := h.bound _ hj
  exact select_bin h hj hi hl hk (by rwa [rev i j]) (by rwa [rev k l])
    (by omega) (by omega) (by omega)

end ConductorDescent.Plane
