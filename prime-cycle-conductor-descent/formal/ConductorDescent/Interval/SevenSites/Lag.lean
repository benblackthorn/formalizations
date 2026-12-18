module

public import ConductorDescent.Interval.SevenSites.Lifts
import ConductorDescent.Interval.SevenSites.Site
import ConductorDescent.Interval.Laurent

/-!
# Weighted lag identities on seven sites
-/

public section

namespace ConductorDescent.Interval.SevenSites

open BinaryHeights

universe u

variable {G : Type u} [Group G] [Fintype G] {W : G → ℂ} {u : G → ℤ} {a : Line.Triple}
    {s : Signs} {f : ℤ → Digit}

private theorem product (a b : Bool) : sign a * star (sign b) = (weight (a != b) : ℂ) := by
  cases a <;> cases b <;> simp [sign,weight]

private noncomputable def eval (f : ℤ → Digit) (x : ℤ) : ℂ := 16 ^ (f x).val

private theorem whole (e : Site ≃ G) (he : ∀ i j, e (i+j) = e i * e j)
    (hw : ∀ i, sign (s i) = W (e i)) (A : CycleHeights 2 W u a)
    (hz : f 0 = 0) (ha : Respects a f) (t : Site) :
    (∑ i : Option G, completedRow (fun x => W x * star (W (x * e t))) i *
      eval f (i.elim 0 (fun x => u x - u (x * e t)))) =
      (lag s (fun i => f (u (e i))) t : ℂ) := by
  rw [Fintype.sum_option,lag,seven_eq,Int.cast_add,Int.cast_one,Int.cast_sum]
  have zero : eval f 0 = 1 := by rw [eval,hz,show (0:Digit).val = 0 from rfl,pow_zero]
  simp only [completedRow, Option.elim_none,Option.elim_some,one_mul,zero]
  rw [← e.sum_comp (fun x => W x * star (W (x * e t)) * eval f (u x - u (x * e t)))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have sub : f (u (e i) - u (e (i+t))) = f (u (e i)) - f (u (e (i+t))) := by
    obtain ⟨j,jh⟩ := at_place A (e i)
    obtain ⟨k,kh⟩ := at_place A (e (i+t))
    rw [jh,kh,ha]
  rw [← he, ← hw, ← hw, product,eval,sub]
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat]

variable {P : OrderedRows G} {U : SiteHeights G} {b : Line.Triple} {r : Signs}

theorem opposite (e : Site ≃ G) (he : ∀ i j, e (i+j) = e i * e j)
    (hs : ∀ i, sign (s i) = P.1 (e i)) (hr : ∀ i, sign (r i) = P.2 (e i))
    (pair : P ∈ normalizedPairs 2 G) (A : CycleHeights 2 P.1 U.1 a)
    (B : CycleHeights 2 P.2 U.2 b) (pres : PreservesPooledLags P U)
    (hz : f 0 = 0) (ha : Respects a f) (hb : Respects b f) :
    score s (fun i => f (U.1 (e i))) + score r (fun i => f (U.2 (e i))) = 0 := by
  have h (t : Site) (ne : t ≠ 0) :
      lag s (fun i => f (U.1 (e i))) t + lag r (fun i => f (U.2 (e i))) t = 0 := by
    have nt : e t ≠ 1 := by
      intro ht
      have h0 : e 0 = 1 := by
        have h := he 0 0
        rw [zero_add] at h
        exact mul_left_cancel (a := e 0) (h.symm.trans (mul_one _).symm)
      exact ne (e.injective (ht.trans h0.symm))
    have hh := regroup_vanish (lag_coefficients pair pres nt)
      (fun i => eval f (heightDifference U (e t) i)) (fun _ _ eq => congrArg _ eq)
    rw [Fintype.sum_sum_type] at hh
    simp only [correctedList,heightDifference,Sum.elim_inl,Sum.elim_inr] at hh
    rw [whole e he hs A hz ha,whole e he hr B hz hb] at hh
    exact_mod_cast hh
  unfold score
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  omega

end ConductorDescent.Interval.SevenSites
