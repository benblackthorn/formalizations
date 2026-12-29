module

public import Cyc22Shared93Spanning
public import Cyc22Shared93OrbitClaim
public import Cyc22GapThreePeriods

public section

open scoped BigOperators

namespace Cyc22.GapTwo

section

open Shared93 Shared93.Dual Shared93.Orbit GapThree
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- A finite divided-difference row, on the literal missing low keys.
The weight at the new pivot enforces augmentation zero. -/
structure Difference (Z : Finset Key) (d : ℕ) (w : Key → Key) : Prop where
  away : ∀ z, z ∉ Z → w z = 0
  early : ∀ k : ℕ, k < d → (∑ z : Key, w z * z^k) = 0
  top : (∑ z : Key, w z * z^d) = 1

theorem difference_row (d : ℕ) (Z : Finset Key) (size : d < Z.card) :
    ∃ w, Difference Z d w := by
  induction d generalizing Z with
  | zero =>
    obtain ⟨a,ha⟩ := Finset.card_pos.mp size
    refine ⟨fun z => if z=a then 1 else 0,?_,?_,?_⟩
    · intro z out
      exact ite_eq_right (fun e : z = a => out (e.symm ▸ ha))
    · intro k lt
      omega
    · simp
  | succ d ih =>
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < Z.card by omega)
    have cut := congrArg Finset.card (Finset.insert_erase ha)
    rw [Finset.card_insert_of_notMem (Finset.notMem_erase _ _)] at cut
    obtain ⟨w,hw⟩ := ih (Z.erase a) (by omega)
    let u (z : Key) := w z / (z-a)
    let v (z : Key) := u z - if z=a then ∑ x : Key, u x else 0
    have same (z : Key) (ne : z ≠ a) : v z = u z := by simp [v,ne]
    have step (z : Key) : v z * (z-a) = w z := by
      by_cases e : z=a
      · subst z
        rw [sub_self,mul_zero,hw.away a (Finset.notMem_erase _ _)]
      rw [same z e]
      exact div_mul_cancel₀ _ (sub_ne_zero.mpr e)
    have initial : (∑ z : Key, v z * z^0) = 0 := by
      simp [v,Finset.sum_sub_distrib]
    have next_row (k : ℕ) : (∑ z : Key, v z * z^(k+1)) =
        (∑ z : Key, w z * z^k) + a * (∑ z : Key, v z * z^k) := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      rw [← step z,pow_succ]
      ring
    have early (k : ℕ) (lt : k < d+1) : (∑ z : Key, v z * z^k) = 0 := by
      induction k with
      | zero => exact initial
      | succ k ind =>
        rw [next_row,hw.early k (by omega),ind (by omega),mul_zero,add_zero]
    refine ⟨v,?_,early,?_⟩
    · intro z out
      have ne : z ≠ a := fun e => out (e.symm ▸ ha)
      have no : z ∉ Z.erase a := fun h => out (Finset.mem_erase.mp h).2
      rw [same z ne]
      simp [u,hw.away z no]
    · rw [next_row,hw.top,early d (by omega),mul_zero,add_zero]

theorem Difference.sum_zero {Z : Finset Key} {d : ℕ} {w : Key → Key}
    (h : Difference Z d w) (pos : 0 < d) : (∑ z : Key, w z) = 0 := by
  simpa using h.early 0 pos

end

section

open Shared93 Shared93.Dual Shared93.Orbit GapThree

/-- Integer row supported on the set with zero sum and a prescribed difference condition. -/
structure Row (Z : Finset Key) (d : ℕ) (w : Key → ℤ) : Prop where
  away : ∀ z, z ∉ Z → w z = 0
  sum : (∑ z : Key, w z) = 0
  read : Difference Z d (fun z => (w z : Key))

theorem integral_row (d : ℕ) (Z : Finset Key) (pos : 0 < d) (size : d < Z.card) :
    ∃ w, Row Z d w := by
  obtain ⟨w,hw⟩ := difference_row d Z size
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (pos.trans size)
  let u (x : Key) : ℤ := (w x).val
  let v (x : Key) : ℤ := u x - if x=a then ∑ z : Key, u z else 0
  have cast (x : Key) : (u x : Key) = w x := by simp [u]
  have total : ((∑ z : Key, u z : ℤ) : Key) = 0 := by
    rw [Int.cast_sum]
    simpa only [cast] using hw.sum_zero pos
  refine ⟨v,?_,?_,?_⟩
  · intro x out
    have ne : x ≠ a := fun e => out (e.symm ▸ ha)
    simp [v,u,ne,hw.away x out]
  · simp [v,Finset.sum_sub_distrib]
  · have read : (fun z => (v z : Key)) = w := by
      funext z
      by_cases h : z=a
      · rw [show v z = u z - (∑ x : Key,u x) by simp [v,h],Int.cast_sub,cast,total,sub_zero]
      · simp [v,h,cast]
    rw [read]
    exact hw

end

section

open Shared93 Shared93.Dual Shared93.Orbit GapThree

open Shared93.Jet

/-- Congruence and evaluation are applied to the same integral
eleven-entry coefficient vector, at precisely the original q. -/
@[expose] def weigh (c : Coeff) (A : Key → Coeff) : Coeff :=
  fun i => ∑ z : Key, c z * A z i

theorem mass_weigh {R : Type} [CommRing R] (c : Coeff)
    (A : Key → Coeff) (f : Key → R) :
    mass (weigh c A) f = ∑ z : Key, (c z : R) * mass (A z) f := by
  have h := mass_sum Finset.univ (fun z => scale (c z) (A z)) f
  simp only [mass_scale] at h
  exact h

theorem ev_weigh (q : ℂ) (c : Coeff) (A : Key → Coeff) :
    ev q (weigh c A) = ∑ z : Key, (c z : ℂ) * ev q (A z) :=
  mass_weigh _ _ _

theorem ev_point (q : ℂ) (x : Key) : ev q (pulse x) = W q x :=
  mass_pulse _ _

end

section

open Shared93 Shared93.Dual Shared93.Orbit GapThree
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

open Shared93.Jet

/-- Only coordinates below 10 of the normalized divided power
series are used. The indicated top coefficient may itself vanish. -/
structure Starts (c : Coeff) (d : ℕ) (a : Key) : Prop where
  low : ∀ k, k < d → coeff c k = 0
  lead : coeff c d = a

variable {A B : Coeff} {i j : ℕ} {a b : Key}

theorem starts_pulse (x : Key) : Starts (pulse x) 0 1 := by
  refine ⟨fun _ h => by omega,?_⟩
  rw [coeff_zero,aug,mass_pulse]

theorem starts_linear (t : Key) {Z : Finset Key} {w : Coeff} (r : Row Z i w) :
    Starts (weigh w (fun z => pulse (z*t))) i (t^i / fact i) := by
  have read (k : ℕ) : coeff (weigh w (fun z => pulse (z*t))) k =
      (∑ z : Key, (w z : Key) * z^k) * (t^k / fact k) := by
    rw [coeff,mass_weigh,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    rw [mass_pulse,weight,mul_pow,div_eq_mul_inv,div_eq_mul_inv]
    ring
  constructor
  · intro k hk
    rw [read,r.read.early k hk,zero_mul]
  · rw [read,r.read.top,one_mul]

end

section

open Shared93 Shared93.Dual Shared93.Orbit GapThree
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

open Shared93.Jet

/-- The order-zero reader is an actual point of Z; higher readers are
the same integral divided differences used for the two-shared test. -/
structure Survey (Z : Finset Key) (i : ℕ) (w : Coeff) : Prop where
  off : ∀ z, z ∉ Z → w z=0
  start : ∀ t, Starts (weigh w (fun z => pulse (z*t))) i (t^i/fact i)

theorem survey_at (Z : Finset Key) (i : ℕ) (h : i<Z.card) :
    ∃ w, Survey Z i w := by
  by_cases z : i=0
  · subst i
    obtain ⟨a,ha⟩ := Finset.card_pos.mp h
    let w (t : Key) : ℤ := if t=a then 1 else 0
    have read (A : Key → Coeff) : weigh w A=A a := by
      funext t
      simp [weigh,w]
    refine ⟨w,fun t out => ite_eq_right (fun e : t = a => out (e.symm ▸ ha)),?_⟩
    intro t
    rw [read,pow_zero,show fact 0=1 by decide,div_one]
    exact starts_pulse _
  obtain ⟨w,r⟩ := integral_row i Z (by omega) h
  exact ⟨w,r.away,fun t => starts_linear t r⟩

variable {Z : Finset Key} {i j : ℕ} {w u : Coeff}
    {q : ℂ} {A B : Key → Coeff}

end

end Cyc22.GapTwo
