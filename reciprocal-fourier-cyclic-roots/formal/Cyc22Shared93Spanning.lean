module

public import Cyc22Shared93Budget
public import Cyc22Shared93PacketVocabulary

public section

open scoped BigOperators

namespace Cyc22.Shared93.Dual

open Jet Change
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact
variable {J : Type} {q : ℂ} {X : Finset Key} {r : ℕ} {k : J → Key}

theorem waves_free (hq : IsPrimitiveRoot q 22) (hw : window X r k) :
    free (Finset.range (r+1)) (fun i j => ev q (aligned X r i (k j))) := by
  obtain ⟨xr,rt,H,hr,hits⟩ := hw
  let A (i : ℕ) (j : J) := ev q (aligned X r i (k j))
  have paired (i : ℕ) (hi : i ∈ Finset.range (r+1)) (j : J) :
      specializes q (A i j / (slope q)^r) ((k j)^i) := by
    have small := Finset.mem_range.mp hi
    obtain ⟨low,up⟩ := begin_at X r i (by omega) xr rt (k j)
    rw [← up]
    exact after_dividing hq _ _ rt low
  have independent := nonsingular (reduction hq) (Finset.range (r+1))
    (fun i j => A i j / (slope q)^r) (fun i j => (k j)^i)
    paired (mono_free H hr k hits)
  intro v hv
  apply independent v
  intro j
  calc
    _ = mix (Finset.range (r+1)) A v j / (slope q)^r := by
      simp only [mix, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
    _ = 0 := by rw [show mix (Finset.range (r+1)) A v j = 0 from hv j, zero_div]

/-- Complex row weights from the delayed dual selector extended by zero. -/
noncomputable def rowSelector (q : ℂ) (X : Finset Key) (r i : ℕ) (x : Key) : ℂ :=
  if x ∈ X then (ev q symbol)^(r-i) * (integer (dual X i x) : ℂ) else 0

theorem selector_wave (hq : IsPrimitiveRoot q 22) (X : Finset Key)
    (r i : ℕ) (t : Key) :
    packet q X (rowSelector q X r i) t = ev q (aligned X r i t) := by
  rw [packet, aligned_ev hq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [rowSelector, ite_eq_left hx, mul_assoc]

theorem mixing (hq : IsPrimitiveRoot q 22) (X : Finset Key) (r : ℕ)
    (v : ℕ → ℂ) (t : Key) :
    packet q X (mix (Finset.range (r+1)) (rowSelector q X r) v) t =
      ∑ i ∈ Finset.range (r+1), v i * ev q (aligned X r i t) := by
  simp only [← selector_wave hq, packet, mix, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem expand (hq : IsPrimitiveRoot q 22) (hw : window X r k)
    (card : X.card = r+1) (u : Key → ℂ) :
    ∃ v : ℕ → ℂ, (∀ t, packet q X u t =
        ∑ i ∈ Finset.range (r+1), v i * ev q (aligned X r i t)) ∧
      ((∀ i ∈ Finset.range (r+1), v i = 0) → ∀ x ∈ X, u x = 0) := by
  let A := rowSelector q X r
  let s := Finset.range (r+1)
  let d (x : Key) := if x ∈ X then u x else 0
  have base : free s A := by
    intro v hv
    apply waves_free hq hw v
    intro j
    change (∑ i ∈ Finset.range (r+1), v i * ev q (aligned X r i (k j))) = 0
    rw [← mixing hq]
    unfold packet
    apply Finset.sum_eq_zero
    intro x _
    rw [show mix (Finset.range (r+1)) (rowSelector q X r) v x = 0 from hv x, zero_mul]
  have hA : ∀ i ∈ s, ∀ x, x ∉ X → A i x = 0 := by
    intro i _ x hx
    exact ite_eq_right hx
  obtain ⟨v,hv⟩ := Change.fill s (r+1) (by simp [s]) X (by simp [s,card]) A hA base
    d (fun _ h => ite_eq_right h)
  have point (x : Key) (hx : x ∈ X) : u x = mix s A v x :=
    (show u x = d x from (ite_eq_left hx).symm).trans (hv x)
  refine ⟨v, ?_, ?_⟩
  · intro t
    rw [← mixing hq]
    unfold packet
    apply Finset.sum_congr rfl
    intro x hx
    rw [point x hx]
  · intro zero x hx
    rw [point x hx]
    unfold mix
    apply Finset.sum_eq_zero
    intro i hi
    rw [zero i hi, zero_mul]

theorem packet_injective (hq : IsPrimitiveRoot q 22) (hw : window X r k)
    (card : X.card = r+1) (u : Key → ℂ) (hu : ∀ j, packet q X u (k j) = 0) :
    ∀ x ∈ X, u x = 0 := by
  obtain ⟨v,hv,read⟩ := expand hq hw card u
  exact read (waves_free hq hw v (fun j => (hv (k j)).symm.trans (hu j)))

end Cyc22.Shared93.Dual
