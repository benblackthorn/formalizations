module

public import BHP7Six
public import BHP7OcticPivot
public import BHP7JointPivot

public section

/- Same table for all four tests. The middle value is checked, not trusted.
   Every Schur row is required, including all selected rows. -/
namespace Butson.EightGap.Spin.Digits.Six

/-- Exact pivot, free-column and reconstruction identities over the eighth-root ring. -/
structure SingleTicket (b : Bool) (r d : ℕ) (m : ℤ) where
  /-- Complete ordering of the 36 cells into pivot and free positions. -/
  e : (Fin r ⊕ Fin d) ≃ Cell
  /-- Chosen pivot rows among the 36 single-system equations. -/
  ρ : Fin r → Cell
  /-- Eighth-root numerator for the inverse of the selected pivot block. -/
  N : Matrix (Fin r) (Fin r) Octic
  /-- Eighth-root numerator for the coefficients of the free columns. -/
  T : Matrix (Fin r) (Fin d) Octic
  /-- Multiplication by the pivot block gives `m` times the identity. -/
  pivot : ∀ i j, Octic.dot (fun k => N i k)
    (fun k => Octic.entry table b (ρ k) (Scaled.piv e j)) =
      if i = j then Octic.integer m else Octic.integer 0
  /-- Applying the numerator to the selected free columns recovers `T`. -/
  middle : ∀ i j, Octic.dot (fun k => N i k)
    (fun k => Octic.entry table b (ρ k) (Scaled.free e j)) = T i j
  /-- Every free column times `m` is reconstructed from the pivot columns. -/
  schur : ∀ x j, Octic.mul (Octic.integer m) (Octic.entry table b x (Scaled.free e j)) =
    Octic.dot (fun i => Octic.entry table b x (Scaled.piv e i)) (fun i => T i j)

/-- Exact integer identities for the stacked rational coefficient equations. -/
structure JointTicket (b : Bool) (r d : ℕ) (m : ℤ) where
  /-- Complete pivot and free ordering of the 36 phase coordinates. -/
  e : (Fin r ⊕ Fin d) ≃ Cell
  /-- Chosen cell and coefficient degree of each pivot equation. -/
  ρ : Fin r → Cell × Fin (Nat.totient 8)
  /-- Integral numerator for the inverse of the selected coefficient block. -/
  N : Matrix (Fin r) (Fin r) ℤ
  /-- Integral numerator expressing free columns in terms of the selected columns. -/
  T : Matrix (Fin r) (Fin d) ℤ
  /-- The inverse numerator times the selected coefficient block is `mI`. -/
  pivot : ∀ i j, (∑ k, N i k * Octic.joint table b (ρ k) (Scaled.piv e j)) =
    if i = j then m else 0
  /-- The inverse numerator applied to the selected free columns yields `T`. -/
  middle : ∀ i j, (∑ k, N i k * Octic.joint table b (ρ k) (Scaled.free e j)) = T i j
  /-- The scaled free-column relation holds on every cell and coefficient degree. -/
  schur : ∀ x j, m * Octic.joint table b x (Scaled.free e j) =
    ∑ i, Octic.joint table b x (Scaled.piv e i) * T i j

private theorem fromPivot {K J : Type} [Field K] [Fintype J]
    {r d : ℕ} {p : PivotFrame K J Cell r d} {B : Matrix J Cell K} (hp : p.Pass B) :
    ∃ f : Frame K J Cell d, f.Checks B :=
  ⟨p.frame B, PivotFrame.checks p B hp⟩

theorem printed_readout {z : ℂ} (hz : IsPrimitiveRoot z 8)
    (sp : SingleTicket true 21 15 24) (sm : SingleTicket false 31 5 192)
    (jp : JointTicket true 24 12 36) (jm : JointTicket false 34 2 288) :
    (∀ {J : Type} [Fintype J] [LinearOrder J] [Nonempty J] (K : Matrix J J ℝ),
      RealHadamard K → Readout K (input table z)) ∧
    ∀ r : ℕ, RealHadamard (dyadic r) ∧ Readout (dyadic r) (input table z) := by
  obtain ⟨a, ha⟩ := fromPivot (Octic.single_pass hz table true sp.e sp.ρ sp.N sp.T
    24 (by norm_num) sp.pivot sp.middle sp.schur)
  obtain ⟨b, hb⟩ := fromPivot (Octic.single_pass hz table false sm.e sm.ρ sm.N sm.T
    192 (by norm_num) sm.pivot sm.middle sm.schur)
  obtain ⟨c, hc⟩ := fromPivot (Octic.joint_pass hz table true jp.e jp.ρ jp.N jp.T
    36 (by norm_num) jp.pivot jp.middle jp.schur)
  obtain ⟨d, hd⟩ := fromPivot (Octic.joint_pass hz table false jm.e jm.ρ jm.N jm.T
    288 (by norm_num) jm.pivot jm.middle jm.schur)
  exact checked_readout hz table (rows hz) (cols hz) (0, 0) (2, 3) primitive_digit.2
    { sp := a, sm := b, jp := c, jm := d } ha hb hc hd

end Butson.EightGap.Spin.Digits.Six
