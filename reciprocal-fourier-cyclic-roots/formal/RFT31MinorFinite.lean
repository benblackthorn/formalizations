module

public import RFT31MinorStatement
public import RFT31MinorBridge
import Mathlib.Data.Set.Finite.Lattice

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n] {ω : ℂ} {x v : ZMod n → ℂ} {d C : ℕ}

theorem finite_bank (n N : ℕ) [NeZero n] (hn : 0 < N) :
    ({x : ZMod n → ℂ | ∀ j, x j ^ N = 1}).Finite := by
  let : NeZero N := ⟨hn.ne'⟩
  let ξ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hξ : IsPrimitiveRoot ξ N := Complex.isPrimitiveRoot_exp N hn.ne'
  let read (a : ZMod n → Fin N) (j : ZMod n) := ξ ^ (a j).val
  apply (Set.finite_range read).subset
  intro x hx
  have he (j : ZMod n) : ∃ i : Fin N, ξ ^ i.val = x j := by
    obtain ⟨k, hk, hh⟩ := hξ.eq_pow_of_pow_eq_one (hx j)
    exact ⟨⟨k, hk⟩, hh⟩
  choose a ha using he
  exact ⟨a, funext ha⟩

theorem finite_certificates (hc : 0 < C) {S : Set (ZMod n → ℂ)}
    (h : ∀ x ∈ S, certificate x d C) : S.Finite := by
  let bank (k : Fin (2 ^ (n - 1))) :=
    {x : ZMod n → ℂ | ∀ j, x j ^ (multiplier n d C * (k.val + 1)) = 1}
  have hf : (⋃ k, bank k).Finite := Set.finite_iUnion fun k =>
    finite_bank n _ (Nat.mul_pos (multiplier_pos n d C hc) (Nat.succ_pos k.val))
  apply hf.subset
  intro x hx
  obtain ⟨r, hr, hb, hh⟩ := h x hx
  let k : Fin (2 ^ (n - 1)) := ⟨r - 1, by omega⟩
  apply Set.mem_iUnion.mpr
  refine ⟨k, ?_⟩
  have hk : k.val + 1 = r := Nat.sub_add_cancel hr
  change ∀ j, x j ^ (multiplier n d C * (k.val + 1)) = 1
  rw [hk]
  exact hh

theorem controls (hc : 0 < C) {S : Set (ZMod n → ℂ)}
    (h : ∀ x ∈ S, certificate x d C) : controlled S d C :=
  ⟨finite_certificates hc h, fun x hx => ⟨h x hx, numerical_bound hc (h x hx)⟩⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed
