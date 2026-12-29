module

public import RFT31AnchorStatement
public import RFT31GraphLift

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed.Anchor

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {w x : ZMod n → ℂ} {ω : ℂ}

theorem individual (hω : IsPrimitiveRoot ω n) (hk : ω ∈ K)
    (hx : torsion x) (hw : ∀ k, profile ω x k ∈ K) :
    compatible K (profile ω x) := by
  rw [profile_eq hω hx] at hw ⊢
  intro q a m hq _ hn P hp hP k l he
  exact sparse_lift hω hk (fun j => Or.inr (hx j)) hw P hp hq hn hP he

omit [NeZero n] in
theorem subtract {u : ZMod n → ℂ} (hw : compatible K w) (hu : compatible K u) :
    compatible K (fun k => w k - u k) := by
  intro q a m hq ha hn P hp hP k l he
  obtain ⟨U, V, hU, hV, hv⟩ := hw q a m hq ha hn P hp hP k l he
  obtain ⟨S, T, hS, hT, ht⟩ := hu q a m hq ha hn P hp hP k l he
  refine ⟨U - S, V - T, ?_, ?_, ?_⟩
  · change (U : ℂ) - S = _
    rw [hU, hS]
  · change (V : ℂ) - T = _
    rw [hV, hT]
  · rw [map_sub, map_sub, hv, ht]

theorem char_at {q : ℕ} (hq : q.Prime) (P : Ideal (integers K)) (hp : P.IsPrime)
    (hP : (q : integers K) ∈ P) : CharP (↥(integers K) ⧸ P) q := by
  let : P.IsPrime := hp
  exact (CharP.charP_iff_prime_eq_zero hq).mpr (by
    simpa only [map_natCast] using (Ideal.Quotient.eq_zero_iff_mem (I := P)).mpr hP)

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed.Anchor
