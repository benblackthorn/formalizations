module

public import ConductorDescent.NineMotion.Middle.Catalogue
import ConductorDescent.NineMotion.Middle.Discarded
import ConductorDescent.NineMotion.Middle.Nonzero
import ConductorDescent.NineMotion.Middle.Even
import Mathlib.Algebra.Field.ZMod

/-!
# Completeness of the catalogue

The preliminary exclusions and the disjoint blocks exhaust
the initial nonzero keys by cardinality. The zero key has
its own partition. Undo the initial choice of dilation at
the end.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Catalogue

open Scan Panel Certificates

variable {m : ℤ} {v : Weights}

theorem normal_listed (h : Conditions m v) (hn : Normal v) : Listed m v := by
  obtain ⟨u,hu,hv⟩ := representative h hn
  rcases starts h hn with he|he
  · rw [he] at hv
    exact even u (Nat.zero_le u) hu h hn he hv
  have hg := Tally.cover Pages.discarded nonzero (A := initial)
    (fun _ hx => hx.1) (fun _ hx => hx.1) (fun _ hx hy => hx.2 hy.2.1) initial_bound he
  exact (hg.resolve_left (fun hx => hx.2 (active h hn))).2.2 u hu h hn rfl hv

theorem exhaustive (h : Conditions m v) : Listed m v := by
  let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  obtain ⟨d,hd,hn⟩ := normalize v
  obtain ⟨r,hr,hm,e,he,ht⟩ := normal_listed (rotated h hd) hn
  refine ⟨r,hr,hm,e*d⁻¹,mul_ne_zero he (inv_ne_zero hd),?_⟩
  funext i
  have := congrFun ht (d⁻¹*i)
  simpa only [rotate,mul_inv_cancel_left₀ hd,mul_assoc] using this

end ConductorDescent.NineMotion.Middle.Catalogue
