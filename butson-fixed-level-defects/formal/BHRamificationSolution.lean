module

public import BHRamificationStatement

import BHRamificationAssembly
import BHRamificationCubic
import BHRamificationLift
import BHRamificationFrame
import BHRamificationReciprocal
import BHRamificationMatching
import BHRamificationRecovery

public section

noncomputable section

namespace BHRamification

open BHWholeGerm (Point Seed Solution)
open BHPrintedPair.P8 (base)
open Filter
open scoped Topology

/-- The local analytic family and its left inverse in the original labelling.
The cited reconstruction implication is used only for physicality. -/
theorem answer : claim := by
  intro reconstruction h d
  obtain ⟨θ,L⟩ := lift h d
  obtain ⟨X,P,hx,hp,A,regular⟩ := matched h L
  let F : Point → Seed := fun v => unframe (assemble (phases v (θ v)) (X v) (P v))
  have origin : F 0 = base := by
    unfold F
    rw [L.1, phases_zero, hx, hp, assemble_seed h, unframe_seed]
  have family : ∀ᶠ v in 𝓝 0, Solution (F v) ∧ recover (F v) = v := by
    filter_upwards [regular,L.2.2,recover_near] with v guards angles read
    obtain ⟨de,r,s⟩ := guards
    obtain ⟨torus,_,_,_,eq,disc⟩ := angles
    have H := reconstruction _ _ _ _ torus eq de r s
      (by rw [disc, Complex.ofReal_im])
      (by rw [disc, Complex.ofReal_re]
          exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
    have product := root_product r.2.2.1 r.2.2.2.1
    exact ⟨unframe_solution H, read (θ v) (X v) (P v) (F v) (frame_unframe H)
      product (w_ne r.2.1)⟩
  exact ⟨F,recover,origin,analytic_unframe A,analytic_recover h,
    family.mono fun _ e => e.1, family.mono fun _ e => e.2⟩

end BHRamification
end
