module

public import BHP8TrackImage
public import BHP8SyncActions

public section

/- The receiver sees positive words with their original inverse ticks.
   Its inverse clause allows any supplied pair of inverse functions. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge

open Butson.EightMoment.Rotation.Circles (Direct)
open Butson.EightMoment.Rotation.Circles.Sync
  (Move letter firstMove secondMove)
open Butson.EightMoment.Rotation.Circles.Sync.External (FinStarts cover_fin)

variable {D : Type} [Group D]

private theorem recover_inverse (a : D → Move) (oa : a 1 = id)
    (pa : ∀ x y, a (x*y) = a x ∘ a y) {x : D} {f : Move}
    (hf : f ∘ a x = id) : a x⁻¹ = f := by
  have e := pa x x⁻¹
  rw [mul_inv_cancel, oa] at e
  funext p
  exact (congrFun hf (a x⁻¹ p)).symm.trans (congrArg f (congrFun e p).symm)

variable [TopologicalSpace D] {q : ℕ} [NeZero q]
    [IsTopologicalGroup (Track D q)] [CompactSpace (Track D q)]
    [FirstCountableTopology (Track D q)]

theorem visible_starts (h : 8 ∣ q) (Ω : (ZMod 8)ˣ → D) (a b : D → Move)
    (ca : Continuous a) (cb : Continuous b) (oa : a 1 = id) (ob : b 1 = id)
    (pa : ∀ x y, a (x*y) = a x ∘ a y) (pb : ∀ x y, b (x*y) = b x ∘ b y)
    (ha : ∀ i, a (Ω (letter i)) = firstMove i)
    (hb : ∀ i, b (Ω (letter i)) = secondMove i) :
    FinStarts h (visible h Ω a b) where
  one := (mem_visible h Ω a b id id 0).mpr
    ⟨1,(wordHull (generator h Ω)).one_mem,oa,ob,rfl⟩
  mul := by
    intro x y f g i j hx hy
    rw [mem_visible] at hx hy ⊢
    obtain ⟨u,hu,ux,uy,ui⟩ := hx
    obtain ⟨v,hv,vf,vg,vj⟩ := hy
    refine ⟨u*v,(wordHull (generator h Ω)).mul_mem hu hv,?_,?_,?_⟩
    · change a (u.1 * v.1) = _
      rw [pa,ux,vf]
    · change b (u.1 * v.1) = _
      rw [pb,uy,vg]
    · change u.2.toAdd + v.2.toAdd = _
      rw [ui,vj]
  inv := by
    intro x y i hx f g hf _ hg _
    rw [mem_visible] at hx
    obtain ⟨u,hu,ux,uy,ui⟩ := hx
    rw [← ux] at hf
    rw [← uy] at hg
    refine ⟨(u⁻¹).2.toAdd,?_,?_⟩
    · rw [← ui]
      exact ((standard D q).step u u⁻¹).symm.trans
        (congrArg (standard D q).tick (mul_inv_cancel u))
    · rw [mem_visible]
      exact ⟨u⁻¹,hull_inv (generator h Ω) hu,recover_inverse a oa pa hf,
        recover_inverse b ob pb hg,rfl⟩
  zero_closed := visible_zero h Ω a b ca cb
  start := by
    intro i w hw
    let p : ↥(Set.univ : Set (ZMod q)ˣ) := ⟨w,Set.mem_univ _⟩
    refine ⟨(generator h Ω p).2.toAdd,rfl,?_⟩
    rw [mem_visible]
    refine ⟨generator h Ω p,hull_letter (generator h Ω) p,?_,?_,rfl⟩
    · change a (Ω (ZMod.unitsMap h w)) = _
      rw [hw,ha]
    · change b (Ω (ZMod.unitsMap h w)) = _
      rw [hw,hb]

theorem dense_action (h : 8 ∣ q) (Ω : (ZMod 8)ˣ → D) (a b : D → Move)
    (ca : Continuous a) (cb : Continuous b) (oa : a 1 = id) (ob : b 1 = id)
    (pa : ∀ x y, a (x*y) = a x ∘ a y) (pb : ∀ x y, b (x*y) = b x ∘ b y)
    (ha : ∀ i, a (Ω (letter i)) = firstMove i)
    (hb : ∀ i, b (Ω (letter i)) = secondMove i)
    (da : ∀ x, Direct (-2/3) (-1/5) (a x))
    (db : ∀ x, Direct 0 (1/3) (b x))
    (sep : ∀ x y, a x = a y → b x = b y → x = y) :
    DenseRange (denseWord (generator h Ω)) := by
  apply dense_of_hull
  intro x
  have starts := visible_starts h Ω a b ca cb oa ob pa pb ha hb
  have covers := cover_fin starts (da x.1) (db x.1) x.2.toAdd
  obtain ⟨y,hy,ea,eb,et⟩ := (mem_visible h Ω a b _ _ _).mp covers
  have e : y = x := Prod.ext (sep y.1 x.1 ea eb) (Multiplicative.toAdd.injective et)
  exact e ▸ hy

end Butson.EightMoment.PeakBridge
end
