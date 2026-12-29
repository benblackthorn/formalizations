module

public import BHT11DirectProject

public section

noncomputable section
namespace BHT11Direct.Sectors

variable {q p r : ℕ} {ζ η : ℂ}

/-- Phase of the change in the row-indicator difference after the prescribed column step. -/
def slope (ζ : ℂ) (u : (ZMod q)ˣ) (s t a k : ZMod q) :=
  phase ζ ((u : ZMod q) * (bumpDiff s t (k+tick u a) - bumpDiff s t k))

theorem adjusted (law : RootLaw q ζ) (u : (ZMod q)ˣ) (s t w a k : ZMod q) :
    lead ζ u s t w (k+tick u a) * phase ζ ((-a)*w) =
      lead ζ u s t w k * slope ζ u s t a k := by
  unfold lead slope
  rw [← law.plus,← law.plus]
  apply congrArg (phase ζ)
  calc
    _ = (u : ZMod q) * (w*k + bumpDiff s t k) +
        (u : ZMod q) * (bumpDiff s t (k+tick u a) - bumpDiff s t k) +
        ((u : ZMod q)*tick u a - a)*w := by ring
    _ = _ := by rw [tick_back,sub_self,zero_mul,add_zero]

theorem split_lead (χ : Characters q p ζ η) (u : (ZMod q)ˣ) (s t w k : ZMod q) :
    lead ζ u s t w k = χ.cyclic.pair ((u : ZMod q)*w) k *
      phase ζ ((u : ZMod q)*bumpDiff s t k) := by
  change phase ζ ((u : ZMod q)*(w*k+bumpDiff s t k)) =
    phase ζ ((u : ZMod q)*w*k) * phase ζ ((u : ZMod q)*bumpDiff s t k)
  rw [← χ.base.plus]
  exact congrArg (phase ζ) (by ring)

variable [NeZero q]

theorem slide (χ : Characters q p ζ η) (u : (ZMod q)ˣ) (s t w a : ZMod q)
    (A B : ZMod q → ℂ) (C : ℂ) :
    (∑ k, lead ζ u s t w k * (A k - (phase ζ ((-a)*w) * C) * B k)) =
      χ.cyclic.read (fun k => phase ζ ((u : ZMod q)*bumpDiff s t k) *
        (A k - (C * slope ζ u s t a k) * B (k+tick u a))) ((u : ZMod q)*w) := by
  let shift : Equiv.Perm (ZMod q) :=
    ⟨fun k => k+tick u a,fun k => k-tick u a,
      fun k => add_sub_cancel_right k _,fun k => sub_add_cancel k _⟩
  have perm := Equiv.sum_comp shift
    (fun k => lead ζ u s t w k * ((phase ζ ((-a)*w) * C) * B k))
  unfold Pairing.read
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [← perm]
  refine congrArg₂ (fun x y : ℂ => x-y) ?_ ?_
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [split_lead χ u s t w k,mul_assoc]
  · refine Finset.sum_congr rfl fun k _ => ?_
    change lead ζ u s t w (k+tick u a) *
      ((phase ζ ((-a)*w) * C) * B (k+tick u a)) = _
    calc
      _ = (lead ζ u s t w (k+tick u a) * phase ζ ((-a)*w)) * (C * B (k+tick u a)) := by ring
      _ = _ := by rw [adjusted χ.base,split_lead χ u s t w k]; ring

/-- Phase-weighted residual measuring failure of transport to the next frequency cell. -/
@[expose] def drift (ζ η : ℂ) (ρ : ZMod q →+* ZMod p) (u : (ZMod q)ˣ)
    (Y : Cell q p r → ℂ) (a b : ZMod q) (c d : Word p r) (s k : ZMod q) : ℂ :=
  let P := site a b c d s k
  phase ζ ((u : ZMod q) * bumpDiff s (s+tick u b) k) *
    (Y P - ratio ζ η ρ u P * Y (go u P))

theorem screen [NeZero p] (χ : Characters q p ζ η)
    (ρ : ZMod q →+* ZMod p) (u : (ZMod q)ˣ) (n : ℕ)
    (hn : (n : ZMod q) = (u : ZMod q)) (X : Surface q p r)
    (s a b w : ZMod q) (c d : Word p r) :
    (χ.slice r).read (probe ζ η ρ u n X s b w d) (-a,-c) =
      χ.cyclic.read (drift ζ η ρ u (extract χ X) a b c d s) ((u : ZMod q)*w) := by
  rw [probe_image χ ρ u n hn]
  exact slide χ u s (s+tick u b) w a
    (fun k => extract χ X (site a b c d s k))
    (fun k => extract χ X (site a b c d (s+tick u b) k))
    (clockPhase η ρ u c d)

end BHT11Direct.Sectors
