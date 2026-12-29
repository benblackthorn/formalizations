module

public import BHT11DirectScreen

public section

noncomputable section
namespace BHT11Direct.Sectors

variable {q p r : ℕ} {ζ η : ℂ}

private theorem live (law : RootLaw q ζ) (x : ZMod q) : phase ζ x ≠ 0 := by
  intro h
  have e := law.plus x (-x)
  rw [add_neg_cancel,law.at_zero,h,zero_mul] at e
  exact one_ne_zero e

theorem drift_zero (law : RootLaw q ζ) (η : ℂ) (ρ : ZMod q →+* ZMod p)
    (u : (ZMod q)ˣ) (Y : Cell q p r → ℂ)
    (s a b : ZMod q) (c d : Word p r) (k : ZMod q) :
    drift ζ η ρ u Y a b c d s k = 0 ↔
      Y (site a b c d s k) =
        ratio ζ η ρ u (site a b c d s k) * Y (go u (site a b c d s k)) := by
  change phase ζ ((u : ZMod q) * bumpDiff s (s+tick u b) k) *
    (Y (site a b c d s k) - ratio ζ η ρ u (site a b c d s k) *
      Y (go u (site a b c d s k))) = 0 ↔ _
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (live law ((u : ZMod q)*bumpDiff s (s+tick u b) k))
    rw [mul_zero]
    exact h
  · intro h
    rw [h,sub_self,mul_zero]

variable [NeZero q] [NeZero p]

theorem band (χ : Characters q p ζ η) (ρ : ZMod q →+* ZMod p)
    (u : (ZMod q)ˣ) (n : ℕ) (hn : (n : ZMod q) = (u : ZMod q))
    (X : Surface q p r) (s b : ZMod q) (d : Word p r) :
    (∀ w U, probe ζ η ρ u n X s b w d U = 0) ↔
      ∀ a c k, drift ζ η ρ u (extract χ X) a b c d s k = 0 := by
  constructor
  · intro h a c k
    refine (χ.cyclic.read_zero (drift ζ η ρ u (extract χ X) a b c d s)).mp ?_ k
    intro x
    have e := ((χ.slice r).read_zero (probe ζ η ρ u n X s b (tick u x) d)).mpr
      (h (tick u x)) (-a,-c)
    rw [screen χ ρ u n hn,tick_back] at e
    exact e
  · intro h w U
    refine ((χ.slice r).read_zero (probe ζ η ρ u n X s b w d)).mp ?_ U
    rintro ⟨j,m⟩
    have e := screen χ ρ u n hn X s (-j) b w (-m) d
    rw [neg_neg,neg_neg] at e
    rw [e]
    exact (χ.cyclic.read_zero (drift ζ η ρ u (extract χ X) (-j) b (-m) d s)).mpr
      (h (-j) (-m)) _

theorem all_rows (χ : Characters q p ζ η) (ρ : ZMod q →+* ZMod p)
    (u : (ZMod q)ˣ) (n : ℕ) (hn : (n : ZMod q) = (u : ZMod q))
    (X : Surface q p r) :
    (∀ i t, response ζ η n X i t = 0) ↔
      ∀ P, extract χ X P = ratio ζ η ρ u P * extract χ X (go u P) := by
  constructor
  · intro h P
    rcases P with ⟨⟨a,b⟩,⟨c,d⟩,s,k⟩
    exact (drift_zero χ.base η ρ u (extract χ X) s a b c d k).mp
      ((band χ ρ u n hn X s b d).mp (fun w U => h _ _) a c k)
  · intro h i t
    rcases i with ⟨⟨s,z⟩,v⟩
    rcases t with ⟨⟨t,y⟩,w⟩
    let b := (u : ZMod q) * (t-s)
    let d : Word p r := fun j => ρ (u : ZMod q) * (v j - w j)
    have step : s+tick u b = t := by
      have he : tick u b = t-s := unit_left u (tick_back u b)
      rw [he]
      ring
    have shift : pulse ρ u d = v-w := by
      funext j
      change ρ (↑(u⁻¹) : ZMod q) * (ρ (u : ZMod q) * (v j - w j)) = v j - w j
      rw [← mul_assoc,← map_mul]
      simp
    have diff : ((z,v) : Slice q p r) - (z-y,pulse ρ u d) = (y,w) := by
      change (z-(z-y),v-pulse ρ u d) = (y,w)
      rw [shift,sub_sub_cancel,sub_sub_cancel]
    have g := (band χ ρ u n hn X s b d).mpr (fun a c k =>
      (drift_zero χ.base η ρ u (extract χ X) s a b c d k).mpr (h _)) (z-y) (z,v)
    rw [probe,step,diff] at g
    exact g

theorem ordered (χ : Characters q p ζ η) (ρ : ZMod q →+* ZMod p)
    (u : (ZMod q)ˣ) (n : ℕ) (hn : (n : ZMod q) = (u : ZMod q))
    (X : Surface q p r) :
    (∀ i t, i ≠ t → response ζ η n X i t = 0) ↔
      ∀ P, extract χ X P = ratio ζ η ρ u P * extract χ X (go u P) := by
  rw [← all_rows χ ρ u n hn X]
  constructor
  · intro h i t
    by_cases e : i = t
    · subst t
      simp [response,summand]
    exact h i t e
  · exact fun h i t _ => h i t

end BHT11Direct.Sectors
