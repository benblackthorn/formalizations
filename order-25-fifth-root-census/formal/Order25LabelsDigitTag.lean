module

public import Order25LabelsDigitReadback

public section

/- R,S take canonical labels to the supplied table's two axes.
   Read off the original exponents using the two actual gauges. -/
namespace LegendrePairs.QuinticTranslation.DigitSix

open LegendrePairs.QuinticTranslation.LabelGuard (Reads)

theorem fixed_axes (A : Raw) (R S : Axis) (n : Fin 6) :
    scan A R S=some n ↔ legal A ∧
      ∃ f g : Point → F, Reads ⟨R,S,f,g⟩ (digits A) (member n) := by
  rw [scan_iff]
  constructor
  · rintro ⟨ok,h⟩
    refine ⟨ok,fun i => -digits A (R i) (S o),
      fun j => -digits A (R o) (S j)+digits A (R o) (S o),?_⟩
    intro i j
    change member n i j = digits A (R i) (S j) + -digits A (R i) (S o) +
      (-digits A (R o) (S j)+digits A (R o) (S o))
    rw [← h i j]
    unfold corner
    ring
  · rintro ⟨ok,f,g,h⟩
    refine ⟨ok,?_⟩
    intro i j
    have read (x y : Point) : member n x y=digits A (R x) (S y)+f x+g y := h x y
    calc
      corner A R S i j = member n i j - member n i o - member n o j + member n o o := by
        unfold corner
        rw [read i j,read i o,read o j,read o o]
        ring
      _ = _ := by rw [(edges n i).1,(edges n j).2,(edges n o).1]; ring

end LegendrePairs.QuinticTranslation.DigitSix
