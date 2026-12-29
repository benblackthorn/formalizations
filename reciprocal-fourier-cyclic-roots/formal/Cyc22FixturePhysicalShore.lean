module

public import Cyc22FixtureFibreCount

public section

open scoped BigOperators

/- One physical shore in ZMod 22. Slope and translation are both
literal: an odd translation really does interchange the two bits. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport.Cover

/-- Affine movement of a site by a multiplier and a shift. -/
@[expose] def move (a c x : G) : G := a*x+c
/-- Underlying shore of a nine-site tuple. -/
@[expose]
def base (X : Nine) : Shore := Finset.univ.image X
/-- Images of the nine sites under a specified affine move. -/
def image9 (X : Nine) (a c : G) : Shore :=
  Finset.univ.image fun i => move a c (X i)

theorem move_injective {a e : G} (ha : e*a=1) (c : G) :
    Function.Injective (move a c) := by
  intro x y h
  unfold move at h
  have t : a*x = a*y := add_right_cancel h
  have z := congrArg (fun v : G => e*v) t
  change e*(a*x) = e*(a*y) at z
  simpa only [← mul_assoc,ha,one_mul] using z

theorem image9_mem {X : Nine} {a c x : G} :
    x ∈ image9 X a c ↔ ∃ i, move a c (X i) = x := by
  simp only [image9,Finset.mem_image,Finset.mem_univ,true_and]

theorem image9_base (X : Nine) (a c : G) :
    image9 X a c = (base X).image (move a c) := by
  rw [base,Finset.image_image]; rfl

theorem image9_count {X : Nine} (hx : Function.Injective X) {a e : G}
    (ha : e*a=1) (c : G) : (image9 X a c).card = 9 := by
  have inj : Function.Injective (fun i => move a c (X i)) :=
    (move_injective ha c).comp hx
  rw [image9,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]

theorem image9_sum {X : Nine} (hx : Function.Injective X) {a e : G}
    (ha : e*a=1) (c : G) :
    (∑ x ∈ image9 X a c, x) = a*(∑ i, X i)+9*c := by
  have inj : Function.Injective (fun i => move a c (X i)) :=
    (move_injective ha c).comp hx
  rw [image9,Finset.sum_image (fun _ _ _ _ h => inj h)]
  simp only [move,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp

theorem motion_image {w : Shore} {X : Nine} (hx : Function.Injective X) :
    Motion w X ↔ ∃ a c e : G, e*a=1 ∧ image9 X a c = w := by
  constructor
  · rintro ⟨p,a,c,e,ha,h⟩
    refine ⟨a,c,e,ha,?_⟩
    apply Finset.ext
    intro x
    rw [image9_mem]
    constructor
    · rintro ⟨i,rfl⟩
      have hh := h (p.symm i)
      rw [p.apply_symm_apply] at hh
      have mem : key w (p.symm i) ∈ w := (p.symm i).property
      rw [hh] at mem
      exact mem
    · intro hw
      exact ⟨p ⟨x,hw⟩,(h ⟨x,hw⟩).symm⟩
  · rintro ⟨a,c,e,ha,rfl⟩
    let f : Fin 9 → ↥(image9 X a c) :=
      fun i => ⟨move a c (X i),image9_mem.mpr ⟨i,rfl⟩⟩
    have bij : Function.Bijective f := by
      constructor
      · intro i j h
        exact hx (move_injective ha c (congrArg (key (image9 X a c)) h))
      · intro x
        obtain ⟨i,hi⟩ := image9_mem.mp x.property
        exact ⟨i,Subtype.ext hi⟩
    let p := Equiv.ofBijective f bij
    exact ⟨p.symm,a,c,e,ha,fun x =>
      congrArg (key (image9 X a c)) (p.apply_symm_apply x).symm⟩

end Cyc22.Eleven.Fixture.Transport.Cover
end
