module

public import Cyc22FixtureNineRank
public import Cyc22FixtureOuterAP
public import Cyc22FixtureSkew
public import Cyc22FixtureAffine

public section

/- The three sources have independent arithmetic. Only then do we
apply the common affine covariance, at a fixed target root q. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport

/-- Choice among the reference, outer progression and skew minor pairs. -/
@[expose]
def Prototype (X Y : Nine) : Prop :=
  (X = U ∧ Y = V) ∨
  (X = OuterAP.X ∧ Y = OuterAP.Y) ∨
  (X = Skew.X ∧ Y = Skew.Y)

theorem rank_at_prototype
    {K : Type} [Field K] [CharZero K] {X Y : Nine} (kind : Prototype X Y)
    {q : K} (hq : IsPrimitiveRoot q 22) : (table q X Y).rank = 8 := by
  rcases kind with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact rank_eight hq
  · exact OuterAP.rank hq
  · exact Skew.rank hq

theorem rank_at_orbit
    {K : Type} [Field K] [CharZero K] {q : K} (hq : IsPrimitiveRoot q 22)
    {I J : Type} [Fintype I] [Fintype J]
    {X Y : Nine} (kind : Prototype X Y)
    (R : I → G) (S : J → G) (p : I ≃ Fin 9) (s : J ≃ Fin 9)
    (a b c d e : G) (unit : a*b*e = 1)
    (hr : ∀ i, R i = a * X (p i) + c)
    (hs : ∀ j, S j = b * Y (s j) + d) :
    (table q R S).rank = 8 :=
  affine_rank hq X Y R S p s a b c d e unit hr hs
    (fun _ hz => rank_at_prototype kind hz)

end Cyc22.Eleven.Fixture.Transport
end
