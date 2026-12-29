module

public import Cyc22FixtureNineFirst
public import Cyc22FixtureNineSecond
public import Cyc22PrimitiveEleven

public section

/- One actual ordered square, not a count or a checker on other masks.
Both primality instances remain visible inputs to the rank transfer. -/
noncomputable section
namespace Cyc22.Eleven.Fixture

theorem rank_eight
    {K : Type} [Field K] [CharZero K]
    {q : K} (hq : IsPrimitiveRoot q 22) : (original q).rank = 8 := by
  have hn := negative11 hq
  obtain ⟨hz, hi⟩ := primitive_data hn
  rw [← original_eq q hn.pow_eq_one]
  exact sample_rank hz hi First.good Second.good A (by decide) ρ κ
    (Or.inl ⟨0, First.live⟩) (fun _ => First.upper) (fun _ => Second.upper)

end Cyc22.Eleven.Fixture
end
