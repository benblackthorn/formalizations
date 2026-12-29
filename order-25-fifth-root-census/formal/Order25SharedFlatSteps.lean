module

public import Order25Profile00001FlatReader
import Mathlib.Algebra.Field.ZMod

/-! Give the common final pivot data for elimination in the profile calculations. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- The pivot at (16,18) leaves precisely rows 20 through 24 nonzero. -/
@[expose] def fsd000 : FlatStep :=
  ⟨(16,18,1),[
    (20,"000000004100001000000000000000000000000000000"),
    (21,"000000004100001000010000000000000000000000000"),
    (22,"000000004100001000040000000000000000000000000"),
    (23,"000000004100001000020000000000000000000000000"),
    (24,"000000004100001000030000000000000000000000000")]⟩

/-- The inverse pivot 4 at (20,8) leaves four rows supported only in column 19. -/
@[expose] def fsd001 : FlatStep :=
  ⟨(20,8,4),[
    (21,"000000000000000000010000000000000000000000000"),
    (22,"000000000000000000040000000000000000000000000"),
    (23,"000000000000000000020000000000000000000000000"),
    (24,"000000000000000000030000000000000000000000000")]⟩

/-- The unit pivot at (21,17) leaves opposite rows supported in column 19. -/
@[expose] def fsd002 : FlatStep :=
  ⟨(21,17,1),[
    (23,"000000000000000000010000000000000000000000000"),
    (24,"000000000000000000040000000000000000000000000")]⟩

/-- The unit pivot at (21,17) leaves opposite rows with entries 1 and 4 in column 27. -/
@[expose] def fsd003 : FlatStep :=
  ⟨(21,17,1),[
    (23,"000000000000000000010000000131300344020430241"),
    (24,"000000000000000000040000000424200211030120314")]⟩

/-- The unit pivot at (21,17) leaves opposite rows with entries 1 and 4 in column 25. -/
@[expose] def fsd004 : FlatStep :=
  ⟨(21,17,1),[
    (23,"000000000000000000010000010432104320000030241"),
    (24,"000000000000000000040000040123401230000020314")]⟩

/-- The unit pivot at (21,19) leaves two opposite rows starting with 3 and 2 in column 26. -/
@[expose] def fsd005 : FlatStep :=
  ⟨(21,19,1),[
    (23,"000000000000000000000000003232334004011434314"),
    (24,"000000000000000000000000002323221001044121241")]⟩

/-- The unit pivot at (21,19) leaves two opposite rows starting with 4 and 1 in column 26. -/
@[expose] def fsd006 : FlatStep :=
  ⟨(21,19,1),[
    (23,"000000000000000000000000004141442002033242432"),
    (24,"000000000000000000000000001414113003022313123")]⟩

/-- The last pivot at (21,19) is one and leaves the zero matrix. -/
@[expose] def fsd007 : FlatStep :=
  ⟨(21,19,1),[]⟩

/-- The last pivot at (22,19) is one and leaves the zero matrix. -/
@[expose] def fsd008 : FlatStep :=
  ⟨(22,19,1),[]⟩

/-- The unit pivot at (22,22) leaves a zero residual matrix. -/
@[expose] def fsd009 : FlatStep :=
  ⟨(22,22,1),[]⟩

/-- The unit pivot at (22,26) leaves a zero residual matrix. -/
@[expose] def fsd010 : FlatStep :=
  ⟨(22,26,1),[]⟩

/-- The unit pivot at (23,19) leaves no nonzero rows. -/
@[expose] def fsd011 : FlatStep :=
  ⟨(23,19,1),[]⟩

/-- The final pivot at (23,26) has inverse two and leaves the zero matrix. -/
@[expose] def fsd012 : FlatStep :=
  ⟨(23,26,2),[]⟩

/-- The final pivot at (23,26) has inverse three and leaves the zero matrix. -/
@[expose] def fsd013 : FlatStep :=
  ⟨(23,26,3),[]⟩

/-- The final pivot at (23,26) has inverse four and leaves the zero matrix. -/
@[expose] def fsd014 : FlatStep :=
  ⟨(23,26,4),[]⟩

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
end
