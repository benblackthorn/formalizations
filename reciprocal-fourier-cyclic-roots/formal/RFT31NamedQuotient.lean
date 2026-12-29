module

public import RFT31NamedRelation

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NamedNine

/-- Chosen representative index of a listed pair. -/
noncomputable def namedIndex (x : ListedItem) : Index :=
  Classical.choose (namedExists x)

theorem namedSpec (x : ListedItem) : ReaderSame (key (namedIndex x)) x.val :=
  Classical.choose_spec (namedExists x)

theorem namedInvariant (x y : ListedItem) (h : readRelation x y) :
    namedIndex x = namedIndex y :=
  namedUnique (readerTrans (namedSpec x) h) (namedSpec y)

/-- Representative index on equivalence classes of listed pairs. -/
noncomputable def readClass : ListedClasses → Index :=
  Quot.lift namedIndex namedInvariant

/-- Representative paired with its witness of inclusion in the list. -/
def listedKey (k : Index) : ListedItem :=
  ⟨key k, firstInput k, firstRead k⟩

/-- Class of a chosen roster representative. -/
def emitKey (k : Index) : ListedClasses :=
  Quot.mk readRelation (listedKey k)

theorem readEmit (k : Index) : readClass (emitKey k) = k :=
  (keySeparation _ k).mp (namedSpec (listedKey k))

theorem emitRead (c : ListedClasses) : emitKey (readClass c) = c := by
  refine Quot.inductionOn c ?_
  intro x
  change Quot.mk readRelation (listedKey (namedIndex x)) = Quot.mk readRelation x
  apply Quot.sound
  exact namedSpec x

/-- Bijection between the listed classes and the 49 indices. -/
noncomputable def actualClassifier : ListedClasses ≃ Index where
  toFun := readClass
  invFun := emitKey
  left_inv := emitRead
  right_inv := readEmit

theorem actualClassifier_iff (x : ListedItem) (k : Index) :
    actualClassifier (Quot.mk readRelation x) = k ↔ ReaderSame (key k) x.val := by
  change namedIndex x = k ↔ _
  constructor
  · rintro rfl
    exact namedSpec x
  · exact namedUnique (namedSpec x)

theorem classCount : Nat.card ListedClasses = 49 :=
  (Nat.card_congr actualClassifier).trans (Nat.card_fin 49)

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NamedNine
