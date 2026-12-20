module
public import CensusDefinitions
public section
namespace Census.Terminal
/-- The prime field admitting both the alphabet and the time character. -/
abbrev P := 111109
/-- This value has order 47 and is carried to its inverse by conjugation. -/
@[expose] def root : ModEisenstein P := ⟨93471, 30490⟩
/-- The two natural-number coordinates of an Eisenstein value. -/
abbrev Coordinates := ℕ × ℕ
/-- Coordinates of each of the three letters times each power of the time character. -/
@[expose] def weights : Array (Coordinates × Coordinates × Coordinates) :=
  #[
    ((1, 0), (0, 1), (111108, 111108)),
    ((93471, 30490), (80619, 62981), (48128, 17638)),
    ((2747, 89892), (21217, 23964), (87145, 108362)),
    ((21670, 19910), (91199, 1760), (109349, 89439)),
    ((43176, 39722), (71387, 3454), (107655, 67933)),
    ((78227, 17846), (93263, 60381), (50728, 32882)),
    ((71078, 55718), (55391, 15360), (95749, 40031)),
    ((94982, 6986), (104123, 87996), (23113, 16127)),
    ((1799, 49830), (61279, 63078), (48031, 109310)),
    ((34178, 33189), (77920, 989), (110120, 76931)),
    ((94032, 89810), (21299, 4222), (106887, 17077)),
    ((73141, 76791), (34318, 107459), (3650, 37968)),
    ((68008, 21770), (89339, 46238), (64871, 43101)),
    ((5526, 59072), (52037, 57563), (53546, 105583)),
    ((57724, 86372), (24737, 82461), (28648, 53385)),
    ((90202, 47601), (63508, 42601), (68508, 20907)),
    ((49272, 104555), (6554, 55826), (55283, 61837)),
    ((92540, 102061), (9048, 101588), (9521, 18569)),
    ((71672, 68627), (42482, 3045), (108064, 39437)),
    ((14924, 44455), (66654, 81578), (29531, 96185)),
    ((84559, 26069), (85040, 58490), (52619, 26550)),
    ((105550, 24670), (86439, 80880), (30229, 5559)),
    ((71134, 51438), (59671, 19696), (91413, 39975)),
    ((51360, 39545), (71564, 11815), (99294, 59749)),
    ((11815, 71564), (39545, 51360), (59749, 99294)),
    ((19696, 59671), (51438, 71134), (39975, 91413)),
    ((80880, 86439), (24670, 105550), (5559, 30229)),
    ((58490, 85040), (26069, 84559), (26550, 52619)),
    ((81578, 66654), (44455, 14924), (96185, 29531)),
    ((3045, 42482), (68627, 71672), (39437, 108064)),
    ((101588, 9048), (102061, 92540), (18569, 9521)),
    ((55826, 6554), (104555, 49272), (61837, 55283)),
    ((42601, 63508), (47601, 90202), (20907, 68508)),
    ((82461, 24737), (86372, 57724), (53385, 28648)),
    ((57563, 52037), (59072, 5526), (105583, 53546)),
    ((46238, 89339), (21770, 68008), (43101, 64871)),
    ((107459, 34318), (76791, 73141), (37968, 3650)),
    ((4222, 21299), (89810, 94032), (17077, 106887)),
    ((989, 77920), (33189, 34178), (76931, 110120)),
    ((63078, 61279), (49830, 1799), (109310, 48031)),
    ((87996, 104123), (6986, 94982), (16127, 23113)),
    ((15360, 55391), (55718, 71078), (40031, 95749)),
    ((60381, 93263), (17846, 78227), (32882, 50728)),
    ((3454, 71387), (39722, 43176), (67933, 107655)),
    ((1760, 91199), (19910, 21670), (89439, 109349)),
    ((23964, 21217), (89892, 2747), (108362, 87145)),
    ((62981, 80619), (30490, 93471), (17638, 48128))]

/-- The precomputed character weight of a letter at a site. -/
@[expose] def weight (j : ZMod 47) (c : ZMod 3) : Coordinates :=
  let r := weights[j.val]?.getD default
  if c = 0 then r.1 else if c = 1 then r.2.1 else r.2.2

/-- Reduce the two coordinates to the small coefficient field. -/
@[expose] def liftCoords : Coordinates →+ ModEisenstein P where
  toFun q := ⟨q.1, q.2⟩
  map_zero' := rfl
  map_add' x y := by ext <;> simp

private theorem weight_value : ∀ (j : ZMod 47) (c : ZMod 3),
    liftCoords (weight j c) =
      (if c = 0 then 1 else if c = 1 then ⟨0, 1⟩ else ⟨-1, -1⟩) * root ^ j.val := by
  decide +kernel

/-- Sum representatives of the coordinates before reducing the two sums in the field. -/
@[expose] def power (w : Word 47) : ZMod P :=
  (liftCoords (∑ j, weight j (w j))).norm

theorem power_eq (w : Word 47) : power w = fieldPower w root := by
  unfold power fieldPower
  rw [map_sum liftCoords]
  simp_rw [weight_value]

/-- Multiply the time index by a residue modulo 47. -/
@[expose] def dilate (w : Word 47) (u : ZMod 47) : Word 47 := fun j => w (u*j)
/-- Return true if all 46 relative orientations miss pooled power 96. False means that at least
one orientation passes this test. -/
@[expose] def checkPair (v w : ℕ) : Bool :=
  let left := power (digits (n := 47) v)
  (List.range 46).all fun i =>
    left + power (dilate (digits w) (i + 1 : ℕ)) != 96

end Census.Terminal
