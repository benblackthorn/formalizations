module

public import RFT31NineHeightDefinitions

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

/-- The original reader's two ordered words, in first-occurrence order. -/
abbrev key (i : Index) : Pair :=
  if h : i.val < 32 then ternary ⟨i.val, h⟩ else
  match i.val with
  | 32 => readPair 0x43476371477704641361741110 0x53586382588805652362852220
  | 33 => readPair 0x47744711747436364711361100 0x11631174636347471174477400
  | 34 => readPair 0x74477411474763637411631100 0x11361147363674741147744700
  | 35 => readPair 0x36143641141477773641774100 0x14771463777741411463416300
  | 36 => readPair 0x63176371171744446371447100 0x17441736444471711736713600
  | 37 => readPair 0x63276381272754546381548100 0x27542736545481812736813600
  | 38 => readPair 0x54275481272763635481638100 0x27542781545436362781368100
  | 39 => readPair 0x27542781545463632781638100 0x54275481272736365481368100
  | 40 => readPair 0x36273681272754543681548100 0x27542763545481812763816300
  | 41 => readPair 0x46473671477704341631741110 0x56583682588805352632852220
  | 42 => readPair 0x65684572687803431542731210 0x42467218461605753278153830
  | 43 => readPair 0x65684572687803431542731210 0x51578136573704842186342620
  | 44 => readPair 0x76783645784802321635421510 0x42467218461605753278153830
  | 45 => readPair 0x46483672487805351632751210 0x56573681578704342631842120
  | 46 => readPair 0x46483672487805351632751210 0x61678154675703832184532420
  | 47 => readPair 0x42487263486805751273651310 0x34375481378706562451862120
  | _ => rigid

/-- Representative index assigned to a circle and a unit exponent. -/
abbrev circleIndex (p : Fin 29) (u : Fin 6) : Index :=
  match p.val with
  | 0 => 32
  | 1 => if u.val % 2 = 0 then 33 else 34
  | 2 => if u.val % 2 = 0 then 35 else 36
  | 3 => 37
  | 4 => if u.val % 2 = 0 then 34 else 33
  | 5 => 38
  | 6 => 39
  | 7 => 38
  | 8 => 39
  | 9 => 40
  | 10 => 41
  | 11 => 40
  | 12 => if u.val % 2 = 0 then 36 else 35
  | 13 => 37
  | 14 => if u.val % 2 = 0 then 33 else 34
  | 15 => if u.val % 2 = 0 then 36 else 35
  | 16 => 32
  | 17 => 42
  | 18 => if u.val % 2 = 0 then 43 else 44
  | 19 => if u.val % 2 = 0 then 43 else 44
  | 20 => 42
  | 21 => 45
  | 22 => if u.val % 2 = 0 then 46 else 47
  | 23 => 45
  | 24 => if u.val % 2 = 0 then 46 else 47
  | 25 => 41
  | 26 => 45
  | 27 => if u.val % 2 = 0 then 43 else 44
  | _ => if u.val % 2 = 0 then 47 else 46

/-- Representative index of a roster input. -/
abbrev index : Input → Index
  | .ternary i => Fin.castAdd 17 i
  | .circle p u => circleIndex p u
  | .rigid => 48

/-- Chosen input for each of the 49 representative indices. -/
abbrev firstInput (i : Index) : Input :=
  if h : i.val < 32 then .ternary ⟨i.val, h⟩ else
  match i.val with
  | 32 => .circle 0 0
  | 33 => .circle 1 0
  | 34 => .circle 1 1
  | 35 => .circle 2 0
  | 36 => .circle 2 1
  | 37 => .circle 3 0
  | 38 => .circle 5 0
  | 39 => .circle 6 0
  | 40 => .circle 9 0
  | 41 => .circle 10 0
  | 42 => .circle 17 0
  | 43 => .circle 18 0
  | 44 => .circle 18 1
  | 45 => .circle 21 0
  | 46 => .circle 22 0
  | 47 => .circle 22 1
  | _ => .rigid

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
