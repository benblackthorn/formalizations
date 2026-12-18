module

public import ConductorDescent.SmallNorm.TernaryReflections

/-!
# Bounds from reflecting the first two pairs of sites

The first eleven entries in each row are bounds at the first pair
of sites, indexed by the second occurrence. In case of equality,
the remaining entries give bounds at the next pair.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

/-- Four-bit reflection bounds at slots 0–131 for template 0. -/
@[expose]
def maxima0 : ℕ :=
    0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb33333333201 +
    0xbbbbbbbbbbbbbbbbbbbbb444b888b2bbbbbbbbbbbbbbbbbbbbbbbbbbbbbb * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000bbbbbbbbbbbb * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for template 1. -/
@[expose]
def maxima1 : ℕ :=
    0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb88822222201 +
    0xbb222555bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb88833b66bbbbbbbbb * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000b9b222555bba * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for template 2. -/
@[expose]
def maxima2 : ℕ :=
    0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb99822222201 +
    0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb9a833b66bbbbbbbbb * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000bb8222555bbb * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for template 3. -/
@[expose]
def maxima3 : ℕ :=
    0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb55555533201 +
    0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000bbbbbbbbbbbb * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for template 4. -/
@[expose]
def maxima4 : ℕ :=
    0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb55555533201 +
    0xb78ab332bb76ba9b332bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000b7698b332bb6 * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for template 5. -/
@[expose]
def maxima5 : ℕ :=
    0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb55555533201 +
    0xbbbbbbbbbb76ba9b332bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000bbbbbbbbbbbb * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for template 6. -/
@[expose]
def maxima6 : ℕ :=
    0xb5bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb77776222201 +
    0xbab62244bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb779963 * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000bbbbbbbbbbb8 * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for template 8. -/
@[expose]
def maxima8 : ℕ :=
    0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb77993333201 +
    0xbab55332bb7bba33552bb8bab55332bbbbbbbbbbbbb789a4b6b2bbbbbbbb * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000b89b33552bb8 * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for template 9. -/
@[expose]
def maxima9 : ℕ :=
    0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222201 +
    0xbbbbbbbbbb33b55599bbbbbbbbbbbbbbbbbbbbbbbbb88833b66bbbbbbbbb * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000bbbbbbbbbbbb * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for template 10. -/
@[expose]
def maxima10 : ℕ :=
    0xb5bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb88822222201 +
    0xbb222222bbbbbbbbbbbbbbbbbbbbbbbb8883b447bbbbbbbbbbbbbb888663 * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000b9b222222bba * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for template 11. -/
@[expose]
def maxima11 : ℕ :=
    0xb5bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb88822222201 +
    0xbb662244bbbbbbbbbbbbbbbbbbbbbbbb89a3b447bbbbbbbbbbbbbba89663 * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000b9b224466bba * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for template 12. -/
@[expose]
def maxima12 : ℕ :=
    0xb3bbb5555554bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222201 +
    0xb3555a8bbb34b5559abbb888b3456bbb8884b375bbb88834b67bbb555555 * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000b3455589bbb4 * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for template 13. -/
@[expose]
def maxima13 : ℕ :=
    0xb3bbb5555554bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb55555522201 +
    0xb6a8b222bb67b9ab222bb89ab6b222bba897bb222bbbbbbbbbbbbb555555 * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000b6789b222bb7 * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for template 14. -/
@[expose]
def maxima14 : ℕ :=
    0xb3bbb7567564bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222201 +
    0xb3756a8bbb34b6759abbb89ab3456bbba894b375bbb9a834b67bbb567567 * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000b3456789bbb4 * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for template 15. -/
@[expose]
def maxima15 : ℕ :=
    0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb55588822201 +
    0xbbbbbbbbbb66b99b222bbbbbbbbbbbbbbbbbbbbbbbb66b99b222bbbbbbbb * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000bbbbbbbbbbbb * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for template 16. -/
@[expose]
def maxima16 : ℕ :=
    0xb5bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb88866222201 +
    0xbb672244bbbbbbbbbbbbb888bb2244bbbbbbbbbbbbbbbbbbbbbbbb888673 * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000b9b672244bba * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for template 17. -/
@[expose]
def maxima17 : ℕ :=
    0xb5bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb99776222201 +
    0xbbbbbbbbbb9abb62244bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb9a7863 * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000bb7862244bbb * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for template 18. -/
@[expose]
def maxima18 : ℕ :=
    0xbb2bb555555bb2bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb55555534201 +
    0xb77ab342bbbbbbbbbbbbb996b8b342bbbbbbbbbbbbbbbbbbbbbbbb555555 * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000bbbbbbbbbbb6 * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for template 19. -/
@[expose]
def maxima19 : ℕ :=
    0xbb2bb555555bb2bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb55555534201 +
    0xb6a8b342bb67b9ab342bb888b6b342bb8887bb342bbbbbbbbbbbbb555555 * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000b6789b342bb7 * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for template 20. -/
@[expose]
def maxima20 : ℕ :=
    0xbb2bb555555bb2bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb55555534201 +
    0xb6a8b342bb67b9ab342bb89ab6b342bba897bb342bbbbbbbbbbbbb555555 * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000b6789b342bb7 * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for template 21. -/
@[expose]
def maxima21 : ℕ :=
    0xb5bbb888672bb5bb888763b5bbbbbbbbbbbbbbbbbbbbbbbbb88866224401 +
    0xbb672345bbbbbbbbbbbbb888bb2345bbbbbbbbbbbbb88867b34bbb888763 * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000b9b672345bba * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for template 22. -/
@[expose]
def maxima22 : ℕ :=
    0xbb2bb675675bb2bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb34234234201 +
    0xb2675ba8bb34b6759abbb9a8b426b5bb9a83b2b75bb9a834b67bbb675675 * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000b426759b8bb3 * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for templates 23 and 29. -/
@[expose]
def maxima23 : ℕ :=
    0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb33333333201 +
    0xb5555ab2bbbbbbbbbbbbb554b558b2bbbbbbbbbbbbb77774b6b2bbbbbbbb * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000bbbbbbbbbbb4 * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for templates 24 and 30. -/
@[expose]
def maxima24 : ℕ :=
    0xbb2bb565656bb2bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb34343434201 +
    0xb5656ba2bb56b4567b2bb563b56b82bb7878b45b2bb78783bb62bb565656 * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000b456569b2bb3 * 2 ^ 480

/-- Unrestricted row for sixteen templates, with 11 in all 132 bound positions. -/
@[expose]
def maxima25 : ℕ :=
    0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb +
    0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000bbbbbbbbbbbb * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for template 26. -/
@[expose]
def maxima26 : ℕ :=
    0xb5bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbba2222222201 +
    0xbbbbbbbbbba3b44449bbbbbbbbbbbbbba443b447bbbbbbbbbbbbbba66663 * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000bbbbbbbbbbbb * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for template 27. -/
@[expose]
def maxima27 : ℕ :=
    0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb43434343201 +
    0xb6565ab2bb65b365b72bb654b658b2bb8787b3b52bb87874b6b2bbbbbbbb * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000b36565b92bb4 * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for template 28. -/
@[expose]
def maxima28 : ℕ :=
    0xb3bbb6666644bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb66666222201 +
    0xb77b2222bb77b7b2222bb888bb2222bbbbbbbbbbbbb66666b33bbb666663 * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000b777b2222bb7 * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for template 32. -/
@[expose]
def maxima32 : ℕ :=
    0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb65656533201 +
    0xb87ab332bba9b5b7332bba96b8b332bbbbbbbbbbbbbbbbbbbbbbbbbbbbbb * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000b587b9332bb6 * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for template 33. -/
@[expose]
def maxima33 : ℕ :=
    0xbb5bba454545bbbba454545bbbbbbbbbbbbbbbbbbbbbbbbbba2323232301 +
    0xb345458bbba2b4545b9bba45b3456bbba452b45b7bba6767b34bbba67672 * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000bbbbbbbbbbba * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for templates 34, 35, 38 and 48. -/
@[expose]
def maxima34 : ℕ :=
    0xbbbbb4444444bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb44444442201 +
    0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000bbbbbbbbbbbb * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for templates 36, 42 and 54. -/
@[expose]
def maxima36 : ℕ :=
    0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb33333333201 +
    0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000bbbbbbbbbbbb * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for template 39. -/
@[expose]
def maxima39 : ℕ :=
    0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb88822222201 +
    0xbb222222bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000b9b222222bba * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for templates 44, 46 and 47. -/
@[expose]
def maxima44 : ℕ :=
    0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbba2222222201 +
    0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000bbbbbbbbbbbb * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for template 45. -/
@[expose]
def maxima45 : ℕ :=
    0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222201 +
    0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000bbbbbbbbbbbb * 2 ^ 480

/-- Four-bit reflection bounds at slots 0–131 for template 49. -/
@[expose]
def maxima49 : ℕ :=
    0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb99222222201 +
    0xbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000bb2222222bbb * 2 ^ 480

/-- Bounds for the first reflected pair and for the second pair after a tie. -/
@[expose]
def maxima : ℕ → ℕ
  | 0 => maxima0
  | 1 => maxima1
  | 2 => maxima2
  | 3 => maxima3
  | 4 => maxima4
  | 5 => maxima5
  | 6 => maxima6
  | 7 => maxima25
  | 8 => maxima8
  | 9 => maxima9
  | 10 => maxima10
  | 11 => maxima11
  | 12 => maxima12
  | 13 => maxima13
  | 14 => maxima14
  | 15 => maxima15
  | 16 => maxima16
  | 17 => maxima17
  | 18 => maxima18
  | 19 => maxima19
  | 20 => maxima20
  | 21 => maxima21
  | 22 => maxima22
  | 23 => maxima23
  | 24 => maxima24
  | 25 => maxima25
  | 26 => maxima26
  | 27 => maxima27
  | 28 => maxima28
  | 29 => maxima23
  | 30 => maxima24
  | 31 => maxima25
  | 32 => maxima32
  | 33 => maxima33
  | 34 => maxima34
  | 35 => maxima34
  | 36 => maxima36
  | 37 => maxima25
  | 38 => maxima34
  | 39 => maxima39
  | 40 => maxima25
  | 41 => maxima25
  | 42 => maxima36
  | 43 => maxima25
  | 44 => maxima44
  | 45 => maxima45
  | 46 => maxima44
  | 47 => maxima44
  | 48 => maxima34
  | 49 => maxima49
  | 50 => maxima25
  | 51 => maxima25
  | 52 => maxima25
  | 53 => maxima25
  | 54 => maxima36
  | 55 => maxima25
  | 56 => maxima25
  | 57 => maxima25
  | 58 => maxima25
  | 59 => maxima25
  | _ => 0

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
