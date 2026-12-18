module

public import ConductorDescent.SmallNorm.Pentads

/-!
# Numbering the halves and their cyclic orders

The first site is always on the first side. The two sides then have
126 choices. A cyclic ordering beginning at a fixed site has 24
choices, of which six also fix the second site. The tables are
checked for coverage below.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Finset

/-- Two lists of five sites, packed into four-bit fields. -/
@[expose]
def partitions : ℕ :=
    0x876549321097654832109865473210987546321098764532109876543210 +
    0x987436521087653942109765384210986537421098753642109876354210 * 2 ^ 240 +
    0x875439621097543862109854376210876439521097643852109864375210 * 2 ^ 480 +
    0x986527431098752643109876254310765439821086543972109654387210 * 2 ^ 720 +
    0x876429531097642853109864275310987426531087652943109765284310 * 2 ^ 960 +
    0x765429831086542973109654287310875429631097542863109854276310 * 2 ^ 1200 +
    0x975328641098532764108763295410976328541098632754109873265410 * 2 ^ 1440 +
    0x974328651098432765107653298410865329741096532874108753296410 * 2 ^ 1680 +
    0x854329761095432876107643298510864329751096432875108743296510 * 2 ^ 1920 +
    0x976518432098651743209875164320987615432065432987107543298610 * 2 ^ 2160 +
    0x985417632087641953209764185320986417532098741653208765194320 * 2 ^ 2400 +
    0x987316542076541983208654197320965418732087541963209754186320 * 2 ^ 2640 +
    0x875319642097531864209853176420876319542097631854209863175420 * 2 ^ 2880 +
    0x874319652097431865209843176520765319842086531974209653187420 * 2 ^ 3120 +
    0x754319862085431976209543187620764319852086431975209643187520 * 2 ^ 3360 +
    0x985217643087621954309762185430986217543098721654306543198720 * 2 ^ 3600 +
    0x984217653076521984308652197430965218743087521964309752186430 * 2 ^ 3840 +
    0x954218763076421985308642197530964218753087421965309742186530 * 2 ^ 4080 +
    0x873219654097321865409832176540654219873075421986308542197630 * 2 ^ 4320 +
    0x753219864085321976409532187640763219854086321975409632187540 * 2 ^ 4560 +
    0x543219876064321987507432198650843219765094321876506532198740 * 2 ^ 4800

/-- The sites in a partition, with the first side denoted by true. -/
@[expose]
def slot (r : Fin 126) (b : Bool) (i : Fin 5) : Fin 10 :=
  ⟨((partitions >>> (40 * r.val + (if b then 0 else 20) + 4 * i.val)) % 16) % 10,
    Nat.mod_lt _ (by decide)⟩

/-- Twenty-four orders, packed into three-bit fields. -/
@[expose]
def arrangements : ℕ :=
    0x31310a6142c44582e20cc40c6842d070a11941384350851911321c444688 +
    0x29c08b80b5032a04cc0d180a8c2318 * 2 ^ 240

/-- One ordering of an orbit beginning at site zero. -/
@[expose]
def order (p : Fin 24) (i : Fin 5) : Fin 5 :=
  ⟨((arrangements >>> (15 * p.val + 3 * i.val)) % 8) % 5, Nat.mod_lt _ (by decide)⟩

private def ranks : ℕ :=
    0xe0a800c00000020000000000000000000000000000000000000000 +
    0x5b011d20000f4d00160000000e4b000e000000400000000 * 2 ^ 240 +
    0x4f001e00000000005c012128000f8d80180000000e8b801000000060000 * 2 ^ 480 +
    0x80000000000000000000000006f00000650145700000005f012d40001 * 2 ^ 720 +
    0x1314800108f802000000000005d012530000fce001a0000000ecc0012000 * 2 ^ 960 +
    0x62013958001110802400000000000000000700000066014978000000600 * 2 ^ 1200 +
    0x75000006b015da0000000000000072000006801518800000 * 2 ^ 1440 +
    0xf0c8014000000a0000000000000000000000000000000000000079 * 2 ^ 1680 +
    0x7014d80000000610135500010d0002200000000005e01293800100e801c0 * 2 ^ 1920 +
    0x6901559000000063013d6000115100260000000000000000071000006 * 2 ^ 2160 +
    0x7a00000000000076000006c0161a800000000000007300 * 2 ^ 2400 +
    0x74000006a01599800000064014168001191802800000000000000000 * 2 ^ 2640 +
    0x7b00000000000077000006d0165b0000000000 * 2 ^ 2880 +
    0x7c00000000000078000006e0169b800000 * 2 ^ 3120 +
    0x7d * 2 ^ 3360

private def rank (s : Fin 10 → Bool) : Fin 126 :=
  let m := ∑ i : Fin 9, if s i.succ then 2 ^ i.val else 0
  ⟨((ranks >>> (7 * m)) % 128) % 126, Nat.mod_lt _ (by decide)⟩

private theorem coverage : ∀ a b c d e f g h i : Bool,
    let s := ![true, a, b, c, d, e, f, g, h, i]
    (∑ j, if s j then 1 else 0) = 5 → ∀ v j, s (slot (rank s) v j) = v := by
  intro a b
  cases a <;> cases b <;> decide +kernel

theorem includes_zero {s : Fin 10 → Bool} (half : Halves 5 s) (first : s 0 = true) :
    ∃ r, ∀ b i, s (slot r b i) = b := by
  have h := coverage (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9)
  have eq : ![true, s 1, s 2, s 3, s 4, s 5, s 6, s 7, s 8, s 9] = s := by
    funext i
    fin_cases i <;> first | rfl | exact first.symm
  dsimp only at h
  rw [eq] at h
  exact ⟨_, h half.1⟩

private theorem distinct : ∀ r b c i j, slot r b i = slot r c j → b = c ∧ i = j := by
  decide +kernel

/-- The two sides together give a numbering of all sites. -/
noncomputable def scheduling (r : Fin 126) : Bool × Fin 5 ≃ Fin 10 :=
  Equiv.ofBijective (fun x => slot r x.1 x.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y h =>
      Prod.ext (distinct r _ _ _ _ h).1 (distinct r _ _ _ _ h).2, by simp⟩)

theorem scheduling_apply (r : Fin 126) (b : Bool) (i : Fin 5) :
    scheduling r (b, i) = slot r b i := by rw [scheduling, Equiv.ofBijective_apply]

theorem slot_injective (r : Fin 126) (b : Bool) : Function.Injective (slot r b) :=
  fun _ _ eq => (distinct _ _ _ _ _ eq).2

private theorem permutation : ∀ a b c d : Fin 5,
    let f := ![0, a, b, c, d]
    (∀ x y, f x = f y → x = y) →
      ∃ p, (a = 1 → p.val < 6) ∧ ∀ i, order p i = f i := by
  intro a
  fin_cases a <;> decide +kernel

theorem order_choice {f : Fin 5 → Fin 5} (zero : f 0 = 0) (inj : Function.Injective f) :
    ∃ p, (f 1 = 1 → p.val < 6) ∧ ∀ i, order p i = f i := by
  have h := permutation (f 1) (f 2) (f 3) (f 4)
  have eq : ![(0 : Fin 5), f 1, f 2, f 3, f 4] = f := by
    funext i
    fin_cases i <;> first | rfl | exact zero.symm
  dsimp only at h
  rw [eq] at h
  exact h (fun _ _ h => inj h)

end ConductorDescent.SmallNorm.Time.Ten
