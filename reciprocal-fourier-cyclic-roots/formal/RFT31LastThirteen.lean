module

public import RFT31LastCheck

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

/-- Coefficients of 2^n times the constant coefficient of a fifth root to n
after monic reduction, in characteristic thirteen. -/
@[expose] def cardDigit : ℕ :=
  0xb1d491b00ef6ab97ea6018ef0870c13dc205ec61e072d9ecd289e0d2921c7fb4 +
  0xd5130962b6ce9b1410362e05a6fb49d0ccce793ee457ed55735e512eb655d274 * 2^256 +
  0x15de600350ab7dc8e0b3d85e1a2baa30ab828e544d7a5b73d6c53ca0db944675 * 2^512 +
  0xa68354a33a99369b8046f8c2691dc64c0683f367cbbeb2be25afd70e5586711b * 2^768 +
  0x6d4006141029f386ea4726f4b0cca4c7f8f011bccd9ed90cdd5b42e2624cb147 * 2^1024 +
  0xf637d7dbc6d9c7035b72c5c2b8cd26197bd7acaabe29aa2d50bd538812c6ac5b * 2^1280 +
  0xaaaf18e8eabcaa14835acc3584eac1ee2677fbd42a5e2bee0d0bf7d91a300f85 * 2^1536 +
  0xf254e0177f2ca33c1a5a9210a96a4c62da3a0b446fd8e4e638dd9610ed6ecc00 * 2^1792 +
  0x5b71674adf67c8ab1b2f91c8f4ba63ff5967893af167e01faf3341fd1aabc75f * 2^2048 +
  0x05a010e2011a4559c8ed3debbb08b17bdcab40cff05f340cd0a4628c68f1253a * 2^2304 +
  0xb9bedcade0430fdf8875e03909068c68c3501a073637a2665c95d758ccb4e990 * 2^2560 +
  0x2577de5e5f96a88fc1 * 2^2816

/-- Packed source of the modulo-thirteen differences for the cardinality table. -/
@[expose] def cardLift : ℕ :=
  0x11aec7aceda2d2e249ed6c14357771044ac040b2f866199d1fb1d69466255b20 +
  0x490d5b01cd987f0faecc96f0ede103573f72bf771500ae629c29d9433eaeb75e * 2^256 +
  0x0b4f2ca5162b9f51be0b2b539d258be90f81d7f967b5f2a7d938e1502cfe1673 * 2^512 +
  0x2cf630b5a1c48be1b3abe25967ed849ad740cdeb96b9b7f85c26bf58e17645bd * 2^768 +
  0x85c54c357f26a87ab9dcb2755269cd3d2dd011a4de7c6ff0a716bfc1447bf9fa * 2^1024 +
  0xd844fe7f91a96a1ead0a8eeaeeb740053dfb112c4bd1f873ac5f17184708bf28 * 2^1280 +
  0x3be4a52ad27760eb7dea583629f6cc11e70238ed294ffced473aecb4ffdeccc4 * 2^1536 +
  0x6b8fdc02f8d9855d90f6388ca1d0d38b9be8a664456ca25b16f63a154f881ad7 * 2^1792 +
  0xe00c180fc09236dee75fdb02d708c673a063cec3fc8305d0852e33315f96f18b * 2^2048 +
  0xcd4367a975181f45c77a620d6ff144ca2a4347f0ba2399fcfa5562d0cedf8b59 * 2^2304 +
  0x043716a48e579d38150c5e7c6ab0bc41add5e535fb953433e428bbe9aa1314a6 * 2^2560 +
  0x82a667d3ef1469d4e * 2^2816

theorem card_ready : check 13 cardDigit cardLift = true := by decide +kernel

theorem card_sixty : sixty cardDigit = true := by decide +kernel

/-- Periodic cardinality coefficients read from the base-thirteen table. -/
abbrev cardMap := read 13 cardDigit

theorem card_admissible : admissible cardMap := checked (by decide) card_ready

theorem card_one : cardMap 0 = 1 := by decide +kernel

theorem card_period (n : ℕ) : cardMap n = cardMap (n%60) := by
  have h := card_sixty
  unfold sixty at h
  have hh := beq_iff_eq.mp (scan_at h (Nat.mod_lt n (by decide : 0 < conductor)))
  change digit 13 cardDigit (n % conductor) =
    digit 13 cardDigit (n % conductor % 60) at hh
  have ha : n % conductor % 60 = n % 60 := by unfold conductor; omega
  rw [ha] at hh
  have hb : digit 13 cardDigit (n % conductor) = digit 13 cardDigit n := by simp [digit]
  rw [hb] at hh
  exact congrArg (fun y : ℕ => (y : ZMod 13)) hh

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry
