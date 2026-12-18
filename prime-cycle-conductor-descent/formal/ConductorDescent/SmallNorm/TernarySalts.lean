module

public import ConductorDescent.SmallNorm.TernaryScreen

/-!
# Twelve multipliers shared by the screening tables

Buckets 0 through 11 of the first comparison reuse the multipliers
from the five role buckets and the seven orbit buckets. Each
multiplier selects one field in each of three rows.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

/-- Multiplier for constant character block 0 and role block 0. -/
@[expose]
def sharedSalt0 : ℕ :=
    0x46540f2e59acb8da99932e0c83f4066b0040066d09bc4ac0e217c0c4b25d +
    0x1377aa6198979af00b8650391dc9f08590f1228ed721cf86d4a616c1bf5d * 2 ^ 240 +
    0x000000000000000000000000000000000000000000000000004c697918c6 * 2 ^ 480

/-- Multiplier for constant character block 1 and role block 1. -/
@[expose]
def sharedSalt1 : ℕ :=
    0x9ee8b74ca609c9eba52691bb104e3dfd0f20cf7085b311960c20a833a9c3 +
    0x536e04a95b877bbb1df119bbe456faee5c5281c018e2bcd3ce27f8c696ed * 2 ^ 240 +
    0x0000000000000000000000000000000000000000000000000110a0f17615 * 2 ^ 480

/-- Multiplier for constant character block 2 and role block 2. -/
@[expose]
def sharedSalt2 : ℕ :=
    0x81f02671f86821777d1f164ebff4fb37ec73575c08a1f9375cc10fd23cda +
    0xccadeaa3bf8b26e555cd42b5231133e18963e62c64ffa3df0d625d8151b6 * 2 ^ 240 +
    0x0000000000000000000000000000000000000000000000000137981c8a61 * 2 ^ 480

/-- Multiplier for constant character block 3 and role block 3. -/
@[expose]
def sharedSalt3 : ℕ :=
    0x709a086acf1f3cd0259e4528aedc438a7283c0f118dbc06d2572ecbea1c1 +
    0x9d261a4dabaa2c2873a5692955506bbdf4937f8890bc5d0941f0009377f9 * 2 ^ 240 +
    0x00000000000000000000000000000000000000000000000001f654d2c027 * 2 ^ 480

/-- Multiplier for constant character block 4 and role block 4. -/
@[expose]
def sharedSalt4 : ℕ :=
    0xec70d2c1136a8274252b8155a7c4a015d5f77c6837a143276fd985c9e584 +
    0x37238cf13631aeb48d3550f7e8c825ed3205ee28d78dee6ec81d9937e48e * 2 ^ 240 +
    0x0000000000000000000000000000000000000000000000000062ff83fdce * 2 ^ 480

/-- Multiplier for constant character block 5 and exterior profile block 0. -/
@[expose]
def sharedSalt5 : ℕ :=
    0xe38c64f8a5ca8e1128e77d8b36943e879fe2f5869d8aef99a4427698012b +
    0x1adb32bb2ad406ca5d58e44d5bb8bfde5d2ed9f2603141159d171d3ae812 * 2 ^ 240 +
    0x00000000000000000000000000000000000000000000000000f788bb7b99 * 2 ^ 480

/-- Multiplier for constant character block 6 and exterior profile block 1. -/
@[expose]
def sharedSalt6 : ℕ :=
    0xc5541fe095e575abe9ed57fd52cf0a00ac3c5a5d8a3b7cb490c97951fe52 +
    0x6a84f05d35e405db9b33cce1c29ba243f506885b8fdb0427695f456f4e89 * 2 ^ 240 +
    0x0000000000000000000000000000000000000000000000000030aafd0f0f * 2 ^ 480

/-- Multiplier for constant character block 7 and exterior profile block 2. -/
@[expose]
def sharedSalt7 : ℕ :=
    0x1f9f8d41356d19e5eca4d06ca57218a6b5f1488383315bbd6e622904733e +
    0x2b2772d183c9ab3171a11af8a46a08c46b9f20dcf3cbbfa0817413cbbd1d * 2 ^ 240 +
    0x0000000000000000000000000000000000000000000000000012cac49e8d * 2 ^ 480

/-- Multiplier for constant character block 8 and exterior profile block 3. -/
@[expose]
def sharedSalt8 : ℕ :=
    0x4332ab41d41a4f7fbc46d6a401385fa23ccaf38ebf2c9ed9006ead3ac695 +
    0xc96577a2f23e11312a42429b6db704ad8a7d3ab08b33e98838c3b8216e99 * 2 ^ 240 +
    0x00000000000000000000000000000000000000000000000000b9cd57fae6 * 2 ^ 480

/-- Multiplier for constant character block 9 and exterior profile block 4. -/
@[expose]
def sharedSalt9 : ℕ :=
    0xd419e0ac8088ee100bbc5451b78df8640978ce9640799958b11dc86c513a +
    0x64b0901737be9e975b09a24a77ce3e7aa0a719c8ae70b3167a5aae55ea85 * 2 ^ 240 +
    0x00000000000000000000000000000000000000000000000001e84d6a0416 * 2 ^ 480

/-- Multiplier for constant character block 10 and exterior profile block 5. -/
@[expose]
def sharedSalt10 : ℕ :=
    0xaaa69815b12589f9f2ed3b1731b7f1cbdccf73f320e43c8f63fcfb2e2ee1 +
    0x3b47cfa72deb40e281fd33075930902b82916744ed3e4631282b17bc3e15 * 2 ^ 240 +
    0x00000000000000000000000000000000000000000000000001a150b96d1c * 2 ^ 480

/-- Multiplier for constant character block 11 and exterior profile block 6. -/
@[expose]
def sharedSalt11 : ℕ :=
    0x1bec20746ec5b4303c8a33ff8e94cf15e4346d4c5308cb0b43598215a014 +
    0x1c79bd135a5973feac3d07f01e7566385e065fd9e3514e00f813a2661577 * 2 ^ 240 +
    0x00000000000000000000000000000000000000000000000001638f6b64e9 * 2 ^ 480

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
