module

public import ConductorDescent.SmallNorm.PentadTests

/-!
# The five-seven exceptions cannot pass the pentad tests

Use a primitive 105th root. The two missing terms have exponents
35 and 70. The remaining four and six terms are listed below.
For 118 partitions a unit power and the trivial character give
a total energy greater than 12 times `kernel 0`. For each cyclic
ordering of each remaining partition, a unit power and a nontrivial
character on the subgroup of order five give a total energy
greater than 22 times `kernel 0`.

Each entry gives a unit exponent and, when needed, a frequency.
The tests check coprimality and compare integer energies computed
from the autocorrelation.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.FiveSeven

/-- The word with its two punctures omitted. -/
@[expose]
def word : Fin 10 → ℕ := ![56, 77, 98, 14, 85, 100, 10, 25, 40, 55]

private def side (r : Fin 126) (v : Bool) : Fin 5 → ℕ := word ∘ slot r v

private def deferred : Fin 8 → Fin 126 := ![0, 1, 2, 3, 4, 5, 92, 109]

private def splitPowers : ℕ :=
    0x75ab29226217d2f5e0996ae59745a21224cbb13b84a5d69a2e98b4becbab +
    0x46f8265c8bf4acd44d0a0942d11ad6bef82b8ae4224df7d3ba9044b0bbac * 2 ^ 240 +
    0xb8bb1a7ec76e769d17a5a9a66b488d7efbb4bebb2fad69a5342d34966ad6 * 2 ^ 480 +
    0x5f410a41 * 2 ^ 720

private def power (r : Fin 126) : ℕ := (splitPowers >>> (6 * r.val)) % 64

private theorem split_test : ∀ r, tooLarge (side r true) (side r false) (power r) 0 ∨
    ∃ d, r = deferred d := by
  decide +kernel

private def frequencies : ℕ :=
    0xad56ab600341aea75180b0606eb742a153aba980156e9d4b060069d58058 +
    0x2603b2ee0cc12b9d8ecea751518254753753e9f063a9569f752ad82543b2 * 2 ^ 240 +
    0x49a142c0e30a1474168330582442218182602237488155dbaa0c15222ed8 * 2 ^ 480 +
    0x6812da432eda25476aec12091d0582c93498382c0e499d1265942afc7459 * 2 ^ 720 +
    0x4e77706146e7153b8b0e006bb9465868bb5da7038151a25443218e0da5db * 2 ^ 960 +
    0x1521854bc7710ca843432ad0c435e3b956ab51960b02a15380b0e01518c5 * 2 ^ 1200 +
    0x50a8541db74883b5d8aca82b6e825ba2b1d8ec12094924978ee151512454 * 2 ^ 1440 +
    0xcbb38289445438218e0765d8ad44bb512ad0cbb3b2ed56ab49151dabb1d9 * 2 ^ 1680 +
    0x14a78c285682793cbd683bda06142ab13c854f109de8530a14844249288e * 2 ^ 1920 +
    0xb92a9568b442a1538305a2573815ce0ea0ab6982da60824aeda753a81209 * 2 ^ 2160 +
    0x582c2ad56ab5741c1aee6cc1e0e836c945b20d7710e0eee83a54a2ee06b * 2 ^ 2400 +
    0x4327caec1608241209493a92415150552443603a854ea6010cb043150558 * 2 ^ 2640 +
    0xad822b380560c2b15aad56ed49249249f4327d242b4324888ea43219822b * 2 ^ 2880 +
    0xbf1d2b02cac6816474ac561088453493b5da1538055da2b833b4e0ea830 * 2 ^ 3120 +
    0x830ecc03b8337544606ea7e0ca25103018761494ca65968164a6ac1d14da * 2 ^ 3360 +
    0x9d784351af1b2185190cb0436cb9d464321a552abc060ecec9f6ea7cec60 * 2 ^ 3600 +
    0x6d94fa7d47076c8edb271519c4123b51825a27183a7e0e09572f178e76cb * 2 ^ 3840 +
    0x49249d4704f8260c60383a8c0608336812ea83025246030025440968b447 * 2 ^ 4080 +
    0x782c720634476704f8320cc1380ece02b380ac183b38031a22b608318209 * 2 ^ 4320 +
    0xa546085582ed6f36148d084378741668291a0ac682b1bca468379b0ac0b3 * 2 ^ 4560 +
    0x6c9d40c432c1d4b0ce5dbb5d4860a854aec1433a8a8542ba1976ea2baedd * 2 ^ 4800 +
    0xc4120d6c9d5a26006824c0093a81938d91c1d546586ca71b2436c90cea9c * 2 ^ 5040 +
    0x150ab69ba763803124543b374a80968835a2d93a981ba716eb75b2713a9 * 2 ^ 5280 +
    0x6e95ce02b5d8acae763b2eda2573b15cc0094905524700a951ba156eb74e * 2 ^ 5520 +
    0x39d2ac3a3a5a0ac42ab1d26130a15b0e930ba41c72689d9a2765d980ae2b * 2 ^ 5760 +
    0x4444fa8a0c2b51418882b4f8ad563b220ed25061daad44ab6c185b061428 * 2 ^ 6000 +
    0x30340c0d77381804331b01b2437710d800d06bb80cc006b01c0ce4927d2 * 2 ^ 6240 +
    0xee0ca251af1783b1d9520e54432193e9f770ed469f433ba0e545e3b94707 * 2 ^ 6480 +
    0x2da3b41a0cc168b45a2ea75151a29f6eb753e9f5dbaa0c9f6eaeda29f76a * 2 ^ 6720 +
    0x778e82c08308e87416831d8ec3b1d95182da432193eda5db6a0cda434198 * 2 ^ 6960 +
    0xad562b6e83124603b03156ab1d184c2a4522f42c0877bbe1008428207408 * 2 ^ 7200 +
    0x71771c5467128a8cb07106a8d4658491d8ec442218124606eb74882b060 * 2 ^ 7440 +
    0x73a110874670219c4221108ea8451c208442518341a9c4e20cb071289447 * 2 ^ 7680 +
    0x21061673a840ecf03c21ce8503908ea43074200f08423a508424214a0c2c * 2 ^ 7920 +
    0x2d074291d0e8221d0e8742882d9c850bba1d074518a8e842064200e07844 * 2 ^ 8160 +
    0xc3a430a4522919ea46794c0ecf28b3ced0514b3d48a4678a8e80d741d0a * 2 ^ 8400 +
    0x4a0e0d0305c56778405d060e4194c1c0e0b8202e0e0bba052430703a0e17 * 2 ^ 8640 +
    0xcc06f9c8b2720311430d0421480c16290a41c52510a4a452148a452a4149 * 2 ^ 8880 +
    0x1cafc72c077bbdb2726fb7cae72391c9be724a8e9beef1c2b12adb6f989d * 2 ^ 9120 +
    0x64709e2c965dcbd38ab4b2591cbbc72934e8e4c6de31bbddeef382e92a39 * 2 ^ 9360 +
    0xabd702b13abd2ca75b0bd389617a9d5db09c0ad569c95ade569655a941c1 * 2 ^ 9600 +
    0x318e95a944a251dabf5fafd7e945fbbdb2bc57185c0ec4e8e5b4bd4ea757 * 2 ^ 9840 +
    0x613862609bd7a6231360c49e6f989b0d85f960c4bc4e18528bf6c2513856 * 2 ^ 10080 +
    0x573615c936c3 * 2 ^ 10320

private def choice (d : Fin 8) (p : Fin 6) (q : Fin 24) : ℕ :=
  (frequencies >>> (9 * ((6 * d.val + p.val) * 24 + q.val))) % 512

private theorem order_test : ∀ (d : Fin 8) (p : Fin 6) (q : Fin 24),
    let n := choice d p q
    tooLarge (side (deferred d) true ∘ order (p.castLE (by decide)))
      (side (deferred d) false ∘ order q) (n / 5) (n % 5) := by
  intro d
  fin_cases d <;> decide +kernel

theorem violation (r : Fin 126) (p q : Fin 24) (small : p.val < 6)
    (bp : Function.Bijective (order p)) (bq : Function.Bijective (order q)) :
    ∃ a b, tooLarge (word ∘ slot r true ∘ order p) (word ∘ slot r false ∘ order q) a b := by
  rcases split_test r with h | ⟨d, rfl⟩
  · refine ⟨power r, 0, ?_⟩
    simpa only [side, Function.comp_assoc] using h.reorder bp bq
  let t : Fin 6 := ⟨p.val, small⟩
  refine ⟨choice d t q / 5, choice d t q % 5, ?_⟩
  simpa only [side, Function.comp_assoc, show t.castLE (by decide : 6 ≤ 24) = p by rfl]
    using order_test d t q

end ConductorDescent.SmallNorm.Time.Ten.FiveSeven
