module

public import BHP8PanelData
import BHP7JointRows

public section

namespace Butson.EightMoment.Exact.Packet

open Butson.EightGap.Spin.JointRows (cover6)

namespace Check52

/- two.dr -/
/-- Image of the first axis under the negated exponent-three generator in the second block. -/
@[expose] def lhs : Sheet := (product (opposite (letter Rotation.three)) panel.R₂)
/-- Rodrigues formula for the first axis at cosine zero with negative transverse term. -/
@[expose] def rhs : Sheet :=
  (difference (combine (scaleBy secondCoeffs.cos panel.R₂) (scaleBy secondCoeffs.skew panel.W₂))
    panel.J₂)

private theorem p000 : row lhs rhs 0 0 0 := halves lhs rhs 0 0 0
    (by decide +kernel) (by decide +kernel)
private theorem p001 : row lhs rhs 0 0 1 := halves lhs rhs 0 0 1
    (by decide +kernel) (by decide +kernel)
private theorem p002 : row lhs rhs 0 0 2 := halves lhs rhs 0 0 2
    (by decide +kernel) (by decide +kernel)
private theorem p003 : row lhs rhs 0 0 3 := halves lhs rhs 0 0 3
    (by decide +kernel) (by decide +kernel)
private theorem p004 : row lhs rhs 0 0 4 := halves lhs rhs 0 0 4
    (by decide +kernel) (by decide +kernel)
private theorem p005 : row lhs rhs 0 0 5 := halves lhs rhs 0 0 5
    (by decide +kernel) (by decide +kernel)
private theorem p010 : row lhs rhs 0 1 0 := halves lhs rhs 0 1 0
    (by decide +kernel) (by decide +kernel)
private theorem p011 : row lhs rhs 0 1 1 := halves lhs rhs 0 1 1
    (by decide +kernel) (by decide +kernel)
private theorem p012 : row lhs rhs 0 1 2 := halves lhs rhs 0 1 2
    (by decide +kernel) (by decide +kernel)
private theorem p013 : row lhs rhs 0 1 3 := halves lhs rhs 0 1 3
    (by decide +kernel) (by decide +kernel)
private theorem p014 : row lhs rhs 0 1 4 := halves lhs rhs 0 1 4
    (by decide +kernel) (by decide +kernel)
private theorem p015 : row lhs rhs 0 1 5 := halves lhs rhs 0 1 5
    (by decide +kernel) (by decide +kernel)
private theorem p020 : row lhs rhs 0 2 0 := halves lhs rhs 0 2 0
    (by decide +kernel) (by decide +kernel)
private theorem p021 : row lhs rhs 0 2 1 := halves lhs rhs 0 2 1
    (by decide +kernel) (by decide +kernel)
private theorem p022 : row lhs rhs 0 2 2 := halves lhs rhs 0 2 2
    (by decide +kernel) (by decide +kernel)
private theorem p023 : row lhs rhs 0 2 3 := halves lhs rhs 0 2 3
    (by decide +kernel) (by decide +kernel)
private theorem p024 : row lhs rhs 0 2 4 := halves lhs rhs 0 2 4
    (by decide +kernel) (by decide +kernel)
private theorem p025 : row lhs rhs 0 2 5 := halves lhs rhs 0 2 5
    (by decide +kernel) (by decide +kernel)
private theorem p030 : row lhs rhs 0 3 0 := halves lhs rhs 0 3 0
    (by decide +kernel) (by decide +kernel)
private theorem p031 : row lhs rhs 0 3 1 := halves lhs rhs 0 3 1
    (by decide +kernel) (by decide +kernel)
private theorem p032 : row lhs rhs 0 3 2 := halves lhs rhs 0 3 2
    (by decide +kernel) (by decide +kernel)
private theorem p033 : row lhs rhs 0 3 3 := halves lhs rhs 0 3 3
    (by decide +kernel) (by decide +kernel)
private theorem p034 : row lhs rhs 0 3 4 := halves lhs rhs 0 3 4
    (by decide +kernel) (by decide +kernel)
private theorem p035 : row lhs rhs 0 3 5 := halves lhs rhs 0 3 5
    (by decide +kernel) (by decide +kernel)
private theorem p040 : row lhs rhs 0 4 0 := halves lhs rhs 0 4 0
    (by decide +kernel) (by decide +kernel)
private theorem p041 : row lhs rhs 0 4 1 := halves lhs rhs 0 4 1
    (by decide +kernel) (by decide +kernel)
private theorem p042 : row lhs rhs 0 4 2 := halves lhs rhs 0 4 2
    (by decide +kernel) (by decide +kernel)
private theorem p043 : row lhs rhs 0 4 3 := halves lhs rhs 0 4 3
    (by decide +kernel) (by decide +kernel)
private theorem p044 : row lhs rhs 0 4 4 := halves lhs rhs 0 4 4
    (by decide +kernel) (by decide +kernel)
private theorem p045 : row lhs rhs 0 4 5 := halves lhs rhs 0 4 5
    (by decide +kernel) (by decide +kernel)
private theorem p050 : row lhs rhs 0 5 0 := halves lhs rhs 0 5 0
    (by decide +kernel) (by decide +kernel)
private theorem p051 : row lhs rhs 0 5 1 := halves lhs rhs 0 5 1
    (by decide +kernel) (by decide +kernel)
private theorem p052 : row lhs rhs 0 5 2 := halves lhs rhs 0 5 2
    (by decide +kernel) (by decide +kernel)
private theorem p053 : row lhs rhs 0 5 3 := halves lhs rhs 0 5 3
    (by decide +kernel) (by decide +kernel)
private theorem p054 : row lhs rhs 0 5 4 := halves lhs rhs 0 5 4
    (by decide +kernel) (by decide +kernel)
private theorem p055 : row lhs rhs 0 5 5 := halves lhs rhs 0 5 5
    (by decide +kernel) (by decide +kernel)
private theorem p100 : row lhs rhs 1 0 0 := halves lhs rhs 1 0 0
    (by decide +kernel) (by decide +kernel)
private theorem p101 : row lhs rhs 1 0 1 := halves lhs rhs 1 0 1
    (by decide +kernel) (by decide +kernel)
private theorem p102 : row lhs rhs 1 0 2 := halves lhs rhs 1 0 2
    (by decide +kernel) (by decide +kernel)
private theorem p103 : row lhs rhs 1 0 3 := halves lhs rhs 1 0 3
    (by decide +kernel) (by decide +kernel)
private theorem p104 : row lhs rhs 1 0 4 := halves lhs rhs 1 0 4
    (by decide +kernel) (by decide +kernel)
private theorem p105 : row lhs rhs 1 0 5 := halves lhs rhs 1 0 5
    (by decide +kernel) (by decide +kernel)
private theorem p110 : row lhs rhs 1 1 0 := halves lhs rhs 1 1 0
    (by decide +kernel) (by decide +kernel)
private theorem p111 : row lhs rhs 1 1 1 := halves lhs rhs 1 1 1
    (by decide +kernel) (by decide +kernel)
private theorem p112 : row lhs rhs 1 1 2 := halves lhs rhs 1 1 2
    (by decide +kernel) (by decide +kernel)
private theorem p113 : row lhs rhs 1 1 3 := halves lhs rhs 1 1 3
    (by decide +kernel) (by decide +kernel)
private theorem p114 : row lhs rhs 1 1 4 := halves lhs rhs 1 1 4
    (by decide +kernel) (by decide +kernel)
private theorem p115 : row lhs rhs 1 1 5 := halves lhs rhs 1 1 5
    (by decide +kernel) (by decide +kernel)
private theorem p120 : row lhs rhs 1 2 0 := halves lhs rhs 1 2 0
    (by decide +kernel) (by decide +kernel)
private theorem p121 : row lhs rhs 1 2 1 := halves lhs rhs 1 2 1
    (by decide +kernel) (by decide +kernel)
private theorem p122 : row lhs rhs 1 2 2 := halves lhs rhs 1 2 2
    (by decide +kernel) (by decide +kernel)
private theorem p123 : row lhs rhs 1 2 3 := halves lhs rhs 1 2 3
    (by decide +kernel) (by decide +kernel)
private theorem p124 : row lhs rhs 1 2 4 := halves lhs rhs 1 2 4
    (by decide +kernel) (by decide +kernel)
private theorem p125 : row lhs rhs 1 2 5 := halves lhs rhs 1 2 5
    (by decide +kernel) (by decide +kernel)
private theorem p130 : row lhs rhs 1 3 0 := halves lhs rhs 1 3 0
    (by decide +kernel) (by decide +kernel)
private theorem p131 : row lhs rhs 1 3 1 := halves lhs rhs 1 3 1
    (by decide +kernel) (by decide +kernel)
private theorem p132 : row lhs rhs 1 3 2 := halves lhs rhs 1 3 2
    (by decide +kernel) (by decide +kernel)
private theorem p133 : row lhs rhs 1 3 3 := halves lhs rhs 1 3 3
    (by decide +kernel) (by decide +kernel)
private theorem p134 : row lhs rhs 1 3 4 := halves lhs rhs 1 3 4
    (by decide +kernel) (by decide +kernel)
private theorem p135 : row lhs rhs 1 3 5 := halves lhs rhs 1 3 5
    (by decide +kernel) (by decide +kernel)
private theorem p140 : row lhs rhs 1 4 0 := halves lhs rhs 1 4 0
    (by decide +kernel) (by decide +kernel)
private theorem p141 : row lhs rhs 1 4 1 := halves lhs rhs 1 4 1
    (by decide +kernel) (by decide +kernel)
private theorem p142 : row lhs rhs 1 4 2 := halves lhs rhs 1 4 2
    (by decide +kernel) (by decide +kernel)
private theorem p143 : row lhs rhs 1 4 3 := halves lhs rhs 1 4 3
    (by decide +kernel) (by decide +kernel)
private theorem p144 : row lhs rhs 1 4 4 := halves lhs rhs 1 4 4
    (by decide +kernel) (by decide +kernel)
private theorem p145 : row lhs rhs 1 4 5 := halves lhs rhs 1 4 5
    (by decide +kernel) (by decide +kernel)
private theorem p150 : row lhs rhs 1 5 0 := halves lhs rhs 1 5 0
    (by decide +kernel) (by decide +kernel)
private theorem p151 : row lhs rhs 1 5 1 := halves lhs rhs 1 5 1
    (by decide +kernel) (by decide +kernel)
private theorem p152 : row lhs rhs 1 5 2 := halves lhs rhs 1 5 2
    (by decide +kernel) (by decide +kernel)
private theorem p153 : row lhs rhs 1 5 3 := halves lhs rhs 1 5 3
    (by decide +kernel) (by decide +kernel)
private theorem p154 : row lhs rhs 1 5 4 := halves lhs rhs 1 5 4
    (by decide +kernel) (by decide +kernel)
private theorem p155 : row lhs rhs 1 5 5 := halves lhs rhs 1 5 5
    (by decide +kernel) (by decide +kernel)
private theorem p200 : row lhs rhs 2 0 0 := halves lhs rhs 2 0 0
    (by decide +kernel) (by decide +kernel)
private theorem p201 : row lhs rhs 2 0 1 := halves lhs rhs 2 0 1
    (by decide +kernel) (by decide +kernel)
private theorem p202 : row lhs rhs 2 0 2 := halves lhs rhs 2 0 2
    (by decide +kernel) (by decide +kernel)
private theorem p203 : row lhs rhs 2 0 3 := halves lhs rhs 2 0 3
    (by decide +kernel) (by decide +kernel)
private theorem p204 : row lhs rhs 2 0 4 := halves lhs rhs 2 0 4
    (by decide +kernel) (by decide +kernel)
private theorem p205 : row lhs rhs 2 0 5 := halves lhs rhs 2 0 5
    (by decide +kernel) (by decide +kernel)
private theorem p210 : row lhs rhs 2 1 0 := halves lhs rhs 2 1 0
    (by decide +kernel) (by decide +kernel)
private theorem p211 : row lhs rhs 2 1 1 := halves lhs rhs 2 1 1
    (by decide +kernel) (by decide +kernel)
private theorem p212 : row lhs rhs 2 1 2 := halves lhs rhs 2 1 2
    (by decide +kernel) (by decide +kernel)
private theorem p213 : row lhs rhs 2 1 3 := halves lhs rhs 2 1 3
    (by decide +kernel) (by decide +kernel)
private theorem p214 : row lhs rhs 2 1 4 := halves lhs rhs 2 1 4
    (by decide +kernel) (by decide +kernel)
private theorem p215 : row lhs rhs 2 1 5 := halves lhs rhs 2 1 5
    (by decide +kernel) (by decide +kernel)
private theorem p220 : row lhs rhs 2 2 0 := halves lhs rhs 2 2 0
    (by decide +kernel) (by decide +kernel)
private theorem p221 : row lhs rhs 2 2 1 := halves lhs rhs 2 2 1
    (by decide +kernel) (by decide +kernel)
private theorem p222 : row lhs rhs 2 2 2 := halves lhs rhs 2 2 2
    (by decide +kernel) (by decide +kernel)
private theorem p223 : row lhs rhs 2 2 3 := halves lhs rhs 2 2 3
    (by decide +kernel) (by decide +kernel)
private theorem p224 : row lhs rhs 2 2 4 := halves lhs rhs 2 2 4
    (by decide +kernel) (by decide +kernel)
private theorem p225 : row lhs rhs 2 2 5 := halves lhs rhs 2 2 5
    (by decide +kernel) (by decide +kernel)
private theorem p230 : row lhs rhs 2 3 0 := halves lhs rhs 2 3 0
    (by decide +kernel) (by decide +kernel)
private theorem p231 : row lhs rhs 2 3 1 := halves lhs rhs 2 3 1
    (by decide +kernel) (by decide +kernel)
private theorem p232 : row lhs rhs 2 3 2 := halves lhs rhs 2 3 2
    (by decide +kernel) (by decide +kernel)
private theorem p233 : row lhs rhs 2 3 3 := halves lhs rhs 2 3 3
    (by decide +kernel) (by decide +kernel)
private theorem p234 : row lhs rhs 2 3 4 := halves lhs rhs 2 3 4
    (by decide +kernel) (by decide +kernel)
private theorem p235 : row lhs rhs 2 3 5 := halves lhs rhs 2 3 5
    (by decide +kernel) (by decide +kernel)
private theorem p240 : row lhs rhs 2 4 0 := halves lhs rhs 2 4 0
    (by decide +kernel) (by decide +kernel)
private theorem p241 : row lhs rhs 2 4 1 := halves lhs rhs 2 4 1
    (by decide +kernel) (by decide +kernel)
private theorem p242 : row lhs rhs 2 4 2 := halves lhs rhs 2 4 2
    (by decide +kernel) (by decide +kernel)
private theorem p243 : row lhs rhs 2 4 3 := halves lhs rhs 2 4 3
    (by decide +kernel) (by decide +kernel)
private theorem p244 : row lhs rhs 2 4 4 := halves lhs rhs 2 4 4
    (by decide +kernel) (by decide +kernel)
private theorem p245 : row lhs rhs 2 4 5 := halves lhs rhs 2 4 5
    (by decide +kernel) (by decide +kernel)
private theorem p250 : row lhs rhs 2 5 0 := halves lhs rhs 2 5 0
    (by decide +kernel) (by decide +kernel)
private theorem p251 : row lhs rhs 2 5 1 := halves lhs rhs 2 5 1
    (by decide +kernel) (by decide +kernel)
private theorem p252 : row lhs rhs 2 5 2 := halves lhs rhs 2 5 2
    (by decide +kernel) (by decide +kernel)
private theorem p253 : row lhs rhs 2 5 3 := halves lhs rhs 2 5 3
    (by decide +kernel) (by decide +kernel)
private theorem p254 : row lhs rhs 2 5 4 := halves lhs rhs 2 5 4
    (by decide +kernel) (by decide +kernel)
private theorem p255 : row lhs rhs 2 5 5 := halves lhs rhs 2 5 5
    (by decide +kernel) (by decide +kernel)
private theorem p300 : row lhs rhs 3 0 0 := halves lhs rhs 3 0 0
    (by decide +kernel) (by decide +kernel)
private theorem p301 : row lhs rhs 3 0 1 := halves lhs rhs 3 0 1
    (by decide +kernel) (by decide +kernel)
private theorem p302 : row lhs rhs 3 0 2 := halves lhs rhs 3 0 2
    (by decide +kernel) (by decide +kernel)
private theorem p303 : row lhs rhs 3 0 3 := halves lhs rhs 3 0 3
    (by decide +kernel) (by decide +kernel)
private theorem p304 : row lhs rhs 3 0 4 := halves lhs rhs 3 0 4
    (by decide +kernel) (by decide +kernel)
private theorem p305 : row lhs rhs 3 0 5 := halves lhs rhs 3 0 5
    (by decide +kernel) (by decide +kernel)
private theorem p310 : row lhs rhs 3 1 0 := halves lhs rhs 3 1 0
    (by decide +kernel) (by decide +kernel)
private theorem p311 : row lhs rhs 3 1 1 := halves lhs rhs 3 1 1
    (by decide +kernel) (by decide +kernel)
private theorem p312 : row lhs rhs 3 1 2 := halves lhs rhs 3 1 2
    (by decide +kernel) (by decide +kernel)
private theorem p313 : row lhs rhs 3 1 3 := halves lhs rhs 3 1 3
    (by decide +kernel) (by decide +kernel)
private theorem p314 : row lhs rhs 3 1 4 := halves lhs rhs 3 1 4
    (by decide +kernel) (by decide +kernel)
private theorem p315 : row lhs rhs 3 1 5 := halves lhs rhs 3 1 5
    (by decide +kernel) (by decide +kernel)
private theorem p320 : row lhs rhs 3 2 0 := halves lhs rhs 3 2 0
    (by decide +kernel) (by decide +kernel)
private theorem p321 : row lhs rhs 3 2 1 := halves lhs rhs 3 2 1
    (by decide +kernel) (by decide +kernel)
private theorem p322 : row lhs rhs 3 2 2 := halves lhs rhs 3 2 2
    (by decide +kernel) (by decide +kernel)
private theorem p323 : row lhs rhs 3 2 3 := halves lhs rhs 3 2 3
    (by decide +kernel) (by decide +kernel)
private theorem p324 : row lhs rhs 3 2 4 := halves lhs rhs 3 2 4
    (by decide +kernel) (by decide +kernel)
private theorem p325 : row lhs rhs 3 2 5 := halves lhs rhs 3 2 5
    (by decide +kernel) (by decide +kernel)
private theorem p330 : row lhs rhs 3 3 0 := halves lhs rhs 3 3 0
    (by decide +kernel) (by decide +kernel)
private theorem p331 : row lhs rhs 3 3 1 := halves lhs rhs 3 3 1
    (by decide +kernel) (by decide +kernel)
private theorem p332 : row lhs rhs 3 3 2 := halves lhs rhs 3 3 2
    (by decide +kernel) (by decide +kernel)
private theorem p333 : row lhs rhs 3 3 3 := halves lhs rhs 3 3 3
    (by decide +kernel) (by decide +kernel)
private theorem p334 : row lhs rhs 3 3 4 := halves lhs rhs 3 3 4
    (by decide +kernel) (by decide +kernel)
private theorem p335 : row lhs rhs 3 3 5 := halves lhs rhs 3 3 5
    (by decide +kernel) (by decide +kernel)
private theorem p340 : row lhs rhs 3 4 0 := halves lhs rhs 3 4 0
    (by decide +kernel) (by decide +kernel)
private theorem p341 : row lhs rhs 3 4 1 := halves lhs rhs 3 4 1
    (by decide +kernel) (by decide +kernel)
private theorem p342 : row lhs rhs 3 4 2 := halves lhs rhs 3 4 2
    (by decide +kernel) (by decide +kernel)
private theorem p343 : row lhs rhs 3 4 3 := halves lhs rhs 3 4 3
    (by decide +kernel) (by decide +kernel)
private theorem p344 : row lhs rhs 3 4 4 := halves lhs rhs 3 4 4
    (by decide +kernel) (by decide +kernel)
private theorem p345 : row lhs rhs 3 4 5 := halves lhs rhs 3 4 5
    (by decide +kernel) (by decide +kernel)
private theorem p350 : row lhs rhs 3 5 0 := halves lhs rhs 3 5 0
    (by decide +kernel) (by decide +kernel)
private theorem p351 : row lhs rhs 3 5 1 := halves lhs rhs 3 5 1
    (by decide +kernel) (by decide +kernel)
private theorem p352 : row lhs rhs 3 5 2 := halves lhs rhs 3 5 2
    (by decide +kernel) (by decide +kernel)
private theorem p353 : row lhs rhs 3 5 3 := halves lhs rhs 3 5 3
    (by decide +kernel) (by decide +kernel)
private theorem p354 : row lhs rhs 3 5 4 := halves lhs rhs 3 5 4
    (by decide +kernel) (by decide +kernel)
private theorem p355 : row lhs rhs 3 5 5 := halves lhs rhs 3 5 5
    (by decide +kernel) (by decide +kernel)
private theorem p400 : row lhs rhs 4 0 0 := halves lhs rhs 4 0 0
    (by decide +kernel) (by decide +kernel)
private theorem p401 : row lhs rhs 4 0 1 := halves lhs rhs 4 0 1
    (by decide +kernel) (by decide +kernel)
private theorem p402 : row lhs rhs 4 0 2 := halves lhs rhs 4 0 2
    (by decide +kernel) (by decide +kernel)
private theorem p403 : row lhs rhs 4 0 3 := halves lhs rhs 4 0 3
    (by decide +kernel) (by decide +kernel)
private theorem p404 : row lhs rhs 4 0 4 := halves lhs rhs 4 0 4
    (by decide +kernel) (by decide +kernel)
private theorem p405 : row lhs rhs 4 0 5 := halves lhs rhs 4 0 5
    (by decide +kernel) (by decide +kernel)
private theorem p410 : row lhs rhs 4 1 0 := halves lhs rhs 4 1 0
    (by decide +kernel) (by decide +kernel)
private theorem p411 : row lhs rhs 4 1 1 := halves lhs rhs 4 1 1
    (by decide +kernel) (by decide +kernel)
private theorem p412 : row lhs rhs 4 1 2 := halves lhs rhs 4 1 2
    (by decide +kernel) (by decide +kernel)
private theorem p413 : row lhs rhs 4 1 3 := halves lhs rhs 4 1 3
    (by decide +kernel) (by decide +kernel)
private theorem p414 : row lhs rhs 4 1 4 := halves lhs rhs 4 1 4
    (by decide +kernel) (by decide +kernel)
private theorem p415 : row lhs rhs 4 1 5 := halves lhs rhs 4 1 5
    (by decide +kernel) (by decide +kernel)
private theorem p420 : row lhs rhs 4 2 0 := halves lhs rhs 4 2 0
    (by decide +kernel) (by decide +kernel)
private theorem p421 : row lhs rhs 4 2 1 := halves lhs rhs 4 2 1
    (by decide +kernel) (by decide +kernel)
private theorem p422 : row lhs rhs 4 2 2 := halves lhs rhs 4 2 2
    (by decide +kernel) (by decide +kernel)
private theorem p423 : row lhs rhs 4 2 3 := halves lhs rhs 4 2 3
    (by decide +kernel) (by decide +kernel)
private theorem p424 : row lhs rhs 4 2 4 := halves lhs rhs 4 2 4
    (by decide +kernel) (by decide +kernel)
private theorem p425 : row lhs rhs 4 2 5 := halves lhs rhs 4 2 5
    (by decide +kernel) (by decide +kernel)
private theorem p430 : row lhs rhs 4 3 0 := halves lhs rhs 4 3 0
    (by decide +kernel) (by decide +kernel)
private theorem p431 : row lhs rhs 4 3 1 := halves lhs rhs 4 3 1
    (by decide +kernel) (by decide +kernel)
private theorem p432 : row lhs rhs 4 3 2 := halves lhs rhs 4 3 2
    (by decide +kernel) (by decide +kernel)
private theorem p433 : row lhs rhs 4 3 3 := halves lhs rhs 4 3 3
    (by decide +kernel) (by decide +kernel)
private theorem p434 : row lhs rhs 4 3 4 := halves lhs rhs 4 3 4
    (by decide +kernel) (by decide +kernel)
private theorem p435 : row lhs rhs 4 3 5 := halves lhs rhs 4 3 5
    (by decide +kernel) (by decide +kernel)
private theorem p440 : row lhs rhs 4 4 0 := halves lhs rhs 4 4 0
    (by decide +kernel) (by decide +kernel)
private theorem p441 : row lhs rhs 4 4 1 := halves lhs rhs 4 4 1
    (by decide +kernel) (by decide +kernel)
private theorem p442 : row lhs rhs 4 4 2 := halves lhs rhs 4 4 2
    (by decide +kernel) (by decide +kernel)
private theorem p443 : row lhs rhs 4 4 3 := halves lhs rhs 4 4 3
    (by decide +kernel) (by decide +kernel)
private theorem p444 : row lhs rhs 4 4 4 := halves lhs rhs 4 4 4
    (by decide +kernel) (by decide +kernel)
private theorem p445 : row lhs rhs 4 4 5 := halves lhs rhs 4 4 5
    (by decide +kernel) (by decide +kernel)
private theorem p450 : row lhs rhs 4 5 0 := halves lhs rhs 4 5 0
    (by decide +kernel) (by decide +kernel)
private theorem p451 : row lhs rhs 4 5 1 := halves lhs rhs 4 5 1
    (by decide +kernel) (by decide +kernel)
private theorem p452 : row lhs rhs 4 5 2 := halves lhs rhs 4 5 2
    (by decide +kernel) (by decide +kernel)
private theorem p453 : row lhs rhs 4 5 3 := halves lhs rhs 4 5 3
    (by decide +kernel) (by decide +kernel)
private theorem p454 : row lhs rhs 4 5 4 := halves lhs rhs 4 5 4
    (by decide +kernel) (by decide +kernel)
private theorem p455 : row lhs rhs 4 5 5 := halves lhs rhs 4 5 5
    (by decide +kernel) (by decide +kernel)
private theorem p500 : row lhs rhs 5 0 0 := halves lhs rhs 5 0 0
    (by decide +kernel) (by decide +kernel)
private theorem p501 : row lhs rhs 5 0 1 := halves lhs rhs 5 0 1
    (by decide +kernel) (by decide +kernel)
private theorem p502 : row lhs rhs 5 0 2 := halves lhs rhs 5 0 2
    (by decide +kernel) (by decide +kernel)
private theorem p503 : row lhs rhs 5 0 3 := halves lhs rhs 5 0 3
    (by decide +kernel) (by decide +kernel)
private theorem p504 : row lhs rhs 5 0 4 := halves lhs rhs 5 0 4
    (by decide +kernel) (by decide +kernel)
private theorem p505 : row lhs rhs 5 0 5 := halves lhs rhs 5 0 5
    (by decide +kernel) (by decide +kernel)
private theorem p510 : row lhs rhs 5 1 0 := halves lhs rhs 5 1 0
    (by decide +kernel) (by decide +kernel)
private theorem p511 : row lhs rhs 5 1 1 := halves lhs rhs 5 1 1
    (by decide +kernel) (by decide +kernel)
private theorem p512 : row lhs rhs 5 1 2 := halves lhs rhs 5 1 2
    (by decide +kernel) (by decide +kernel)
private theorem p513 : row lhs rhs 5 1 3 := halves lhs rhs 5 1 3
    (by decide +kernel) (by decide +kernel)
private theorem p514 : row lhs rhs 5 1 4 := halves lhs rhs 5 1 4
    (by decide +kernel) (by decide +kernel)
private theorem p515 : row lhs rhs 5 1 5 := halves lhs rhs 5 1 5
    (by decide +kernel) (by decide +kernel)
private theorem p520 : row lhs rhs 5 2 0 := halves lhs rhs 5 2 0
    (by decide +kernel) (by decide +kernel)
private theorem p521 : row lhs rhs 5 2 1 := halves lhs rhs 5 2 1
    (by decide +kernel) (by decide +kernel)
private theorem p522 : row lhs rhs 5 2 2 := halves lhs rhs 5 2 2
    (by decide +kernel) (by decide +kernel)
private theorem p523 : row lhs rhs 5 2 3 := halves lhs rhs 5 2 3
    (by decide +kernel) (by decide +kernel)
private theorem p524 : row lhs rhs 5 2 4 := halves lhs rhs 5 2 4
    (by decide +kernel) (by decide +kernel)
private theorem p525 : row lhs rhs 5 2 5 := halves lhs rhs 5 2 5
    (by decide +kernel) (by decide +kernel)
private theorem p530 : row lhs rhs 5 3 0 := halves lhs rhs 5 3 0
    (by decide +kernel) (by decide +kernel)
private theorem p531 : row lhs rhs 5 3 1 := halves lhs rhs 5 3 1
    (by decide +kernel) (by decide +kernel)
private theorem p532 : row lhs rhs 5 3 2 := halves lhs rhs 5 3 2
    (by decide +kernel) (by decide +kernel)
private theorem p533 : row lhs rhs 5 3 3 := halves lhs rhs 5 3 3
    (by decide +kernel) (by decide +kernel)
private theorem p534 : row lhs rhs 5 3 4 := halves lhs rhs 5 3 4
    (by decide +kernel) (by decide +kernel)
private theorem p535 : row lhs rhs 5 3 5 := halves lhs rhs 5 3 5
    (by decide +kernel) (by decide +kernel)
private theorem p540 : row lhs rhs 5 4 0 := halves lhs rhs 5 4 0
    (by decide +kernel) (by decide +kernel)
private theorem p541 : row lhs rhs 5 4 1 := halves lhs rhs 5 4 1
    (by decide +kernel) (by decide +kernel)
private theorem p542 : row lhs rhs 5 4 2 := halves lhs rhs 5 4 2
    (by decide +kernel) (by decide +kernel)
private theorem p543 : row lhs rhs 5 4 3 := halves lhs rhs 5 4 3
    (by decide +kernel) (by decide +kernel)
private theorem p544 : row lhs rhs 5 4 4 := halves lhs rhs 5 4 4
    (by decide +kernel) (by decide +kernel)
private theorem p545 : row lhs rhs 5 4 5 := halves lhs rhs 5 4 5
    (by decide +kernel) (by decide +kernel)
private theorem p550 : row lhs rhs 5 5 0 := halves lhs rhs 5 5 0
    (by decide +kernel) (by decide +kernel)
private theorem p551 : row lhs rhs 5 5 1 := halves lhs rhs 5 5 1
    (by decide +kernel) (by decide +kernel)
private theorem p552 : row lhs rhs 5 5 2 := halves lhs rhs 5 5 2
    (by decide +kernel) (by decide +kernel)
private theorem p553 : row lhs rhs 5 5 3 := halves lhs rhs 5 5 3
    (by decide +kernel) (by decide +kernel)
private theorem p554 : row lhs rhs 5 5 4 := halves lhs rhs 5 5 4
    (by decide +kernel) (by decide +kernel)
private theorem p555 : row lhs rhs 5 5 5 := halves lhs rhs 5 5 5
    (by decide +kernel) (by decide +kernel)

theorem accepted : EqualRows lhs rhs :=
  cover lhs rhs (cover6 (P := fun i => ∀ j k : Fin 6, row lhs rhs i j k)
    (cover6 (P := fun j => ∀ k : Fin 6, row lhs rhs 0 j k)
      (cover6 (P := fun k => row lhs rhs 0 0 k) p000 p001 p002 p003 p004 p005)
      (cover6 (P := fun k => row lhs rhs 0 1 k) p010 p011 p012 p013 p014 p015)
      (cover6 (P := fun k => row lhs rhs 0 2 k) p020 p021 p022 p023 p024 p025)
      (cover6 (P := fun k => row lhs rhs 0 3 k) p030 p031 p032 p033 p034 p035)
      (cover6 (P := fun k => row lhs rhs 0 4 k) p040 p041 p042 p043 p044 p045)
      (cover6 (P := fun k => row lhs rhs 0 5 k) p050 p051 p052 p053 p054 p055))
    (cover6 (P := fun j => ∀ k : Fin 6, row lhs rhs 1 j k)
      (cover6 (P := fun k => row lhs rhs 1 0 k) p100 p101 p102 p103 p104 p105)
      (cover6 (P := fun k => row lhs rhs 1 1 k) p110 p111 p112 p113 p114 p115)
      (cover6 (P := fun k => row lhs rhs 1 2 k) p120 p121 p122 p123 p124 p125)
      (cover6 (P := fun k => row lhs rhs 1 3 k) p130 p131 p132 p133 p134 p135)
      (cover6 (P := fun k => row lhs rhs 1 4 k) p140 p141 p142 p143 p144 p145)
      (cover6 (P := fun k => row lhs rhs 1 5 k) p150 p151 p152 p153 p154 p155))
    (cover6 (P := fun j => ∀ k : Fin 6, row lhs rhs 2 j k)
      (cover6 (P := fun k => row lhs rhs 2 0 k) p200 p201 p202 p203 p204 p205)
      (cover6 (P := fun k => row lhs rhs 2 1 k) p210 p211 p212 p213 p214 p215)
      (cover6 (P := fun k => row lhs rhs 2 2 k) p220 p221 p222 p223 p224 p225)
      (cover6 (P := fun k => row lhs rhs 2 3 k) p230 p231 p232 p233 p234 p235)
      (cover6 (P := fun k => row lhs rhs 2 4 k) p240 p241 p242 p243 p244 p245)
      (cover6 (P := fun k => row lhs rhs 2 5 k) p250 p251 p252 p253 p254 p255))
    (cover6 (P := fun j => ∀ k : Fin 6, row lhs rhs 3 j k)
      (cover6 (P := fun k => row lhs rhs 3 0 k) p300 p301 p302 p303 p304 p305)
      (cover6 (P := fun k => row lhs rhs 3 1 k) p310 p311 p312 p313 p314 p315)
      (cover6 (P := fun k => row lhs rhs 3 2 k) p320 p321 p322 p323 p324 p325)
      (cover6 (P := fun k => row lhs rhs 3 3 k) p330 p331 p332 p333 p334 p335)
      (cover6 (P := fun k => row lhs rhs 3 4 k) p340 p341 p342 p343 p344 p345)
      (cover6 (P := fun k => row lhs rhs 3 5 k) p350 p351 p352 p353 p354 p355))
    (cover6 (P := fun j => ∀ k : Fin 6, row lhs rhs 4 j k)
      (cover6 (P := fun k => row lhs rhs 4 0 k) p400 p401 p402 p403 p404 p405)
      (cover6 (P := fun k => row lhs rhs 4 1 k) p410 p411 p412 p413 p414 p415)
      (cover6 (P := fun k => row lhs rhs 4 2 k) p420 p421 p422 p423 p424 p425)
      (cover6 (P := fun k => row lhs rhs 4 3 k) p430 p431 p432 p433 p434 p435)
      (cover6 (P := fun k => row lhs rhs 4 4 k) p440 p441 p442 p443 p444 p445)
      (cover6 (P := fun k => row lhs rhs 4 5 k) p450 p451 p452 p453 p454 p455))
    (cover6 (P := fun j => ∀ k : Fin 6, row lhs rhs 5 j k)
      (cover6 (P := fun k => row lhs rhs 5 0 k) p500 p501 p502 p503 p504 p505)
      (cover6 (P := fun k => row lhs rhs 5 1 k) p510 p511 p512 p513 p514 p515)
      (cover6 (P := fun k => row lhs rhs 5 2 k) p520 p521 p522 p523 p524 p525)
      (cover6 (P := fun k => row lhs rhs 5 3 k) p530 p531 p532 p533 p534 p535)
      (cover6 (P := fun k => row lhs rhs 5 4 k) p540 p541 p542 p543 p544 p545)
      (cover6 (P := fun k => row lhs rhs 5 5 k) p550 p551 p552 p553 p554 p555)))

end Check52

end Butson.EightMoment.Exact.Packet
