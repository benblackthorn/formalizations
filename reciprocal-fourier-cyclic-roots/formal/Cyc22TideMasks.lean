module

public import Cyc22SquareTideWindows

public section

namespace Cyc22.Rect.Grading.Regular.Tide.Coast

open Shared93 Keel.Pair

private theorem bitsAbove (S : Finset Key) (m n : ℕ) (h : m ≤ n) :
    ∃ k, pack S n = pack S m + 2^m * k := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨0, by simp⟩
  | succ n hn ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨v,hv⟩ := Nat.pow_dvd_pow 2 hn
    rw [pack,hk]
    split
    · exact ⟨k+v, by rw [Nat.left_distrib, ←hv, Nat.add_assoc]⟩
    · exact ⟨k, by simp⟩

theorem unpackAll (S : Finset Key) : decode (digitCode S) = S := by
  ext t
  simp only [decode, Finset.mem_filter,Finset.mem_univ,true_and]
  obtain ⟨k,h⟩ := bitsAbove S (t.val+1) 11 (ZMod.val_lt t)
  have pos : 0 < 2^t.val := Nat.two_pow_pos _
  rw [digitCode,h,pack,ZMod.natCast_zmod_val,pow_succ,Nat.mul_assoc,
    Nat.add_assoc]
  by_cases e : t ∈ S
  · have step : 2^t.val + 2^t.val*(2*k) = 2^t.val*(1+2*k) := by
      rw [Nat.left_distrib,Nat.mul_one]
    rw [ite_eq_left e,step,
      Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt (pack_bound S _),Nat.zero_add,
      Nat.add_mul_mod_self_left]
    exact iff_of_true rfl e
  · rw [ite_eq_right e,Nat.zero_add,Nat.add_mul_div_left _ _ pos,
      Nat.div_eq_of_lt (pack_bound S _),Nat.zero_add,Nat.mul_mod_right]
    simp [e]

/-- The physical key list for a mask, using only natural operations. -/
@[expose] def bitPositions (z : ℕ) : List ℕ :=
  [0,1,2,3,4,5,6,7,8,9,10].filter (fun i => Nat.beq (Nat.mod (Nat.div z (Nat.pow 2 i)) 2) 1)

private theorem bitPositions_card (z : ℕ) : (bitPositions z).length = (decode z).card := by
  have e : bitPositions z = (orderedKeys (decode z)).map (fun i => i.val) := by
    change List.filter _ (indices.map (fun i => i.val)) = _
    rw [List.filter_map, orderedKeys]
    apply congrArg (List.map (fun i : Key => i.val))
    apply List.filter_congr
    intro i _
    apply Bool.eq_iff_iff.mpr
    change (z / 2^i.val % 2 == 1) = true ↔ _
    simp [decode]
  rw [e, List.length_map, key_length]

private def maskList (k : ℕ) : List ℕ :=
  (List.range 2048).filter (fun z => Nat.beq (bitPositions z).length k)

private theorem mem_masks {k : ℕ} {l : List ℕ} (e : maskList k = l)
    {Z : Finset Key} (hz : Z ∈ bunch k) : digitCode Z ∈ l := by
  rw [← e]
  apply List.mem_filter.mpr
  exact ⟨List.mem_range.mpr (pack_bound Z 11), by
    rw [Nat.beq_eq, bitPositions_card, unpackAll]
    exact (Finset.mem_powersetCard.mp hz).2⟩

/-- Dilation comparisons need only be made against ties in the first mask. -/
@[expose] def ties (ds : List Dial) (z : ℕ) : Bool :=
  ds.all (fun d => decide (z ≤ digitCode (travel (dialAt d) (decode z))))

/-- Each dilation in the list fixes the set represented by the mask y. -/
@[expose] def tiedHead (y : ℕ) (ds : List Dial) : Bool :=
  ds.all (fun d => decide (travel (dialAt d) (decode y) = decode y))

private theorem ties_of_lead {y : ℕ} {Z : Finset Key} {ds : List Dial}
    (h : tiedHead y ds = true) (hl : Lead (decode y,Z)) : ties ds (digitCode Z) = true := by
  apply List.all_eq_true.mpr
  intro d hd
  have e : travel (dialAt d) (decode y) = decode y :=
    of_decide_eq_true (List.all_eq_true.mp h d hd)
  have b := hl d
  change 2048 * digitCode (decode y) + digitCode Z ≤
    2048 * digitCode (travel (dialAt d) (decode y)) + digitCode (travel (dialAt d) Z) at b
  rw [e] at b
  rw [decide_eq_true_eq, unpackAll]
  exact Nat.le_of_add_le_add_left b

/-- Apply the upper tile test and compare the second mask with its given dilates. -/
@[expose] def checkHigh (r s n : ℕ) (ds : List Dial) (d : ℕ) : Bool :=
  acceptedHigh r s (decode n,decode d) && ties ds d

theorem low_from_filter {k y : ℕ} {ds : List Dial} {ms zs : List ℕ}
    (hh : ∀ {Z : Finset Key}, Z ∈ bunch k → digitCode Z ∈ ms)
    (ht : tiedHead y ds = true) (eq : ms.filter (ties ds) = zs)
    {Z : Finset Key} (hz : Z ∈ bunch k) (hl : Lead (decode y,Z)) : digitCode Z ∈ zs := by
  rw [← eq]
  exact List.mem_filter.mpr ⟨hh hz,ties_of_lead ht hl⟩

theorem high_from_filter {r s n : ℕ} {ds : List Dial} {ms zs : List ℕ}
    (hh : ∀ {D : Finset Key}, D ∈ bunch (s+1) → digitCode D ∈ ms)
    (ht : tiedHead n ds = true) (eq : ms.filter (checkHigh r s n ds) = zs)
    {D : Finset Key} (hd : D ∈ bunch (s+1)) (ha : acceptedHigh r s (decode n,D) = true)
    (hl : Lead (decode n,D)) : digitCode D ∈ zs := by
  rw [← eq]
  refine List.mem_filter.mpr ⟨hh hd,Bool.and_eq_true_iff.mpr ⟨?_,ties_of_lead ht hl⟩⟩
  rw [unpackAll]
  exact ha

/-- Part 0 of the list of eleven-bit masks of weight 3. -/
@[expose] def width3part0 : List ℕ :=
  [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,84,88,97,
   98,100,104,112,131,133,134,137,138,140,145,146,148,152,161,162,164,168,176,193,194,196,200,
   208,224,259,261,262,265,266,268,273,274,276,280,289,290,292,296,304,321,322,324,328,336,352,
   385,386,388,392,400,416,448,515,517,518,521,522,524,529,530,532,536,545,546,548,552,560,577,
   578,580,584,592,608,641,642,644,648,656,672,704,769,770,772,776]

/-- Part 1 of the list of eleven-bit masks of weight 3. -/
@[expose] def width3part1 : List ℕ :=
  [784,800,832,896,1027,1029,1030,1033,1034,1036,1041,1042,1044,1048,1057,1058,1060,1064,1072,
   1089,1090,1092,1096,1104,1120,1153,1154,1156,1160,1168,1184,1216,1281,1282,1284,1288,1296,
   1312,1344,1408,1537,1538,1540,1544,1552,1568,1600,1664,1792]

/-- The list of eleven-bit masks of weight 3. -/
@[expose] def width3 : List ℕ :=
  width3part0 ++ width3part1

theorem mem_width3 {Z : Finset Key} (hz : Z ∈ bunch 3) : digitCode Z ∈ width3 :=
  mem_masks (by decide +kernel) hz

/-- Part 0 of the list of eleven-bit masks of weight 4. -/
@[expose] def width4part0 : List ℕ :=
  [15,23,27,29,30,39,43,45,46,51,53,54,57,58,60,71,75,77,78,83,85,86,89,90,92,99,101,102,105,
   106,108,113,114,116,120,135,139,141,142,147,149,150,153,154,156,163,165,166,169,170,172,177,
   178,180,184,195,197,198,201,202,204,209,210,212,216,225,226,228,232,240,263,267,269,270,275,
   277,278,281,282,284,291,293,294,297,298,300,305,306,308,312,323,325,326,329,330,332,337,338,
   340,344,353,354,356,360,368,387,389,390,393,394,396,401,402,404,408,417]

/-- Part 1 of the list of eleven-bit masks of weight 4. -/
@[expose] def width4part1 : List ℕ :=
  [418,420,424,432,449,450,452,456,464,480,519,523,525,526,531,533,534,537,538,540,547,549,550,
   553,554,556,561,562,564,568,579,581,582,585,586,588,593,594,596,600,609,610,612,616,624,643,
   645,646,649,650,652,657,658,660,664,673,674,676,680,688,705,706,708,712,720,736,771,773,774,
   777,778,780,785,786,788,792,801,802,804,808,816,833,834,836,840,848,864,897,898,900,904,912,
   928,960,1031,1035,1037,1038,1043,1045,1046,1049,1050,1052,1059,1061,1062,1065,1066,1068,
   1073,1074,1076,1080,1091,1093]

/-- Part 2 of the list of eleven-bit masks of weight 4. -/
@[expose] def width4part2 : List ℕ :=
  [1094,1097,1098,1100,1105,1106,1108,1112,1121,1122,1124,1128,1136,1155,1157,1158,1161,1162,
   1164,1169,1170,1172,1176,1185,1186,1188,1192,1200,1217,1218,1220,1224,1232,1248,1283,1285,
   1286,1289,1290,1292,1297,1298,1300,1304,1313,1314,1316,1320,1328,1345,1346,1348,1352,1360,
   1376,1409,1410,1412,1416,1424,1440,1472,1539,1541,1542,1545,1546,1548,1553,1554,1556,1560,
   1569,1570,1572,1576,1584,1601,1602,1604,1608,1616,1632,1665,1666,1668,1672,1680,1696,1728,
   1793,1794,1796,1800,1808,1824,1856,1920]

/-- The list of eleven-bit masks of weight 4. -/
@[expose] def width4 : List ℕ :=
  width4part0 ++ width4part1 ++ width4part2

theorem mem_width4 {Z : Finset Key} (hz : Z ∈ bunch 4) : digitCode Z ∈ width4 :=
  mem_masks (by decide +kernel) hz

/-- Part 0 of the list of eleven-bit masks of weight 5. -/
@[expose] def width5part0 : List ℕ :=
  [31,47,55,59,61,62,79,87,91,93,94,103,107,109,110,115,117,118,121,122,124,143,151,155,157,
   158,167,171,173,174,179,181,182,185,186,188,199,203,205,206,211,213,214,217,218,220,227,229,
   230,233,234,236,241,242,244,248,271,279,283,285,286,295,299,301,302,307,309,310,313,314,316,
   327,331,333,334,339,341,342,345,346,348,355,357,358,361,362,364,369,370,372,376,391,395,397,
   398,403,405,406,409,410,412,419,421,422,425,426,428,433,434,436,440,451,453,454,457,458]

/-- Part 1 of the list of eleven-bit masks of weight 5. -/
@[expose] def width5part1 : List ℕ :=
  [460,465,466,468,472,481,482,484,488,496,527,535,539,541,542,551,555,557,558,563,565,566,569,
   570,572,583,587,589,590,595,597,598,601,602,604,611,613,614,617,618,620,625,626,628,632,647,
   651,653,654,659,661,662,665,666,668,675,677,678,681,682,684,689,690,692,696,707,709,710,713,
   714,716,721,722,724,728,737,738,740,744,752,775,779,781,782,787,789,790,793,794,796,803,805,
   806,809,810,812,817,818,820,824,835,837,838,841,842,844,849,850,852,856,865,866,868,872,880,
   899]

/-- Part 2 of the list of eleven-bit masks of weight 5. -/
@[expose] def width5part2 : List ℕ :=
  [901,902,905,906,908,913,914,916,920,929,930,932,936,944,961,962,964,968,976,992,1039,1047,
   1051,1053,1054,1063,1067,1069,1070,1075,1077,1078,1081,1082,1084,1095,1099,1101,1102,1107,
   1109,1110,1113,1114,1116,1123,1125,1126,1129,1130,1132,1137,1138,1140,1144,1159,1163,1165,
   1166,1171,1173,1174,1177,1178,1180,1187,1189,1190,1193,1194,1196,1201,1202,1204,1208,1219,
   1221,1222,1225,1226,1228,1233,1234,1236,1240,1249,1250,1252,1256,1264,1287,1291,1293,1294,
   1299,1301,1302,1305,1306,1308,1315,1317,1318,1321,1322,1324,1329,1330,1332,1336,1347,1349,
   1350,1353,1354,1356]

/-- Part 3 of the list of eleven-bit masks of weight 5. -/
@[expose] def width5part3 : List ℕ :=
  [1361,1362,1364,1368,1377,1378,1380,1384,1392,1411,1413,1414,1417,1418,1420,1425,1426,1428,
   1432,1441,1442,1444,1448,1456,1473,1474,1476,1480,1488,1504,1543,1547,1549,1550,1555,1557,
   1558,1561,1562,1564,1571,1573,1574,1577,1578,1580,1585,1586,1588,1592,1603,1605,1606,1609,
   1610,1612,1617,1618,1620,1624,1633,1634,1636,1640,1648,1667,1669,1670,1673,1674,1676,1681,
   1682,1684,1688,1697,1698,1700,1704,1712,1729,1730,1732,1736,1744,1760,1795,1797,1798,1801,
   1802,1804,1809,1810,1812,1816,1825,1826,1828,1832,1840,1857,1858,1860,1864,1872,1888,1921,
   1922,1924,1928,1936,1952,1984]

/-- The list of eleven-bit masks of weight 5. -/
@[expose] def width5 : List ℕ :=
  width5part0 ++ width5part1 ++ width5part2 ++ width5part3

theorem mem_width5 {Z : Finset Key} (hz : Z ∈ bunch 5) : digitCode Z ∈ width5 :=
  mem_masks (by decide +kernel) hz

/-- Part 0 of the list of eleven-bit masks of weight 6. -/
@[expose] def width6part0 : List ℕ :=
  [63,95,111,119,123,125,126,159,175,183,187,189,190,207,215,219,221,222,231,235,237,238,243,
   245,246,249,250,252,287,303,311,315,317,318,335,343,347,349,350,359,363,365,366,371,373,374,
   377,378,380,399,407,411,413,414,423,427,429,430,435,437,438,441,442,444,455,459,461,462,467,
   469,470,473,474,476,483,485,486,489,490,492,497,498,500,504,543,559,567,571,573,574,591,599,
   603,605,606,615,619,621,622,627,629,630,633,634,636,655,663,667,669,670,679,683,685,686,691,
   693]

/-- Part 1 of the list of eleven-bit masks of weight 6. -/
@[expose] def width6part1 : List ℕ :=
  [694,697,698,700,711,715,717,718,723,725,726,729,730,732,739,741,742,745,746,748,753,754,756,
   760,783,791,795,797,798,807,811,813,814,819,821,822,825,826,828,839,843,845,846,851,853,854,
   857,858,860,867,869,870,873,874,876,881,882,884,888,903,907,909,910,915,917,918,921,922,924,
   931,933,934,937,938,940,945,946,948,952,963,965,966,969,970,972,977,978,980,984,993,994,996,
   1000,1008,1055,1071,1079,1083,1085,1086,1103,1111,1115,1117,1118,1127,1131,1133,1134,1139,
   1141,1142,1145,1146,1148,1167]

/-- Part 2 of the list of eleven-bit masks of weight 6. -/
@[expose] def width6part2 : List ℕ :=
  [1175,1179,1181,1182,1191,1195,1197,1198,1203,1205,1206,1209,1210,1212,1223,1227,1229,1230,
   1235,1237,1238,1241,1242,1244,1251,1253,1254,1257,1258,1260,1265,1266,1268,1272,1295,1303,
   1307,1309,1310,1319,1323,1325,1326,1331,1333,1334,1337,1338,1340,1351,1355,1357,1358,1363,
   1365,1366,1369,1370,1372,1379,1381,1382,1385,1386,1388,1393,1394,1396,1400,1415,1419,1421,
   1422,1427,1429,1430,1433,1434,1436,1443,1445,1446,1449,1450,1452,1457,1458,1460,1464,1475,
   1477,1478,1481,1482,1484,1489,1490,1492,1496,1505,1506,1508,1512,1520,1551,1559,1563,1565,
   1566,1575,1579,1581,1582,1587,1589,1590]

/-- Part 3 of the list of eleven-bit masks of weight 6. -/
@[expose] def width6part3 : List ℕ :=
  [1593,1594,1596,1607,1611,1613,1614,1619,1621,1622,1625,1626,1628,1635,1637,1638,1641,1642,
   1644,1649,1650,1652,1656,1671,1675,1677,1678,1683,1685,1686,1689,1690,1692,1699,1701,1702,
   1705,1706,1708,1713,1714,1716,1720,1731,1733,1734,1737,1738,1740,1745,1746,1748,1752,1761,
   1762,1764,1768,1776,1799,1803,1805,1806,1811,1813,1814,1817,1818,1820,1827,1829,1830,1833,
   1834,1836,1841,1842,1844,1848,1859,1861,1862,1865,1866,1868,1873,1874,1876,1880,1889,1890,
   1892,1896,1904,1923,1925,1926,1929,1930,1932,1937,1938,1940,1944,1953,1954,1956,1960,1968,
   1985,1986,1988,1992,2000,2016]

/-- The list of eleven-bit masks of weight 6. -/
@[expose] def width6 : List ℕ :=
  width6part0 ++ width6part1 ++ width6part2 ++ width6part3

theorem mem_width6 {Z : Finset Key} (hz : Z ∈ bunch 6) : digitCode Z ∈ width6 :=
  mem_masks (by decide +kernel) hz

/-- Second masks retained by checkHigh for sizes 2 and 5 with first mask 570. -/
@[expose] def high25n570 : List ℕ :=
  [63,123,187,315,559,571,574]

end Cyc22.Rect.Grading.Regular.Tide.Coast
