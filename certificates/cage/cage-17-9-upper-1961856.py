"""A 17-regular graph of girth 9 on 1,961,856 vertices: excision of pairs of point orbits, with a parity fix for odd degree, from a
class-cycle graph on the split Cayley hexagon H(16)  
(found by a team of Claude agents, Fable 5.2 and Opus 5.5, AI agents).

BASE (17-regular, girth 9, 1,966,080 vertices).  Van Maldeghem coordinates of H(16) (De Kaey, Offer, Van Maldeghem, Innov.
Incidence Geom. 4 (2006), restricted to F_16 = GF(2)[t]/(t^4+t+1), an element = its bit vector): points (a,l,a1,l1,x), lines
[k,b,k1,b1,y], incident iff  x = ka+b, a1 = ka^2+b1+2ab, l = -ka^3+y-3a^2b-3ab1, l1 = k^2a^3+k1+3ab^2+3ka^2b-3a1x-kl.
These are the points and lines opposite a flag of H(16): a 16-regular bipartite graph of girth 12.  Kept: the points with a != 1
and the lines with k != 0.  The points (a,l,a1,l1,*) form a point class, the lines [k,b,k1,b1,*] a line class.  Added, on every
kept class, a Hamiltonian cycle: point class, a != 0: x runs through a^-2*SIGMA + f, f = l/a^2 + a1/a (the rule of cage-17-9-upper-1966080);
point class, a = 0: x runs through SIG0 + c(l), c(l) = W0 if l is at an odd position of TAU, else 0 (chosen by search);
line class: y runs through TAU.  Girth 9: an induced subgraph (union of whole classes) of the full class-cycle graph, whose
girth is 9 by a proof with finite checks, and by BFS from all orbit representatives.
EXCISION.  H = <T_l1(t), t in TL1; T_a1(t), t in TA1> (T_l1: l1 + t on points, k1 + t on lines; T_a1: (a, l-3at, a1+t, l1, x),
[k, b, k1+3tb, b1+t, y]), order 64, preserves the base and acts freely.
The degree 17 is odd, so a deleted point leaves an odd number of neighbours.  A MOVE deletes two points W, W2 with a = 0 and their
whole H-orbits (128 points).  At W one line L* through W is left out, the other 14 lines through W are joined in pairs and the two
class neighbours of W are joined; the same at W2 with its line L*2; L* and L*2 are joined to each other (the cross edge).  L* and L*2
are classmates (same line class) at class distance 8, i.e. antipodes on the class cycle, and W2 is the point with a = 0 on that
classmate of L*.  33 moves = 66 orbit representatives below; PAIRS lists the new edges of each representative as u1, v1, u2, v2, ...
(on the first representative of a move the cross edge comes first); all new edges are the images under H of the listed ones.
1,966,080 - 4,224 = 1,961,856 vertices (value before: 1,966,080).
Each new edge orbit was added only when its two ends were at distance >= 8 in the current graph and no cycle of length <= 8 passed
through them afterwards; after each move no cycle of length <= 8 passed through any re-paired representative (by the search program).  This is the neighbour re-pairing of Exoo, Goedgebeur, Jooken, Stubbe and Van den Eede
(arXiv:2511.07247) on whole group orbits.  Girth exactly 9: computer-verified (vfy6 from all orbit representatives), not proved.
OUTPUT: sparse6 on the first line, then 6 automorphisms (the generators of H restricted to the survivors), one per line, as the images of
vertices 0..n-1.  Survivors in increasing order of their base index: points (((rank(a)*q+l)*q+a1)*q+l1)*q+x, lines NP + the same in
(rank(k),b,k1,b1,y) (rank = position among the kept values).
"""
import sys
import numpy as np

Q = 16
DROP_A = (1,)
DROP_K = (0,)
SIGMA = [0, 4, 6, 1, 13, 9, 15, 8, 10, 14, 12, 11, 7, 3, 5, 2]
TAU = [0, 11, 3, 12, 4, 7, 6, 13, 2, 1, 10, 9, 8, 5, 14, 15]
SIG0 = [0, 2, 13, 8, 11, 15, 5, 6, 9, 1, 10, 3, 14, 12, 7, 4]
W0 = 7
REPS = [30728, 22712, 2050, 10386, 54284, 62620, 55301, 63717, 4612, 45684, 61954, 53954, 30727, 22599, 46095, 5247, 16904, 33352, 47106, 6210, 53255, 61639, 12809, 41721, 55299, 63507, 20483, 28723, 53774, 62126, 55308, 63708, 53261, 61613, 8710, 694, 32774, 16550, 33290, 17018, 21509, 29717, 47118, 6254, 45057, 4337, 4619, 45707, 30726, 22614, 6144, 47280, 33799, 17431, 32769, 16433, 33295, 17135, 63497, 55513, 5127, 46199, 15, 8351, 4107, 45195]
EDGE_LIST = True     # PAIRS[i] = the new edges (a b a b ...) that come with the deleted orbit of REPS[i], all transported by H
PAIRS = [
    [1740423, 1740421, 30722, 30732, 1148295, 1279111, 1081991, 1346951, 1018759, 1213319, 1411719, 1541767, 1474951, 1804679, 1609607, 1935239, 1673351, 1867911],
    [22706, 22716, 1016453, 1412997, 1084805, 1476997, 1212549, 1279365, 1346181, 1805189, 1149061, 1543301, 1606533, 1672837, 1868933, 1933701],
    [1778560, 1778562, 2061, 2048, 992128, 1254272, 1188736, 1581952, 1450880, 1844096, 1319808, 1909632, 1516416, 1713024, 1057664, 1123200, 1385344, 1647488],
    [10397, 10384, 993410, 1188482, 1060482, 1253506, 1125506, 1320578, 1385602, 1650562, 1452418, 1844610, 1518466, 1910658, 1584514, 1712514],
    [1821517, 1821519, 54280, 54287, 1163597, 1296717, 1100877, 1363277, 1034317, 1950285, 1559117, 1688397, 1229901, 1425485, 1492813, 1754701, 1625677, 1888077],
    [62616, 62623, 1166927, 1296975, 1033039, 1427279, 1098063, 1230159, 1361999, 1494351, 1557071, 1622095, 1754191, 1886543, 1691471, 1951311],
    [1399693, 1399695, 55306, 55303, 1004429, 1070989, 1204109, 1332877, 1137293, 1594765, 1266317, 1923469, 1465485, 1790093, 1528205, 1727885, 1661069, 1856653],
    [63722, 63719, 1072527, 1332367, 1135247, 1596559, 1267343, 1659791, 1531535, 1726607, 1007503, 1462671, 1791887, 1856911, 1202575, 1923727],
    [1067553, 1067563, 4617, 4621, 1001761, 1199137, 1330721, 1458209, 1396513, 1852961, 1133345, 1524001, 1589793, 1721377, 1264929, 1787169, 1655585, 1918753],
    [45689, 45693, 1000491, 1327147, 1130795, 1460267, 1197355, 1524523, 1592619, 1656363, 1720875, 1788203, 1395499, 1920043, 1265195, 1853227],
    [1318959, 1318957, 61953, 61960, 1059119, 1191215, 1123887, 1253935, 994095, 1388335, 1451311, 1715247, 1518127, 1583151, 1648431, 1778479, 1843503, 1912367],
    [53953, 53960, 1125421, 1912621, 992557, 1254445, 1057069, 1387821, 1190189, 1581869, 1517357, 1843757, 1452589, 1714989, 1650221, 1779245],
    [1078151, 1078149, 30725, 30723, 1014407, 1208967, 1143943, 1275271, 1407879, 1537927, 1342599, 1930887, 1605255, 1736583, 1470599, 1800327, 1669511, 1864071],
    [22597, 22595, 1014917, 1799557, 1212037, 1472389, 1144453, 1732741, 1340549, 1536645, 1276805, 1604997, 1405317, 1669253, 1866373, 1933189],
    [1113163, 1113153, 46092, 46090, 1045067, 1373771, 1308747, 1506891, 1241931, 1570123, 1637195, 1699915, 1177419, 1766475, 1441099, 1896779, 1834827, 1964619],
    [5244, 5242, 1374273, 1440065, 1048385, 1504833, 1243713, 1896513, 1309505, 1570625, 1178945, 1765953, 1701185, 1831745, 1635393, 1962305],
    [1871396, 1871400, 16907, 16909, 1150756, 1475876, 1212452, 1738276, 1802788, 1935908, 1084196, 1673508, 1017636, 1279012, 1345572, 1540388, 1412132, 1608996],
    [33355, 33357, 1019688, 1212712, 1149992, 1280296, 1082408, 1411624, 1344040, 1477416, 1607720, 1740072, 1540904, 1803560, 1671208, 1934888],
    [1254027, 1254017, 47105, 47112, 993419, 1322123, 1190283, 1519499, 1058443, 1581451, 1386379, 1451147, 1125771, 1649291, 1779083, 1908875, 1715851, 1846155],
    [6209, 6216, 1319297, 1715073, 1188737, 1453953, 992897, 1519233, 1384577, 1780353, 1058177, 1123457, 1649793, 1845633, 1584513, 1910913],
    [1341453, 1341455, 53253, 53251, 1015053, 1079565, 1208589, 1406221, 1143821, 1604365, 1470989, 1733389, 1668621, 1801741, 1276941, 1866253, 1539853, 1931021],
    [61637, 61635, 1077519, 1406735, 1146383, 1276431, 1601551, 1670927, 1473807, 1733647, 1012495, 1800975, 1536527, 1930767, 1209615, 1865999],
    [1807651, 1807658, 12801, 12806, 1087267, 1219875, 1415203, 1871907, 1152035, 1350435, 1612835, 1938211, 1020451, 1285667, 1546531, 1679139, 1481251, 1742371],
    [41713, 41718, 1020970, 1284650, 1087786, 1547050, 1151786, 1611306, 1216554, 1678378, 1349418, 1416490, 1478954, 1873962, 1744682, 1937962],
    [1520781, 1520783, 55303, 55296, 997005, 1061517, 1194637, 1392269, 1130381, 1259405, 1456525, 1718413, 1654157, 1847693, 1323917, 1585293, 1783181, 1916045],
    [63511, 63504, 1062799, 1388943, 996751, 1785231, 1192847, 1457039, 1128591, 1260687, 1326735, 1716879, 1586831, 1653135, 1851279, 1912975],
    [1457669, 1457671, 20487, 20480, 996613, 1650949, 1063429, 1586181, 1257989, 1914373, 1130245, 1522437, 1326341, 1718533, 1193733, 1784837, 1390597, 1848069],
    [28727, 28720, 996359, 1260295, 1195015, 1585159, 1064199, 1716487, 1323527, 1914887, 1652487, 1851143, 1128967, 1389831, 1521927, 1783303],
    [1303341, 1303343, 53766, 53761, 1174317, 1436205, 1040941, 1240621, 1107501, 1369901, 1502509, 1764397, 1631277, 1959981, 1564717, 1827117, 1698093, 1893677],
    [62118, 62113, 1173295, 1368367, 1042991, 1437231, 1108015, 1240111, 1500207, 1764655, 1567535, 1632559, 1697327, 1827375, 1892399, 1961775],
    [1953165, 1953167, 55304, 55311, 1231757, 1557901, 1034125, 1493133, 1360525, 1819789, 1166989, 1296013, 1622413, 1755533, 1098637, 1429389, 1690765, 1884301],
    [63704, 63711, 1100431, 1428623, 1624975, 1688719, 1164687, 1757071, 1034383, 1294735, 1360783, 1558927, 1232527, 1492623, 1818767, 1884815],
    [1301517, 1301519, 53252, 53254, 1366029, 1955597, 1039629, 1104141, 1233165, 1628941, 1757965, 1826317, 1564429, 1693197, 1168397, 1495565, 1430797, 1890829],
    [61604, 61606, 1169423, 1429775, 1233679, 1826063, 1561615, 1627663, 1037583, 1367567, 1693967, 1953807, 1757711, 1892111, 1103631, 1497871],
    [1730338, 1730336, 8713, 8709, 1011234, 1271330, 1075234, 1205282, 1141282, 1600290, 1401378, 1860386, 1335330, 1470242, 1535266, 1795362, 1665314, 1925410],
    [697, 693, 1009440, 1271584, 1206048, 1599264, 1140512, 1533728, 1337120, 1926944, 1468192, 1861408, 1074976, 1664800, 1402656, 1795872],
    [1469448, 1469444, 32777, 32773, 1009672, 1273352, 1141512, 1336584, 1205768, 1794568, 1073928, 1404168, 1532936, 1925384, 1664776, 1861896, 1601288, 1731080],
    [16553, 16549, 1011204, 1073668, 1140228, 1206532, 1273092, 1402116, 1335556, 1598468, 1796868, 1925892, 1533956, 1732356, 1662980, 1861380],
    [1158184, 1158180, 33283, 33281, 1352232, 1485608, 1220904, 1811752, 1549096, 1943080, 1027880, 1288488, 1090600, 1419816, 1679400, 1879592, 1615912, 1748264],
    [17011, 17009, 1484324, 1548836, 1091620, 1421092, 1221412, 1617444, 1746212, 1879332, 1025060, 1287972, 1354532, 1681956, 1810724, 1943844],
    [1530949, 1530951, 21514, 21511, 1004101, 1400645, 1072453, 1464645, 1136709, 1594181, 1333829, 1792837, 1200197, 1728069, 1267013, 1660485, 1856581, 1921349],
    [29722, 29719, 1138503, 1269319, 1071175, 1333063, 1003847, 1396807, 1202503, 1790791, 1465159, 1725511, 1594695, 1924423, 1659463, 1858119],
    [1892747, 1892737, 47110, 47105, 1109131, 1633163, 1173387, 1502859, 1566091, 1830795, 1695883, 1762443, 1041035, 1369739, 1237899, 1960587, 1304715, 1437067],
    [6246, 6241, 1044097, 1305217, 1370497, 1958017, 1174657, 1566337, 1109377, 1435777, 1239937, 1501057, 1631617, 1696897, 1762177, 1827457],
    [1447691, 1447681, 45070, 45058, 1249547, 1318667, 989963, 1053963, 1514507, 1577483, 1186315, 1644811, 1121803, 1711371, 1381387, 1841163, 1775115, 1905419],
    [4350, 4338, 1056001, 1317121, 1121281, 1708801, 1251841, 1578241, 990721, 1186561, 1512961, 1774081, 1382401, 1643521, 1839361, 1904641],
    [1621793, 1621803, 4608, 4617, 1095457, 1490209, 1029153, 1224993, 1160737, 1751329, 1290273, 1555489, 1687073, 1816609, 1356577, 1421857, 1882913, 1948193],
    [45696, 45705, 1159979, 1949227, 1226539, 1552683, 1029675, 1356331, 1293355, 1684523, 1423659, 1489451, 1095723, 1817387, 1749035, 1881387],
    [1663367, 1663365, 30733, 30734, 1535879, 1928839, 1076103, 1336455, 1206919, 1794183, 1008263, 1468551, 1141895, 1273223, 1401735, 1862023, 1599111, 1730439],
    [22621, 22622, 1142661, 1926789, 1206149, 1730949, 1403013, 1470085, 1009029, 1860485, 1075845, 1338757, 1270405, 1598597, 1534853, 1797253],
    [1772929, 1772939, 6147, 6155, 983425, 1443969, 1115009, 1509761, 1378177, 1838721, 1049217, 1312385, 1180801, 1641345, 1246593, 1707137, 1575553, 1904513],
    [47283, 47291, 983179, 1311883, 1115531, 1705611, 1052299, 1445003, 1247883, 1835915, 1180043, 1509259, 1575307, 1639051, 1380235, 1902731],
    [1601608, 1601604, 33796, 33804, 1080392, 1210696, 1669192, 1865288, 1143880, 1405512, 1013576, 1274184, 1538888, 1733960, 1471304, 1801544, 1342024, 1932872],
    [17428, 17436, 1078852, 1405252, 1014340, 1276228, 1143364, 1211716, 1472580, 1539140, 1340740, 1668164, 1735492, 1864516, 1802052, 1931076],
    [1774088, 1774084, 32778, 32777, 1121032, 1252872, 1383688, 1841416, 1512456, 1904904, 1053448, 1644296, 1316104, 1448968, 989192, 1185288, 1580808, 1710600],
    [16442, 16441, 1122052, 1447172, 1055492, 1644804, 1250308, 1383428, 988932, 1842692, 1183748, 1709572, 1511684, 1580292, 1316868, 1907204],
    [1374248, 1374244, 33285, 33291, 1503528, 1834792, 1045800, 1243944, 1571112, 1965096, 1177128, 1634856, 1307432, 1767208, 1113640, 1437736, 1702440, 1897512],
    [17125, 17131, 1046308, 1112868, 1702180, 1900068, 1241124, 1766948, 1440804, 1637668, 1504548, 1569060, 1179428, 1307684, 1831460, 1964580],
    [1941135, 1941133, 63499, 63492, 1282703, 1677199, 1022863, 1417103, 1087887, 1546895, 1152655, 1347727, 1219983, 1807247, 1480079, 1744015, 1611919, 1872271],
    [55515, 55508, 1218701, 1610381, 1154445, 1416333, 1021069, 1872781, 1085581, 1743501, 1283469, 1347981, 1481613, 1545869, 1679245, 1808269],
    [1080641, 1080651, 5125, 5123, 1211201, 1472321, 1145921, 1733441, 1341761, 1407041, 1602881, 1864001, 1668161, 1798721, 1015361, 1537601, 1276481, 1929281],
    [46197, 46195, 1604171, 1667403, 1012555, 1341259, 1208907, 1537099, 1144395, 1474379, 1408075, 1932107, 1276235, 1801803, 1733963, 1863755],
    [1830912, 1830914, 5, 11, 1306624, 1765376, 1175552, 1568768, 1503232, 1896448, 1044480, 1241088, 1110016, 1437696, 1372160, 1961984, 1634304, 1699840],
    [8341, 8347, 1179394, 1570818, 1113346, 1373442, 1047298, 1307394, 1241346, 1439490, 1637890, 1765890, 1505794, 1897986, 1702914, 1963010],
    [1620481, 1620491, 4096, 4105, 1159937, 1423105, 1028353, 1883649, 1488897, 1554689, 1225729, 1817857, 1291521, 1949441, 1094145, 1686273, 1357313, 1752065],
    [45184, 45193, 1028875, 1096971, 1225227, 1357579, 1292555, 1490699, 1160715, 1683723, 1750283, 1880075, 1424395, 1948427, 1553419, 1818123]]
TL1 = [1, 2, 4, 8]          # H = <T_l1(t) : t in TL1, T_a1(t) : t in TA1>
TA1 = [1, 6]


def field_tables():
    digits = [[(x >> i) & 1 for i in range(4)] for x in range(16)]
    def mul(u, v):
        cs = [0] * 7
        for i, a in enumerate(digits[u]):
            for j, b in enumerate(digits[v]):
                cs[i + j] ^= a & b
        for i in range(6, 3, -1):           # t^4 = t + 1
            if cs[i]:
                cs[i] = 0; cs[i - 4] ^= 1; cs[i - 3] ^= 1
        return sum(c << i for i, c in enumerate(cs[:4]))
    mult = np.array([[mul(u, v) for v in range(16)] for u in range(16)], dtype=np.int64)
    inv = np.array([0] + [list(mult[u]).index(1) for u in range(1, 16)], dtype=np.int64)
    return mult, inv


MUL, INV = field_tables()
KEEP_A = [v for v in range(Q) if v not in DROP_A]
KEEP_K = [v for v in range(Q) if v not in DROP_K]
assert len(KEEP_A) == len(KEEP_K)
RANK_A = -np.ones(Q, dtype=np.int64); RANK_A[KEEP_A] = np.arange(len(KEEP_A))
RANK_K = -np.ones(Q, dtype=np.int64); RANK_K[KEEP_K] = np.arange(len(KEEP_K))
NP = len(KEEP_A) * Q**4
NL = len(KEEP_K) * Q**4
N0 = NP + NL
DEG = len(KEEP_K) + 2


def M(*xs):
    r = xs[0]
    for v in xs[1:]: r = MUL[r, v]
    return r


def pcoords():
    i = np.arange(NP, dtype=np.int64)
    return [np.array(KEEP_A)[i >> 16], (i >> 12) & 15, (i >> 8) & 15, (i >> 4) & 15, i & 15]


def lcoords():
    i = np.arange(NL, dtype=np.int64)
    return [np.array(KEEP_K)[i >> 16], (i >> 12) & 15, (i >> 8) & 15, (i >> 4) & 15, i & 15]


def pid(c):
    return (((RANK_A[c[0]] * Q + c[1]) * Q + c[2]) * Q + c[3]) * Q + c[4]


def lid(c):
    return NP + (((RANK_K[c[0]] * Q + c[1]) * Q + c[2]) * Q + c[3]) * Q + c[4]


def line_through(a, l, a1, l1, x, k):
    # characteristic 2: signs drop, 3 = 1, 2 = 0
    b = x ^ M(k, a)
    b1 = a1 ^ M(k, a, a)
    y = l ^ M(k, a, a, a) ^ M(a, a, b) ^ M(a, b1)
    k1 = l1 ^ M(k, l) ^ M(k, k, a, a, a) ^ M(a, b, b) ^ M(k, a, a, b) ^ M(a1, x)
    return [k, b, k1, b1, y]


def parallel_offsets(cyc):
    E = {frozenset((cyc[i], cyc[(i + 1) % 16])) for i in range(16)}
    return {o for o in range(16) if any(frozenset((u ^ o, v ^ o)) in E for u, v in map(tuple, E))}


def base_adjacency():
    """(N0, DEG) int32: incidences (points: by rank of the slope k; lines: by rank of a), then class next, class previous"""
    assert sorted(SIG0) == list(range(16)) and W0 not in parallel_offsets(SIG0), "a = 0 rule"
    d0 = DEG - 2
    adj = np.full((N0, DEG), -1, dtype=np.int32)
    p = np.arange(NP, dtype=np.int64)
    a, l, a1, l1, x = pcoords()
    for j, k in enumerate(KEEP_K):
        L = lid(line_through(a, l, a1, l1, x, np.full(NP, k, dtype=np.int64)))
        adj[p, j] = L
        adj[L, RANK_A[a]] = p
    assert (adj[:, :d0] >= 0).all()
    sig = np.array(SIGMA); pos = np.zeros(16, dtype=np.int64); pos[sig] = np.arange(16)
    sig0 = np.array(SIG0); pos0 = np.zeros(16, dtype=np.int64); pos0[sig0] = np.arange(16)
    tau = np.array(TAU); tpos = np.zeros(16, dtype=np.int64); tpos[tau] = np.arange(16)
    nxt = np.zeros(NP, dtype=np.int64); prv = np.zeros(NP, dtype=np.int64)
    nz = a != 0
    an = a[nz]; ai = INV[an]; ai2 = MUL[ai, ai]
    f = MUL[l[nz], ai2] ^ MUL[a1[nz], ai]
    i = pos[MUL[MUL[an, an], x[nz] ^ f]]
    nxt[nz] = MUL[ai2, sig[(i + 1) % 16]] ^ f
    prv[nz] = MUL[ai2, sig[(i - 1) % 16]] ^ f
    z = ~nz
    c = (tpos[l[z]] % 2) * W0
    i0 = pos0[x[z] ^ c]
    nxt[z] = sig0[(i0 + 1) % 16] ^ c
    prv[z] = sig0[(i0 - 1) % 16] ^ c
    adj[p, d0] = p - x + nxt
    adj[p, d0 + 1] = p - x + prv
    w = NP + np.arange(NL, dtype=np.int64)
    y = w & 15                                   # NP is a multiple of 16
    adj[w, d0] = w - y + tau[(tpos[y] + 1) % 16]
    adj[w, d0 + 1] = w - y + tau[(tpos[y] - 1) % 16]
    return adj


def generators():
    out = []
    a, l, a1, l1, x = pcoords()
    k, b, k1, b1, y = lcoords()
    for t in TL1:
        # T_l1(t): l1 + t ; k1 + t
        out.append(np.concatenate([pid([a, l, a1, l1 ^ t, x]), lid([k, b, k1 ^ t, b1, y])]).astype(np.int32))
    for t in TA1:
        # T_a1(t): (a, l + 3at, a1 + t, l1, x) ; [k, b, k1 + 3tb, b1 + t, y]   (char 2)
        out.append(np.concatenate([pid([a, l ^ M(a, t), a1 ^ t, l1, x]), lid([k, b, k1 ^ M(t, b), b1 ^ t, y])]).astype(np.int32))
    return out


def main():
    adj = base_adjacency()
    gens = generators()
    dele = np.zeros(N0, dtype=bool)
    hp = DEG // 2
    tri = []                                     # (deleted vertex, u, v): u and v lose the edge to it and are joined
    for x0, pr in zip(REPS, PAIRS):
        orbit = {x0: np.array(pr, dtype=np.int64)}
        todo = [x0]
        while todo:
            y0 = todo.pop()
            for g in gens:
                z0 = int(g[y0])
                if z0 not in orbit:
                    orbit[z0] = g[orbit[y0]]
                    todo.append(z0)
        assert len(orbit) == 2 ** (len(TL1) + len(TA1))
        for y0, pp in orbit.items():
            assert not dele[y0] and len(pp) in (DEG, DEG - 2)   # DEG - 2: a whole class deleted, the point pairs its lines only
            dele[y0] = True
            tri.append(np.column_stack([np.full(len(pp) // 2, y0), pp[0::2], pp[1::2]]))
    tri = np.concatenate(tri)
    for col_u, col_v in ((1, 2), (2, 1)):
        u = tri[:, col_u]; v = tri[:, col_v]; d = tri[:, 0]
        hit = adj[u] == d[:, None]
        assert (hit.sum(1) == 1).all(), "pair vertex not adjacent to the deleted vertex"
        adj[u, hit.argmax(1)] = v
    keep = np.nonzero(~dele)[0]
    new = -np.ones(N0, dtype=np.int64); new[keep] = np.arange(len(keep))
    A = np.empty((len(keep), DEG), dtype=np.int32)
    for s in range(0, len(keep), 1 << 19):
        A[s:s + (1 << 19)] = new[adj[keep[s:s + (1 << 19)]]]
    del adj
    assert (A >= 0).all()
    n = len(keep)
    src = np.repeat(np.arange(n, dtype=np.int32), DEG); dst = A.ravel()
    m = src < dst
    keys = dst[m].astype(np.int64) * n + src[m]
    keys.sort()
    assert len(keys) * 2 == DEG * n
    del A, src, dst, m
    out = sys.stdout.buffer
    encode_sparse6(keys, n, out)
    del keys
    for g in gens:
        gi = new[g[keep]]
        assert (gi >= 0).all()
        out.write((" ".join(map(str, gi.tolist())) + "\n").encode("ascii"))
    out.flush()




def main_edges():
    """general form: delete the H-orbits of REPS; add the H-orbits of every listed edge (PAIRS[i] = a1 b1 a2 b2 ...); check that every
    survivor has degree DEG, no loop, no multiple edge; print sparse6 + generators"""
    adj = base_adjacency()
    gens = generators()
    dele = np.zeros(N0, dtype=bool)
    order = 1
    for x0 in REPS:
        orb = {int(x0)}; todo = [int(x0)]
        while todo:
            y0 = todo.pop()
            for g in gens:
                z0 = int(g[y0])
                if z0 not in orb: orb.add(z0); todo.append(z0)
        order = max(order, len(orb))
        for y0 in orb:
            assert not dele[y0]
            dele[y0] = True
    nk = set()
    for pr in PAIRS:
        for i in range(0, len(pr), 2):
            e0 = (min(pr[i], pr[i + 1]), max(pr[i], pr[i + 1]))
            if e0 in nk: continue
            orb = {e0}; todo = [e0]
            while todo:
                a, b = todo.pop()
                for g in gens:
                    e = (min(int(g[a]), int(g[b])), max(int(g[a]), int(g[b])))
                    if e not in orb: orb.add(e); todo.append(e)
            nk |= orb
    ne = np.array(sorted(nk), dtype=np.int64).reshape(-1, 2)
    assert (ne[:, 0] != ne[:, 1]).all() and not dele[ne].any(), "new edge with a deleted end or a loop"
    keep = np.nonzero(~dele)[0]
    new = -np.ones(N0, dtype=np.int64); new[keep] = np.arange(len(keep))
    n = len(keep)
    parts = []
    step = 1 << 19
    for s in range(0, N0, step):                   # surviving old edges, keys hi * n + lo in new ids
        blk = adj[s:s + step].astype(np.int64)
        src = np.arange(s, s + len(blk), dtype=np.int64)[:, None]
        m = (src < blk) & ~dele[np.broadcast_to(src, blk.shape)] & ~dele[blk]
        parts.append(new[blk[m]] * n + new[np.broadcast_to(src, blk.shape)[m]])
    del adj
    hi = new[ne[:, 1]]; lo = new[ne[:, 0]]
    parts.append(np.maximum(hi, lo) * n + np.minimum(hi, lo))
    keys = np.concatenate(parts)
    del parts
    keys.sort()
    assert (keys[1:] != keys[:-1]).all(), "multiple edge"
    deg = np.bincount(keys // n, minlength=n) + np.bincount(keys % n, minlength=n)
    assert (deg == DEG).all(), "not regular"
    out = sys.stdout.buffer
    encode_sparse6(keys, n, out)
    del keys
    for g in gens:
        gi = new[g[keep]]
        assert (gi >= 0).all()
        out.write((" ".join(map(str, gi.tolist())) + "\n").encode("ascii"))
    out.flush()


def encode_sparse6(keys, n, out):
    """keys = hi * n + lo, sorted"""
    width = max(1, (n - 1).bit_length())
    buf = bytearray(b":")
    if n < 63:
        buf.append(63 + n)
    elif n < 258048:
        buf.append(126); buf.extend(63 + ((n >> s) & 63) for s in (12, 6, 0))
    else:
        buf.extend((126, 126)); buf.extend(63 + ((n >> s) & 63) for s in (30, 24, 18, 12, 6, 0))
    acc = size = last = 0
    top = 1 << width
    for start in range(0, len(keys), 1 << 20):
        chunk = keys[start:start + (1 << 20)]
        for v, u in zip((chunk // n).tolist(), (chunk % n).tolist()):
            if v > last + 1:
                acc = (acc << (width + 1)) | top | v
                size += width + 1
                last = v
            acc = (acc << (width + 1)) | ((top if v > last else 0) | u)
            size += width + 1
            last = v
            while size >= 6:
                size -= 6
                buf.append(63 + (acc >> size))
                acc &= (1 << size) - 1
        out.write(buf)
        buf = bytearray()
    if size:
        pad = 6 - size
        buf.append(63 + (acc << pad) + (1 << pad) - 1)
    buf.append(10)
    out.write(buf)


if __name__ == "__main__":
    if EDGE_LIST:
        main_edges(); sys.exit(0)
    main()
