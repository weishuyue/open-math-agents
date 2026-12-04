import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1_H2_R1_H1_R1
import Mathlib

section
namespace GoldbachMomentProducts
open Finset
def scale : ℕ := 10^6
structure LowerRoots (p : ℕ) where
  sq : ℚ
  r38 : ℚ
  r50 : ℚ
  sq_gt : 1 < sq
  sq_le : sq ^ 2 ≤ p
  r38_pos : 0 < r38
  r38_le : r38 ^ 38 ≤ p
  r50_pos : 0 < r50
  r50_le : r50 ^ 50 ≤ p

private def lowerAt {k p : ℕ} (h : k ≤ p) (x y z : ℚ)
    (xs : 1 < x) (xb : x^2 ≤ k) (ys : 0 < y) (yb : y^38 ≤ k)
    (zs : 0 < z) (zb : z^50 ≤ k) : LowerRoots p :=
  ⟨x, y, z, xs, xb.trans (by exact_mod_cast h), ys, yb.trans (by exact_mod_cast h),
    zs, zb.trans (by exact_mod_cast h)⟩
private def rootAt2 {p : ℕ} (h : 2 ≤ p) : LowerRoots p :=
  lowerAt h (141421/100000:ℚ) (1273/1250:ℚ) (20279/20000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt3 {p : ℕ} (h : 3 ≤ p) : LowerRoots p :=
  lowerAt h (34641/20000:ℚ) (102933/100000:ℚ) (102221/100000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt5 {p : ℕ} (h : 5 ≤ p) : LowerRoots p :=
  lowerAt h (111803/50000:ℚ) (52163/50000:ℚ) (103271/100000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt7 {p : ℕ} (h : 7 ≤ p) : LowerRoots p :=
  lowerAt h (10583/4000:ℚ) (52627/50000:ℚ) (3249/3125:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt11 {p : ℕ} (h : 11 ≤ p) : LowerRoots p :=
  lowerAt h (165831/50000:ℚ) (106513/100000:ℚ) (6557/6250:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt13 {p : ℕ} (h : 13 ≤ p) : LowerRoots p :=
  lowerAt h (72111/20000:ℚ) (53491/50000:ℚ) (105263/100000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt17 {p : ℕ} (h : 17 ≤ p) : LowerRoots p :=
  lowerAt h (41231/10000:ℚ) (5387/5000:ℚ) (10583/10000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt19 {p : ℕ} (h : 19 ≤ p) : LowerRoots p :=
  lowerAt h (435889/100000:ℚ) (13507/12500:ℚ) (21213/20000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt23 {p : ℕ} (h : 23 ≤ p) : LowerRoots p :=
  lowerAt h (479583/100000:ℚ) (108601/100000:ℚ) (106471/100000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt29 {p : ℕ} (h : 29 ≤ p) : LowerRoots p :=
  lowerAt h (134629/25000:ℚ) (21853/20000:ℚ) (53483/50000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt31 {p : ℕ} (h : 31 ≤ p) : LowerRoots p :=
  lowerAt h (69597/12500:ℚ) (109457/100000:ℚ) (107109/100000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt37 {p : ℕ} (h : 37 ≤ p) : LowerRoots p :=
  lowerAt h (152069/25000:ℚ) (6873/6250:ℚ) (107489/100000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt41 {p : ℕ} (h : 41 ≤ p) : LowerRoots p :=
  lowerAt h (80039/12500:ℚ) (55133/50000:ℚ) (107709/100000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt43 {p : ℕ} (h : 43 ≤ p) : LowerRoots p :=
  lowerAt h (655743/100000:ℚ) (27601/25000:ℚ) (26953/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt47 {p : ℕ} (h : 47 ≤ p) : LowerRoots p :=
  lowerAt h (137113/20000:ℚ) (110663/100000:ℚ) (27001/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt53 {p : ℕ} (h : 53 ≤ p) : LowerRoots p :=
  lowerAt h (72801/10000:ℚ) (111013/100000:ℚ) (13533/12500:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt59 {p : ℕ} (h : 59 ≤ p) : LowerRoots p :=
  lowerAt h (384057/50000:ℚ) (111327/100000:ℚ) (6781/6250:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt61 {p : ℕ} (h : 61 ≤ p) : LowerRoots p :=
  lowerAt h (24407/3125:ℚ) (3482/3125:ℚ) (108569/100000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt67 {p : ℕ} (h : 67 ≤ p) : LowerRoots p :=
  lowerAt h (163707/20000:ℚ) (1117/1000:ℚ) (108773/100000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt71 {p : ℕ} (h : 71 ≤ p) : LowerRoots p :=
  lowerAt h (421307/50000:ℚ) (11187/10000:ℚ) (108899/100000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt73 {p : ℕ} (h : 73 ≤ p) : LowerRoots p :=
  lowerAt h (1068/125:ℚ) (6997/6250:ℚ) (108959/100000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt79 {p : ℕ} (h : 79 ≤ p) : LowerRoots p :=
  lowerAt h (888819/100000:ℚ) (22437/20000:ℚ) (27283/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt83 {p : ℕ} (h : 83 ≤ p) : LowerRoots p :=
  lowerAt h (911043/100000:ℚ) (112331/100000:ℚ) (109239/100000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt89 {p : ℕ} (h : 89 ≤ p) : LowerRoots p :=
  lowerAt h (471699/50000:ℚ) (56269/50000:ℚ) (6837/6250:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt97 {p : ℕ} (h : 97 ≤ p) : LowerRoots p :=
  lowerAt h (196977/20000:ℚ) (112793/100000:ℚ) (109581/100000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt101 {p : ℕ} (h : 101 ≤ p) : LowerRoots p :=
  lowerAt h (1004987/100000:ℚ) (112913/100000:ℚ) (109669/100000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt103 {p : ℕ} (h : 103 ≤ p) : LowerRoots p :=
  lowerAt h (1014889/100000:ℚ) (112971/100000:ℚ) (6857/6250:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt107 {p : ℕ} (h : 107 ≤ p) : LowerRoots p :=
  lowerAt h (129301/12500:ℚ) (28271/25000:ℚ) (27449/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt109 {p : ℕ} (h : 109 ≤ p) : LowerRoots p :=
  lowerAt h (104403/10000:ℚ) (5657/5000:ℚ) (27459/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt113 {p : ℕ} (h : 113 ≤ p) : LowerRoots p :=
  lowerAt h (531507/50000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt117 {p : ℕ} (h : 117 ≤ p) : LowerRoots p :=
  lowerAt h (216333/20000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt129 {p : ℕ} (h : 129 ≤ p) : LowerRoots p :=
  lowerAt h (1135781/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt141 {p : ℕ} (h : 141 ≤ p) : LowerRoots p :=
  lowerAt h (593717/50000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt153 {p : ℕ} (h : 153 ≤ p) : LowerRoots p :=
  lowerAt h (1236931/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt165 {p : ℕ} (h : 165 ≤ p) : LowerRoots p :=
  lowerAt h (1284523/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt177 {p : ℕ} (h : 177 ≤ p) : LowerRoots p :=
  lowerAt h (1330413/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt189 {p : ℕ} (h : 189 ≤ p) : LowerRoots p :=
  lowerAt h (343693/25000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt201 {p : ℕ} (h : 201 ≤ p) : LowerRoots p :=
  lowerAt h (88609/6250:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt213 {p : ℕ} (h : 213 ≤ p) : LowerRoots p :=
  lowerAt h (1459451/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt225 {p : ℕ} (h : 225 ≤ p) : LowerRoots p :=
  lowerAt h (15/1:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt237 {p : ℕ} (h : 237 ≤ p) : LowerRoots p :=
  lowerAt h (38487/2500:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt249 {p : ℕ} (h : 249 ≤ p) : LowerRoots p :=
  lowerAt h (1577973/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt261 {p : ℕ} (h : 261 ≤ p) : LowerRoots p :=
  lowerAt h (1615549/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt273 {p : ℕ} (h : 273 ≤ p) : LowerRoots p :=
  lowerAt h (1652271/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt285 {p : ℕ} (h : 285 ≤ p) : LowerRoots p :=
  lowerAt h (844097/50000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt297 {p : ℕ} (h : 297 ≤ p) : LowerRoots p :=
  lowerAt h (215421/12500:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt309 {p : ℕ} (h : 309 ≤ p) : LowerRoots p :=
  lowerAt h (1757839/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt321 {p : ℕ} (h : 321 ≤ p) : LowerRoots p :=
  lowerAt h (1791647/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt333 {p : ℕ} (h : 333 ≤ p) : LowerRoots p :=
  lowerAt h (456207/25000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt345 {p : ℕ} (h : 345 ≤ p) : LowerRoots p :=
  lowerAt h (1857417/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt357 {p : ℕ} (h : 357 ≤ p) : LowerRoots p :=
  lowerAt h (472361/25000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt369 {p : ℕ} (h : 369 ≤ p) : LowerRoots p :=
  lowerAt h (1920937/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt381 {p : ℕ} (h : 381 ≤ p) : LowerRoots p :=
  lowerAt h (975961/50000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt393 {p : ℕ} (h : 393 ≤ p) : LowerRoots p :=
  lowerAt h (991211/50000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt405 {p : ℕ} (h : 405 ≤ p) : LowerRoots p :=
  lowerAt h (2012461/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt417 {p : ℕ} (h : 417 ≤ p) : LowerRoots p :=
  lowerAt h (2042057/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt429 {p : ℕ} (h : 429 ≤ p) : LowerRoots p :=
  lowerAt h (2071231/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt441 {p : ℕ} (h : 441 ≤ p) : LowerRoots p :=
  lowerAt h (21/1:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt453 {p : ℕ} (h : 453 ≤ p) : LowerRoots p :=
  lowerAt h (2128379/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt465 {p : ℕ} (h : 465 ≤ p) : LowerRoots p :=
  lowerAt h (431277/20000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt477 {p : ℕ} (h : 477 ≤ p) : LowerRoots p :=
  lowerAt h (68251/3125:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt489 {p : ℕ} (h : 489 ≤ p) : LowerRoots p :=
  lowerAt h (1105667/50000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt501 {p : ℕ} (h : 501 ≤ p) : LowerRoots p :=
  lowerAt h (1119151/50000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt513 {p : ℕ} (h : 513 ≤ p) : LowerRoots p :=
  lowerAt h (45299/2000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt525 {p : ℕ} (h : 525 ≤ p) : LowerRoots p :=
  lowerAt h (2291287/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt537 {p : ℕ} (h : 537 ≤ p) : LowerRoots p :=
  lowerAt h (1158663/50000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt549 {p : ℕ} (h : 549 ≤ p) : LowerRoots p :=
  lowerAt h (1171537/50000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt561 {p : ℕ} (h : 561 ≤ p) : LowerRoots p :=
  lowerAt h (2368543/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt573 {p : ℕ} (h : 573 ≤ p) : LowerRoots p :=
  lowerAt h (2393741/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt585 {p : ℕ} (h : 585 ≤ p) : LowerRoots p :=
  lowerAt h (2418677/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt597 {p : ℕ} (h : 597 ≤ p) : LowerRoots p :=
  lowerAt h (1221679/50000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt609 {p : ℕ} (h : 609 ≤ p) : LowerRoots p :=
  lowerAt h (154237/6250:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt621 {p : ℕ} (h : 621 ≤ p) : LowerRoots p :=
  lowerAt h (2491987/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt633 {p : ℕ} (h : 633 ≤ p) : LowerRoots p :=
  lowerAt h (2515949/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt645 {p : ℕ} (h : 645 ≤ p) : LowerRoots p :=
  lowerAt h (507937/20000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt657 {p : ℕ} (h : 657 ≤ p) : LowerRoots p :=
  lowerAt h (2563201/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt669 {p : ℕ} (h : 669 ≤ p) : LowerRoots p :=
  lowerAt h (2586503/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt681 {p : ℕ} (h : 681 ≤ p) : LowerRoots p :=
  lowerAt h (2609597/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt693 {p : ℕ} (h : 693 ≤ p) : LowerRoots p :=
  lowerAt h (2632489/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt705 {p : ℕ} (h : 705 ≤ p) : LowerRoots p :=
  lowerAt h (2655183/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt717 {p : ℕ} (h : 717 ≤ p) : LowerRoots p :=
  lowerAt h (535537/20000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt729 {p : ℕ} (h : 729 ≤ p) : LowerRoots p :=
  lowerAt h (27/1:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt741 {p : ℕ} (h : 741 ≤ p) : LowerRoots p :=
  lowerAt h (2722131/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt753 {p : ℕ} (h : 753 ≤ p) : LowerRoots p :=
  lowerAt h (686021/25000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt765 {p : ℕ} (h : 765 ≤ p) : LowerRoots p :=
  lowerAt h (2765863/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt777 {p : ℕ} (h : 777 ≤ p) : LowerRoots p :=
  lowerAt h (2787471/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt789 {p : ℕ} (h : 789 ≤ p) : LowerRoots p :=
  lowerAt h (1404457/50000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt801 {p : ℕ} (h : 801 ≤ p) : LowerRoots p :=
  lowerAt h (1415097/50000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt813 {p : ℕ} (h : 813 ≤ p) : LowerRoots p :=
  lowerAt h (570263/20000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt825 {p : ℕ} (h : 825 ≤ p) : LowerRoots p :=
  lowerAt h (2872281/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt837 {p : ℕ} (h : 837 ≤ p) : LowerRoots p :=
  lowerAt h (578619/20000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt849 {p : ℕ} (h : 849 ≤ p) : LowerRoots p :=
  lowerAt h (18211/625:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt861 {p : ℕ} (h : 861 ≤ p) : LowerRoots p :=
  lowerAt h (73357/2500:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt873 {p : ℕ} (h : 873 ≤ p) : LowerRoots p :=
  lowerAt h (2954657/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt885 {p : ℕ} (h : 885 ≤ p) : LowerRoots p :=
  lowerAt h (1487447/50000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt897 {p : ℕ} (h : 897 ≤ p) : LowerRoots p :=
  lowerAt h (598999/20000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt909 {p : ℕ} (h : 909 ≤ p) : LowerRoots p :=
  lowerAt h (1507481/50000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt921 {p : ℕ} (h : 921 ≤ p) : LowerRoots p :=
  lowerAt h (1517399/50000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt933 {p : ℕ} (h : 933 ≤ p) : LowerRoots p :=
  lowerAt h (381813/12500:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt945 {p : ℕ} (h : 945 ≤ p) : LowerRoots p :=
  lowerAt h (614817/20000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt957 {p : ℕ} (h : 957 ≤ p) : LowerRoots p :=
  lowerAt h (3093541/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt969 {p : ℕ} (h : 969 ≤ p) : LowerRoots p :=
  lowerAt h (778219/25000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt981 {p : ℕ} (h : 981 ≤ p) : LowerRoots p :=
  lowerAt h (3132091/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt993 {p : ℕ} (h : 993 ≤ p) : LowerRoots p :=
  lowerAt h (315119/10000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt1005 {p : ℕ} (h : 1005 ≤ p) : LowerRoots p :=
  lowerAt h (3170173/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def rootAt1017 {p : ℕ} (h : 1017 ≤ p) : LowerRoots p :=
  lowerAt h (3189043/100000:ℚ) (113247/100000:ℚ) (27479/25000:ℚ)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def lowerRoots (p : ℕ) (hp : 2 ≤ p) : LowerRoots p :=
  if h393 : 393 ≤ p then
    if h705 : 705 ≤ p then
      if h861 : 861 ≤ p then
        if h945 : 945 ≤ p then
          if h981 : 981 ≤ p then
            if h1005 : 1005 ≤ p then
              if h1017 : 1017 ≤ p then
                rootAt1017 h1017
              else
                rootAt1005 h1005
            else
              if h993 : 993 ≤ p then
                rootAt993 h993
              else
                rootAt981 h981
          else
            if h957 : 957 ≤ p then
              if h969 : 969 ≤ p then
                rootAt969 h969
              else
                rootAt957 h957
            else
              rootAt945 h945
        else
          if h897 : 897 ≤ p then
            if h921 : 921 ≤ p then
              if h933 : 933 ≤ p then
                rootAt933 h933
              else
                rootAt921 h921
            else
              if h909 : 909 ≤ p then
                rootAt909 h909
              else
                rootAt897 h897
          else
            if h873 : 873 ≤ p then
              if h885 : 885 ≤ p then
                rootAt885 h885
              else
                rootAt873 h873
            else
              rootAt861 h861
      else
        if h777 : 777 ≤ p then
          if h813 : 813 ≤ p then
            if h837 : 837 ≤ p then
              if h849 : 849 ≤ p then
                rootAt849 h849
              else
                rootAt837 h837
            else
              if h825 : 825 ≤ p then
                rootAt825 h825
              else
                rootAt813 h813
          else
            if h789 : 789 ≤ p then
              if h801 : 801 ≤ p then
                rootAt801 h801
              else
                rootAt789 h789
            else
              rootAt777 h777
        else
          if h741 : 741 ≤ p then
            if h753 : 753 ≤ p then
              if h765 : 765 ≤ p then
                rootAt765 h765
              else
                rootAt753 h753
            else
              rootAt741 h741
          else
            if h717 : 717 ≤ p then
              if h729 : 729 ≤ p then
                rootAt729 h729
              else
                rootAt717 h717
            else
              rootAt705 h705
    else
      if h549 : 549 ≤ p then
        if h621 : 621 ≤ p then
          if h657 : 657 ≤ p then
            if h681 : 681 ≤ p then
              if h693 : 693 ≤ p then
                rootAt693 h693
              else
                rootAt681 h681
            else
              if h669 : 669 ≤ p then
                rootAt669 h669
              else
                rootAt657 h657
          else
            if h633 : 633 ≤ p then
              if h645 : 645 ≤ p then
                rootAt645 h645
              else
                rootAt633 h633
            else
              rootAt621 h621
        else
          if h585 : 585 ≤ p then
            if h597 : 597 ≤ p then
              if h609 : 609 ≤ p then
                rootAt609 h609
              else
                rootAt597 h597
            else
              rootAt585 h585
          else
            if h561 : 561 ≤ p then
              if h573 : 573 ≤ p then
                rootAt573 h573
              else
                rootAt561 h561
            else
              rootAt549 h549
      else
        if h465 : 465 ≤ p then
          if h501 : 501 ≤ p then
            if h525 : 525 ≤ p then
              if h537 : 537 ≤ p then
                rootAt537 h537
              else
                rootAt525 h525
            else
              if h513 : 513 ≤ p then
                rootAt513 h513
              else
                rootAt501 h501
          else
            if h477 : 477 ≤ p then
              if h489 : 489 ≤ p then
                rootAt489 h489
              else
                rootAt477 h477
            else
              rootAt465 h465
        else
          if h429 : 429 ≤ p then
            if h441 : 441 ≤ p then
              if h453 : 453 ≤ p then
                rootAt453 h453
              else
                rootAt441 h441
            else
              rootAt429 h429
          else
            if h405 : 405 ≤ p then
              if h417 : 417 ≤ p then
                rootAt417 h417
              else
                rootAt405 h405
            else
              rootAt393 h393
  else
    if h103 : 103 ≤ p then
      if h225 : 225 ≤ p then
        if h309 : 309 ≤ p then
          if h345 : 345 ≤ p then
            if h369 : 369 ≤ p then
              if h381 : 381 ≤ p then
                rootAt381 h381
              else
                rootAt369 h369
            else
              if h357 : 357 ≤ p then
                rootAt357 h357
              else
                rootAt345 h345
          else
            if h321 : 321 ≤ p then
              if h333 : 333 ≤ p then
                rootAt333 h333
              else
                rootAt321 h321
            else
              rootAt309 h309
        else
          if h261 : 261 ≤ p then
            if h285 : 285 ≤ p then
              if h297 : 297 ≤ p then
                rootAt297 h297
              else
                rootAt285 h285
            else
              if h273 : 273 ≤ p then
                rootAt273 h273
              else
                rootAt261 h261
          else
            if h237 : 237 ≤ p then
              if h249 : 249 ≤ p then
                rootAt249 h249
              else
                rootAt237 h237
            else
              rootAt225 h225
      else
        if h141 : 141 ≤ p then
          if h177 : 177 ≤ p then
            if h201 : 201 ≤ p then
              if h213 : 213 ≤ p then
                rootAt213 h213
              else
                rootAt201 h201
            else
              if h189 : 189 ≤ p then
                rootAt189 h189
              else
                rootAt177 h177
          else
            if h153 : 153 ≤ p then
              if h165 : 165 ≤ p then
                rootAt165 h165
              else
                rootAt153 h153
            else
              rootAt141 h141
        else
          if h113 : 113 ≤ p then
            if h117 : 117 ≤ p then
              if h129 : 129 ≤ p then
                rootAt129 h129
              else
                rootAt117 h117
            else
              rootAt113 h113
          else
            if h107 : 107 ≤ p then
              if h109 : 109 ≤ p then
                rootAt109 h109
              else
                rootAt107 h107
            else
              rootAt103 h103
    else
      if h43 : 43 ≤ p then
        if h71 : 71 ≤ p then
          if h83 : 83 ≤ p then
            if h97 : 97 ≤ p then
              if h101 : 101 ≤ p then
                rootAt101 h101
              else
                rootAt97 h97
            else
              if h89 : 89 ≤ p then
                rootAt89 h89
              else
                rootAt83 h83
          else
            if h73 : 73 ≤ p then
              if h79 : 79 ≤ p then
                rootAt79 h79
              else
                rootAt73 h73
            else
              rootAt71 h71
        else
          if h59 : 59 ≤ p then
            if h61 : 61 ≤ p then
              if h67 : 67 ≤ p then
                rootAt67 h67
              else
                rootAt61 h61
            else
              rootAt59 h59
          else
            if h47 : 47 ≤ p then
              if h53 : 53 ≤ p then
                rootAt53 h53
              else
                rootAt47 h47
            else
              rootAt43 h43
      else
        if h17 : 17 ≤ p then
          if h29 : 29 ≤ p then
            if h37 : 37 ≤ p then
              if h41 : 41 ≤ p then
                rootAt41 h41
              else
                rootAt37 h37
            else
              if h31 : 31 ≤ p then
                rootAt31 h31
              else
                rootAt29 h29
          else
            if h19 : 19 ≤ p then
              if h23 : 23 ≤ p then
                rootAt23 h23
              else
                rootAt19 h19
            else
              rootAt17 h17
        else
          if h7 : 7 ≤ p then
            if h11 : 11 ≤ p then
              if h13 : 13 ≤ p then
                rootAt13 h13
              else
                rootAt11 h11
            else
              rootAt7 h7
          else
            if h3 : 3 ≤ p then
              if h5 : 5 ≤ p then
                rootAt5 h5
              else
                rootAt3 h3
            else
              rootAt2 hp
def root2 (p : ℕ) : ℚ := if hp : 2 ≤ p then (lowerRoots p hp).sq else 1
def root38 (p : ℕ) : ℚ := if hp : 2 ≤ p then (lowerRoots p hp).r38 else 1
def absent (p : ℕ) : ℚ :=
  (1 + 1/(((p:ℚ)-1)*(root2 p-1))) / (1-1/((p:ℚ)-1)^2)
def present (p : ℕ) : ℚ := (1+1/root2 p)/root38 p
def ratio (p : ℕ) : ℚ := ((p:ℚ)-2)/((p:ℚ)-1)
def oddPrimes := (Icc 3 1024).filter Nat.Prime
def cap (p t : ℕ) : ℚ := (⌈max (absent p) (present p * ratio p ^ t) * scale⌉ : ℚ) / scale
def productCap (t : ℕ) : ℚ :=
  (15/14) * present 2 * (100/131)^t * ∏ p ∈ oddPrimes, cap p t
def primeProduct (f : ℕ → ℚ) (l : List ℕ) : ℚ := (l.map f).prod
abbrev BoundedProduct (x u : ℚ) : Prop := 0 ≤ x ∧ x ≤ u

theorem mulBounded {x y a b c : ℚ} (hx : BoundedProduct x a) (hy : BoundedProduct y b)
    (h : a*b ≤ c) : BoundedProduct (x*y) c :=
  ⟨mul_nonneg hx.1 hy.1, (mul_le_mul hx.2 hy.2 hy.1 (hx.1.trans hx.2)).trans h⟩

theorem appendBounded (f : ℕ → ℚ) (l r : List ℕ) {a b c : ℚ}
    (hl : BoundedProduct (primeProduct f l) a) (hr : BoundedProduct (primeProduct f r) b)
    (h : a*b ≤ c) : BoundedProduct (primeProduct f (l++r)) c := by
  simpa only [primeProduct, List.map_append, List.prod_append] using mulBounded hl hr h
def momentGroup0 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23]
def momentPrefix0 : List ℕ := momentGroup0
def momentGroup1 : List ℕ := [29, 31, 37, 41, 43, 47, 53, 59]
def momentPrefix1 : List ℕ := momentPrefix0 ++ momentGroup1
def momentGroup2 : List ℕ := [61, 67, 71, 73, 79, 83, 89, 97]
def momentPrefix2 : List ℕ := momentPrefix1 ++ momentGroup2
def momentGroup3 : List ℕ := [101, 103, 107, 109, 113, 127, 131, 137]
def momentPrefix3 : List ℕ := momentPrefix2 ++ momentGroup3
def momentGroup4 : List ℕ := [139, 149, 151, 157, 163, 167, 173, 179]
def momentPrefix4 : List ℕ := momentPrefix3 ++ momentGroup4
def momentGroup5 : List ℕ := [181, 191, 193, 197, 199, 211, 223, 227]
def momentPrefix5 : List ℕ := momentPrefix4 ++ momentGroup5
def momentGroup6 : List ℕ := [229, 233, 239, 241, 251, 257, 263, 269]
def momentPrefix6 : List ℕ := momentPrefix5 ++ momentGroup6
def momentGroup7 : List ℕ := [271, 277, 281, 283, 293, 307, 311, 313]
def momentPrefix7 : List ℕ := momentPrefix6 ++ momentGroup7
def momentGroup8 : List ℕ := [317, 331, 337, 347, 349, 353, 359, 367]
def momentPrefix8 : List ℕ := momentPrefix7 ++ momentGroup8
def momentGroup9 : List ℕ := [373, 379, 383, 389, 397, 401, 409, 419]
def momentPrefix9 : List ℕ := momentPrefix8 ++ momentGroup9
def momentGroup10 : List ℕ := [421, 431, 433, 439, 443, 449, 457, 461]
def momentPrefix10 : List ℕ := momentPrefix9 ++ momentGroup10
def momentGroup11 : List ℕ := [463, 467, 479, 487, 491, 499, 503, 509]
def momentPrefix11 : List ℕ := momentPrefix10 ++ momentGroup11
def momentGroup12 : List ℕ := [521, 523, 541, 547, 557, 563, 569, 571]
def momentPrefix12 : List ℕ := momentPrefix11 ++ momentGroup12
def momentGroup13 : List ℕ := [577, 587, 593, 599, 601, 607, 613, 617]
def momentPrefix13 : List ℕ := momentPrefix12 ++ momentGroup13
def momentGroup14 : List ℕ := [619, 631, 641, 643, 647, 653, 659, 661]
def momentPrefix14 : List ℕ := momentPrefix13 ++ momentGroup14
def momentGroup15 : List ℕ := [673, 677, 683, 691, 701, 709, 719, 727]
def momentPrefix15 : List ℕ := momentPrefix14 ++ momentGroup15
def momentGroup16 : List ℕ := [733, 739, 743, 751, 757, 761, 769, 773]
def momentPrefix16 : List ℕ := momentPrefix15 ++ momentGroup16
def momentGroup17 : List ℕ := [787, 797, 809, 811, 821, 823, 827, 829]
def momentPrefix17 : List ℕ := momentPrefix16 ++ momentGroup17
def momentGroup18 : List ℕ := [839, 853, 857, 859, 863, 877, 881, 883]
def momentPrefix18 : List ℕ := momentPrefix17 ++ momentGroup18
def momentGroup19 : List ℕ := [887, 907, 911, 919, 929, 937, 941, 947]
def momentPrefix19 : List ℕ := momentPrefix18 ++ momentGroup19
def momentGroup20 : List ℕ := [953, 967, 971, 977, 983, 991, 997, 1009]
def momentPrefix20 : List ℕ := momentPrefix19 ++ momentGroup20
def momentGroup21 : List ℕ := [1013, 1019, 1021]
def momentPrefix21 : List ℕ := momentPrefix20 ++ momentGroup21
private def reversedPrimes (lo : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => if (lo+k).Prime then (lo+k) :: reversedPrimes lo k else reversedPrimes lo k

private theorem reversedPrimes_prod (f : ℕ → ℚ) (lo k : ℕ) :
    (∏ p ∈ Ico lo (lo+k), if p.Prime then f p else 1) =
      ((reversedPrimes lo k).map f).prod := by
  induction k with
  | zero => simp [reversedPrimes]
  | succ k ih =>
    rw [Nat.add_succ, Finset.prod_Ico_succ_top (by omega), ih]
    by_cases h : (lo+k).Prime <;> simp [reversedPrimes,h,mul_comm]

private theorem reversedPrimes_append (lo a b : ℕ) :
    reversedPrimes lo (a+b) = reversedPrimes (lo+a) b ++ reversedPrimes lo a := by
  induction b with
  | zero => simp [reversedPrimes]
  | succ b ih =>
    rw [Nat.add_succ]
    by_cases h : (lo+(a+b)).Prime <;>
      simp [reversedPrimes, Nat.add_assoc, h, ih]

private def localPrimes0 : List ℕ := [61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7, 5, 3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem localSpec0 : reversedPrimes 3 64 = localPrimes0 := by decide +kernel
private def revPrefix0 := localPrimes0
private theorem revPrefixSpec0 : reversedPrimes 3 64 = revPrefix0 := localSpec0
private def localPrimes1 : List ℕ := [127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem localSpec1 : reversedPrimes 67 64 = localPrimes1 := by decide +kernel
private def revPrefix1 := localPrimes1 ++ revPrefix0
private theorem revPrefixSpec1 : reversedPrimes 3 128 = revPrefix1 := by
  calc
    _ = reversedPrimes 67 64 ++ reversedPrimes 3 64 := reversedPrimes_append 3 64 64
    _ = _ := congrArg₂ List.append localSpec1 revPrefixSpec0
private def localPrimes2 : List ℕ := [193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem localSpec2 : reversedPrimes 131 64 = localPrimes2 := by decide +kernel
private def revPrefix2 := localPrimes2 ++ revPrefix1
private theorem revPrefixSpec2 : reversedPrimes 3 192 = revPrefix2 := by
  calc
    _ = reversedPrimes 131 64 ++ reversedPrimes 3 128 := reversedPrimes_append 3 128 64
    _ = _ := congrArg₂ List.append localSpec2 revPrefixSpec1
private def localPrimes3 : List ℕ := [257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem localSpec3 : reversedPrimes 195 64 = localPrimes3 := by decide +kernel
private def revPrefix3 := localPrimes3 ++ revPrefix2
private theorem revPrefixSpec3 : reversedPrimes 3 256 = revPrefix3 := by
  calc
    _ = reversedPrimes 195 64 ++ reversedPrimes 3 192 := reversedPrimes_append 3 192 64
    _ = _ := congrArg₂ List.append localSpec3 revPrefixSpec2
private def localPrimes4 : List ℕ := [317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem localSpec4 : reversedPrimes 259 64 = localPrimes4 := by decide +kernel
private def revPrefix4 := localPrimes4 ++ revPrefix3
private theorem revPrefixSpec4 : reversedPrimes 3 320 = revPrefix4 := by
  calc
    _ = reversedPrimes 259 64 ++ reversedPrimes 3 256 := reversedPrimes_append 3 256 64
    _ = _ := congrArg₂ List.append localSpec4 revPrefixSpec3
private def localPrimes5 : List ℕ := [383, 379, 373, 367, 359, 353, 349, 347, 337, 331]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem localSpec5 : reversedPrimes 323 64 = localPrimes5 := by decide +kernel
private def revPrefix5 := localPrimes5 ++ revPrefix4
private theorem revPrefixSpec5 : reversedPrimes 3 384 = revPrefix5 := by
  calc
    _ = reversedPrimes 323 64 ++ reversedPrimes 3 320 := reversedPrimes_append 3 320 64
    _ = _ := congrArg₂ List.append localSpec5 revPrefixSpec4
private def localPrimes6 : List ℕ := [449, 443, 439, 433, 431, 421, 419, 409, 401, 397, 389]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem localSpec6 : reversedPrimes 387 64 = localPrimes6 := by decide +kernel
private def revPrefix6 := localPrimes6 ++ revPrefix5
private theorem revPrefixSpec6 : reversedPrimes 3 448 = revPrefix6 := by
  calc
    _ = reversedPrimes 387 64 ++ reversedPrimes 3 384 := reversedPrimes_append 3 384 64
    _ = _ := congrArg₂ List.append localSpec6 revPrefixSpec5
private def localPrimes7 : List ℕ := [509, 503, 499, 491, 487, 479, 467, 463, 461, 457]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem localSpec7 : reversedPrimes 451 64 = localPrimes7 := by decide +kernel
private def revPrefix7 := localPrimes7 ++ revPrefix6
private theorem revPrefixSpec7 : reversedPrimes 3 512 = revPrefix7 := by
  calc
    _ = reversedPrimes 451 64 ++ reversedPrimes 3 448 := reversedPrimes_append 3 448 64
    _ = _ := congrArg₂ List.append localSpec7 revPrefixSpec6
private def localPrimes8 : List ℕ := [577, 571, 569, 563, 557, 547, 541, 523, 521]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem localSpec8 : reversedPrimes 515 64 = localPrimes8 := by decide +kernel
private def revPrefix8 := localPrimes8 ++ revPrefix7
private theorem revPrefixSpec8 : reversedPrimes 3 576 = revPrefix8 := by
  calc
    _ = reversedPrimes 515 64 ++ reversedPrimes 3 512 := reversedPrimes_append 3 512 64
    _ = _ := congrArg₂ List.append localSpec8 revPrefixSpec7
private def localPrimes9 : List ℕ := [641, 631, 619, 617, 613, 607, 601, 599, 593, 587]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem localSpec9 : reversedPrimes 579 64 = localPrimes9 := by decide +kernel
private def revPrefix9 := localPrimes9 ++ revPrefix8
private theorem revPrefixSpec9 : reversedPrimes 3 640 = revPrefix9 := by
  calc
    _ = reversedPrimes 579 64 ++ reversedPrimes 3 576 := reversedPrimes_append 3 576 64
    _ = _ := congrArg₂ List.append localSpec9 revPrefixSpec8
private def localPrimes10 : List ℕ := [701, 691, 683, 677, 673, 661, 659, 653, 647, 643]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem localSpec10 : reversedPrimes 643 64 = localPrimes10 := by decide +kernel
private def revPrefix10 := localPrimes10 ++ revPrefix9
private theorem revPrefixSpec10 : reversedPrimes 3 704 = revPrefix10 := by
  calc
    _ = reversedPrimes 643 64 ++ reversedPrimes 3 640 := reversedPrimes_append 3 640 64
    _ = _ := congrArg₂ List.append localSpec10 revPrefixSpec9
private def localPrimes11 : List ℕ := [769, 761, 757, 751, 743, 739, 733, 727, 719, 709]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem localSpec11 : reversedPrimes 707 64 = localPrimes11 := by decide +kernel
private def revPrefix11 := localPrimes11 ++ revPrefix10
private theorem revPrefixSpec11 : reversedPrimes 3 768 = revPrefix11 := by
  calc
    _ = reversedPrimes 707 64 ++ reversedPrimes 3 704 := reversedPrimes_append 3 704 64
    _ = _ := congrArg₂ List.append localSpec11 revPrefixSpec10
private def localPrimes12 : List ℕ := [829, 827, 823, 821, 811, 809, 797, 787, 773]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem localSpec12 : reversedPrimes 771 64 = localPrimes12 := by decide +kernel
private def revPrefix12 := localPrimes12 ++ revPrefix11
private theorem revPrefixSpec12 : reversedPrimes 3 832 = revPrefix12 := by
  calc
    _ = reversedPrimes 771 64 ++ reversedPrimes 3 768 := reversedPrimes_append 3 768 64
    _ = _ := congrArg₂ List.append localSpec12 revPrefixSpec11
private def localPrimes13 : List ℕ := [887, 883, 881, 877, 863, 859, 857, 853, 839]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem localSpec13 : reversedPrimes 835 64 = localPrimes13 := by decide +kernel
private def revPrefix13 := localPrimes13 ++ revPrefix12
private theorem revPrefixSpec13 : reversedPrimes 3 896 = revPrefix13 := by
  calc
    _ = reversedPrimes 835 64 ++ reversedPrimes 3 832 := reversedPrimes_append 3 832 64
    _ = _ := congrArg₂ List.append localSpec13 revPrefixSpec12
private def localPrimes14 : List ℕ := [953, 947, 941, 937, 929, 919, 911, 907]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem localSpec14 : reversedPrimes 899 64 = localPrimes14 := by decide +kernel
private def revPrefix14 := localPrimes14 ++ revPrefix13
private theorem revPrefixSpec14 : reversedPrimes 3 960 = revPrefix14 := by
  calc
    _ = reversedPrimes 899 64 ++ reversedPrimes 3 896 := reversedPrimes_append 3 896 64
    _ = _ := congrArg₂ List.append localSpec14 revPrefixSpec13
private def localPrimes15 : List ℕ := [1021, 1019, 1013, 1009, 997, 991, 983, 977, 971, 967]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem localSpec15 : reversedPrimes 963 62 = localPrimes15 := by decide +kernel
private def revPrefix15 := localPrimes15 ++ revPrefix14
private theorem revPrefixSpec15 : reversedPrimes 3 1022 = revPrefix15 := by
  calc
    _ = reversedPrimes 963 62 ++ reversedPrimes 3 960 := reversedPrimes_append 3 960 62
    _ = _ := congrArg₂ List.append localSpec15 revPrefixSpec14
set_option maxRecDepth 4000 in
private theorem certifiedReverse : reversedPrimes 3 1022 = momentPrefix21.reverse := by
  rw [revPrefixSpec15]
  rfl

theorem oddProduct_eq (f : ℕ → ℚ) :
    (∏ p ∈ oddPrimes, f p) = primeProduct f momentPrefix21 := by
  calc
    _ = ∏ p ∈ Ico 3 1025, if p.Prime then f p else 1 := by rw [oddPrimes, Finset.prod_filter]; rfl
    _ = ((reversedPrimes 3 1022).map f).prod := reversedPrimes_prod f 3 1022
    _ = _ := by rw [certifiedReverse]; simp [primeProduct]
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_0_0 : BoundedProduct (primeProduct (fun p => cap p 0) momentGroup0) (86818561/10000000:ℚ) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_0_1 : BoundedProduct (primeProduct (fun p => cap p 0) momentGroup1) (14597069/10000000:ℚ) := by decide +kernel
private theorem prefix_0_1 : BoundedProduct (primeProduct (fun p => cap p 0) momentPrefix1) (126729653/10000000:ℚ) :=
  appendBounded (fun p => cap p 0) momentPrefix0 momentGroup1 small_0_0 small_0_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_0_2 : BoundedProduct (primeProduct (fun p => cap p 0) momentGroup2) (10276618/10000000:ℚ) := by decide +kernel
private theorem prefix_0_2 : BoundedProduct (primeProduct (fun p => cap p 0) momentPrefix2) (130235224/10000000:ℚ) :=
  appendBounded (fun p => cap p 0) momentPrefix1 momentGroup2 prefix_0_1 small_0_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_0_3 : BoundedProduct (primeProduct (fun p => cap p 0) momentGroup3) (10080139/10000000:ℚ) := by decide +kernel
private theorem prefix_0_3 : BoundedProduct (primeProduct (fun p => cap p 0) momentPrefix3) (131278917/10000000:ℚ) :=
  appendBounded (fun p => cap p 0) momentPrefix2 momentGroup3 prefix_0_2 small_0_3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_0_4 : BoundedProduct (primeProduct (fun p => cap p 0) momentGroup4) (10048352/10000000:ℚ) := by decide +kernel
private theorem prefix_0_4 : BoundedProduct (primeProduct (fun p => cap p 0) momentPrefix4) (131913677/10000000:ℚ) :=
  appendBounded (fun p => cap p 0) momentPrefix3 momentGroup4 prefix_0_3 small_0_4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_0_5 : BoundedProduct (primeProduct (fun p => cap p 0) momentGroup5) (10032868/10000000:ℚ) := by decide +kernel
private theorem prefix_0_5 : BoundedProduct (primeProduct (fun p => cap p 0) momentPrefix5) (132347251/10000000:ℚ) :=
  appendBounded (fun p => cap p 0) momentPrefix4 momentGroup5 prefix_0_4 small_0_5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_0_6 : BoundedProduct (primeProduct (fun p => cap p 0) momentGroup6) (10023745/10000000:ℚ) := by decide +kernel
private theorem prefix_0_6 : BoundedProduct (primeProduct (fun p => cap p 0) momentPrefix6) (132661510/10000000:ℚ) :=
  appendBounded (fun p => cap p 0) momentPrefix5 momentGroup6 prefix_0_5 small_0_6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_0_7 : BoundedProduct (primeProduct (fun p => cap p 0) momentGroup7) (10018415/10000000:ℚ) := by decide +kernel
private theorem prefix_0_7 : BoundedProduct (primeProduct (fun p => cap p 0) momentPrefix7) (132905807/10000000:ℚ) :=
  appendBounded (fun p => cap p 0) momentPrefix6 momentGroup7 prefix_0_6 small_0_7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_0_8 : BoundedProduct (primeProduct (fun p => cap p 0) momentGroup8) (10014129/10000000:ℚ) := by decide +kernel
private theorem prefix_0_8 : BoundedProduct (primeProduct (fun p => cap p 0) momentPrefix8) (133093590/10000000:ℚ) :=
  appendBounded (fun p => cap p 0) momentPrefix7 momentGroup8 prefix_0_7 small_0_8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_0_9 : BoundedProduct (primeProduct (fun p => cap p 0) momentGroup9) (10011486/10000000:ℚ) := by decide +kernel
private theorem prefix_0_9 : BoundedProduct (primeProduct (fun p => cap p 0) momentPrefix9) (133246462/10000000:ℚ) :=
  appendBounded (fun p => cap p 0) momentPrefix8 momentGroup9 prefix_0_8 small_0_9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_0_10 : BoundedProduct (primeProduct (fun p => cap p 0) momentGroup10) (10009595/10000000:ℚ) := by decide +kernel
private theorem prefix_0_10 : BoundedProduct (primeProduct (fun p => cap p 0) momentPrefix10) (133374312/10000000:ℚ) :=
  appendBounded (fun p => cap p 0) momentPrefix9 momentGroup10 prefix_0_9 small_0_10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_0_11 : BoundedProduct (primeProduct (fun p => cap p 0) momentGroup11) (10008243/10000000:ℚ) := by decide +kernel
private theorem prefix_0_11 : BoundedProduct (primeProduct (fun p => cap p 0) momentPrefix11) (133484253/10000000:ℚ) :=
  appendBounded (fun p => cap p 0) momentPrefix10 momentGroup11 prefix_0_10 small_0_11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_0_12 : BoundedProduct (primeProduct (fun p => cap p 0) momentGroup12) (10006873/10000000:ℚ) := by decide +kernel
private theorem prefix_0_12 : BoundedProduct (primeProduct (fun p => cap p 0) momentPrefix12) (133575997/10000000:ℚ) :=
  appendBounded (fun p => cap p 0) momentPrefix11 momentGroup12 prefix_0_11 small_0_12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_0_13 : BoundedProduct (primeProduct (fun p => cap p 0) momentGroup13) (10005992/10000000:ℚ) := by decide +kernel
private theorem prefix_0_13 : BoundedProduct (primeProduct (fun p => cap p 0) momentPrefix13) (133656036/10000000:ℚ) :=
  appendBounded (fun p => cap p 0) momentPrefix12 momentGroup13 prefix_0_12 small_0_13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_0_14 : BoundedProduct (primeProduct (fun p => cap p 0) momentGroup14) (10005362/10000000:ℚ) := by decide +kernel
private theorem prefix_0_14 : BoundedProduct (primeProduct (fun p => cap p 0) momentPrefix14) (133727703/10000000:ℚ) :=
  appendBounded (fun p => cap p 0) momentPrefix13 momentGroup14 prefix_0_13 small_0_14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_0_15 : BoundedProduct (primeProduct (fun p => cap p 0) momentGroup15) (10004751/10000000:ℚ) := by decide +kernel
private theorem prefix_0_15 : BoundedProduct (primeProduct (fun p => cap p 0) momentPrefix15) (133791238/10000000:ℚ) :=
  appendBounded (fun p => cap p 0) momentPrefix14 momentGroup15 prefix_0_14 small_0_15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_0_16 : BoundedProduct (primeProduct (fun p => cap p 0) momentGroup16) (10004221/10000000:ℚ) := by decide +kernel
private theorem prefix_0_16 : BoundedProduct (primeProduct (fun p => cap p 0) momentPrefix16) (133847712/10000000:ℚ) :=
  appendBounded (fun p => cap p 0) momentPrefix15 momentGroup16 prefix_0_15 small_0_16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_0_17 : BoundedProduct (primeProduct (fun p => cap p 0) momentGroup17) (10003751/10000000:ℚ) := by decide +kernel
private theorem prefix_0_17 : BoundedProduct (primeProduct (fun p => cap p 0) momentPrefix17) (133897919/10000000:ℚ) :=
  appendBounded (fun p => cap p 0) momentPrefix16 momentGroup17 prefix_0_16 small_0_17 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_0_18 : BoundedProduct (primeProduct (fun p => cap p 0) momentGroup18) (10003441/10000000:ℚ) := by decide +kernel
private theorem prefix_0_18 : BoundedProduct (primeProduct (fun p => cap p 0) momentPrefix18) (133943994/10000000:ℚ) :=
  appendBounded (fun p => cap p 0) momentPrefix17 momentGroup18 prefix_0_17 small_0_18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_0_19 : BoundedProduct (primeProduct (fun p => cap p 0) momentGroup19) (10003101/10000000:ℚ) := by decide +kernel
private theorem prefix_0_19 : BoundedProduct (primeProduct (fun p => cap p 0) momentPrefix19) (133985531/10000000:ℚ) :=
  appendBounded (fun p => cap p 0) momentPrefix18 momentGroup19 prefix_0_18 small_0_19 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_0_20 : BoundedProduct (primeProduct (fun p => cap p 0) momentGroup20) (10002831/10000000:ℚ) := by decide +kernel
private theorem prefix_0_20 : BoundedProduct (primeProduct (fun p => cap p 0) momentPrefix20) (134023463/10000000:ℚ) :=
  appendBounded (fun p => cap p 0) momentPrefix19 momentGroup20 prefix_0_19 small_0_20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_0_21 : BoundedProduct (primeProduct (fun p => cap p 0) momentGroup21) (10001001/10000000:ℚ) := by decide +kernel
private theorem prefix_0_21 : BoundedProduct (primeProduct (fun p => cap p 0) momentPrefix21) (134036879/10000000:ℚ) :=
  appendBounded (fun p => cap p 0) momentPrefix20 momentGroup21 prefix_0_20 small_0_21 (by decide +kernel)
private theorem product_bound_0 : productCap 0 ≤ (49/2:ℚ) := by
  have h : BoundedProduct ((15/14:ℚ)*present 2*(100/131)^0) (17959986/10000000:ℚ) := by decide +kernel
  unfold productCap
  rw [oddProduct_eq (fun p => cap p 0)]
  exact (mulBounded h prefix_0_21 (by decide +kernel : (17959986/10000000:ℚ)*(134036879/10000000:ℚ) ≤ (49/2:ℚ))).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_1_0 : BoundedProduct (primeProduct (fun p => cap p 1) momentGroup0) (48419999/10000000:ℚ) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_1_1 : BoundedProduct (primeProduct (fun p => cap p 1) momentGroup1) (11933623/10000000:ℚ) := by decide +kernel
private theorem prefix_1_1 : BoundedProduct (primeProduct (fun p => cap p 1) momentPrefix1) (57782602/10000000:ℚ) :=
  appendBounded (fun p => cap p 1) momentPrefix0 momentGroup1 small_1_0 small_1_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_1_2 : BoundedProduct (primeProduct (fun p => cap p 1) momentGroup2) (10155389/10000000:ℚ) := by decide +kernel
private theorem prefix_1_2 : BoundedProduct (primeProduct (fun p => cap p 1) momentPrefix2) (58680481/10000000:ℚ) :=
  appendBounded (fun p => cap p 1) momentPrefix1 momentGroup2 prefix_1_1 small_1_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_1_3 : BoundedProduct (primeProduct (fun p => cap p 1) momentGroup3) (10080139/10000000:ℚ) := by decide +kernel
private theorem prefix_1_3 : BoundedProduct (primeProduct (fun p => cap p 1) momentPrefix3) (59150741/10000000:ℚ) :=
  appendBounded (fun p => cap p 1) momentPrefix2 momentGroup3 prefix_1_2 small_1_3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_1_4 : BoundedProduct (primeProduct (fun p => cap p 1) momentGroup4) (10048352/10000000:ℚ) := by decide +kernel
private theorem prefix_1_4 : BoundedProduct (primeProduct (fun p => cap p 1) momentPrefix4) (59436747/10000000:ℚ) :=
  appendBounded (fun p => cap p 1) momentPrefix3 momentGroup4 prefix_1_3 small_1_4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_1_5 : BoundedProduct (primeProduct (fun p => cap p 1) momentGroup5) (10032868/10000000:ℚ) := by decide +kernel
private theorem prefix_1_5 : BoundedProduct (primeProduct (fun p => cap p 1) momentPrefix5) (59632104/10000000:ℚ) :=
  appendBounded (fun p => cap p 1) momentPrefix4 momentGroup5 prefix_1_4 small_1_5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_1_6 : BoundedProduct (primeProduct (fun p => cap p 1) momentGroup6) (10023745/10000000:ℚ) := by decide +kernel
private theorem prefix_1_6 : BoundedProduct (primeProduct (fun p => cap p 1) momentPrefix6) (59773701/10000000:ℚ) :=
  appendBounded (fun p => cap p 1) momentPrefix5 momentGroup6 prefix_1_5 small_1_6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_1_7 : BoundedProduct (primeProduct (fun p => cap p 1) momentGroup7) (10018415/10000000:ℚ) := by decide +kernel
private theorem prefix_1_7 : BoundedProduct (primeProduct (fun p => cap p 1) momentPrefix7) (59883775/10000000:ℚ) :=
  appendBounded (fun p => cap p 1) momentPrefix6 momentGroup7 prefix_1_6 small_1_7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_1_8 : BoundedProduct (primeProduct (fun p => cap p 1) momentGroup8) (10014129/10000000:ℚ) := by decide +kernel
private theorem prefix_1_8 : BoundedProduct (primeProduct (fun p => cap p 1) momentPrefix8) (59968385/10000000:ℚ) :=
  appendBounded (fun p => cap p 1) momentPrefix7 momentGroup8 prefix_1_7 small_1_8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_1_9 : BoundedProduct (primeProduct (fun p => cap p 1) momentGroup9) (10011486/10000000:ℚ) := by decide +kernel
private theorem prefix_1_9 : BoundedProduct (primeProduct (fun p => cap p 1) momentPrefix9) (60037265/10000000:ℚ) :=
  appendBounded (fun p => cap p 1) momentPrefix8 momentGroup9 prefix_1_8 small_1_9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_1_10 : BoundedProduct (primeProduct (fun p => cap p 1) momentGroup10) (10009595/10000000:ℚ) := by decide +kernel
private theorem prefix_1_10 : BoundedProduct (primeProduct (fun p => cap p 1) momentPrefix10) (60094871/10000000:ℚ) :=
  appendBounded (fun p => cap p 1) momentPrefix9 momentGroup10 prefix_1_9 small_1_10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_1_11 : BoundedProduct (primeProduct (fun p => cap p 1) momentGroup11) (10008243/10000000:ℚ) := by decide +kernel
private theorem prefix_1_11 : BoundedProduct (primeProduct (fun p => cap p 1) momentPrefix11) (60144408/10000000:ℚ) :=
  appendBounded (fun p => cap p 1) momentPrefix10 momentGroup11 prefix_1_10 small_1_11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_1_12 : BoundedProduct (primeProduct (fun p => cap p 1) momentGroup12) (10006873/10000000:ℚ) := by decide +kernel
private theorem prefix_1_12 : BoundedProduct (primeProduct (fun p => cap p 1) momentPrefix12) (60185746/10000000:ℚ) :=
  appendBounded (fun p => cap p 1) momentPrefix11 momentGroup12 prefix_1_11 small_1_12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_1_13 : BoundedProduct (primeProduct (fun p => cap p 1) momentGroup13) (10005992/10000000:ℚ) := by decide +kernel
private theorem prefix_1_13 : BoundedProduct (primeProduct (fun p => cap p 1) momentPrefix13) (60221810/10000000:ℚ) :=
  appendBounded (fun p => cap p 1) momentPrefix12 momentGroup13 prefix_1_12 small_1_13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_1_14 : BoundedProduct (primeProduct (fun p => cap p 1) momentGroup14) (10005362/10000000:ℚ) := by decide +kernel
private theorem prefix_1_14 : BoundedProduct (primeProduct (fun p => cap p 1) momentPrefix14) (60254101/10000000:ℚ) :=
  appendBounded (fun p => cap p 1) momentPrefix13 momentGroup14 prefix_1_13 small_1_14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_1_15 : BoundedProduct (primeProduct (fun p => cap p 1) momentGroup15) (10004751/10000000:ℚ) := by decide +kernel
private theorem prefix_1_15 : BoundedProduct (primeProduct (fun p => cap p 1) momentPrefix15) (60282728/10000000:ℚ) :=
  appendBounded (fun p => cap p 1) momentPrefix14 momentGroup15 prefix_1_14 small_1_15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_1_16 : BoundedProduct (primeProduct (fun p => cap p 1) momentGroup16) (10004221/10000000:ℚ) := by decide +kernel
private theorem prefix_1_16 : BoundedProduct (primeProduct (fun p => cap p 1) momentPrefix16) (60308174/10000000:ℚ) :=
  appendBounded (fun p => cap p 1) momentPrefix15 momentGroup16 prefix_1_15 small_1_16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_1_17 : BoundedProduct (primeProduct (fun p => cap p 1) momentGroup17) (10003751/10000000:ℚ) := by decide +kernel
private theorem prefix_1_17 : BoundedProduct (primeProduct (fun p => cap p 1) momentPrefix17) (60330796/10000000:ℚ) :=
  appendBounded (fun p => cap p 1) momentPrefix16 momentGroup17 prefix_1_16 small_1_17 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_1_18 : BoundedProduct (primeProduct (fun p => cap p 1) momentGroup18) (10003441/10000000:ℚ) := by decide +kernel
private theorem prefix_1_18 : BoundedProduct (primeProduct (fun p => cap p 1) momentPrefix18) (60351556/10000000:ℚ) :=
  appendBounded (fun p => cap p 1) momentPrefix17 momentGroup18 prefix_1_17 small_1_18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_1_19 : BoundedProduct (primeProduct (fun p => cap p 1) momentGroup19) (10003101/10000000:ℚ) := by decide +kernel
private theorem prefix_1_19 : BoundedProduct (primeProduct (fun p => cap p 1) momentPrefix19) (60370272/10000000:ℚ) :=
  appendBounded (fun p => cap p 1) momentPrefix18 momentGroup19 prefix_1_18 small_1_19 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_1_20 : BoundedProduct (primeProduct (fun p => cap p 1) momentGroup20) (10002831/10000000:ℚ) := by decide +kernel
private theorem prefix_1_20 : BoundedProduct (primeProduct (fun p => cap p 1) momentPrefix20) (60387363/10000000:ℚ) :=
  appendBounded (fun p => cap p 1) momentPrefix19 momentGroup20 prefix_1_19 small_1_20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_1_21 : BoundedProduct (primeProduct (fun p => cap p 1) momentGroup21) (10001001/10000000:ℚ) := by decide +kernel
private theorem prefix_1_21 : BoundedProduct (primeProduct (fun p => cap p 1) momentPrefix21) (60393408/10000000:ℚ) :=
  appendBounded (fun p => cap p 1) momentPrefix20 momentGroup21 prefix_1_20 small_1_21 (by decide +kernel)
private theorem product_bound_1 : productCap 1 ≤ (83/10:ℚ) := by
  have h : BoundedProduct ((15/14:ℚ)*present 2*(100/131)^1) (13709913/10000000:ℚ) := by decide +kernel
  unfold productCap
  rw [oddProduct_eq (fun p => cap p 1)]
  exact (mulBounded h prefix_1_21 (by decide +kernel : (13709913/10000000:ℚ)*(60393408/10000000:ℚ) ≤ (83/10:ℚ))).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_2_0 : BoundedProduct (primeProduct (fun p => cap p 2) momentGroup0) (37795448/10000000:ℚ) := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_2_1 : BoundedProduct (primeProduct (fun p => cap p 2) momentGroup1) (10455676/10000000:ℚ) := by decide +kernel
private theorem prefix_2_1 : BoundedProduct (primeProduct (fun p => cap p 2) momentPrefix1) (39517696/10000000:ℚ) :=
  appendBounded (fun p => cap p 2) momentPrefix0 momentGroup1 small_2_0 small_2_1 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_2_2 : BoundedProduct (primeProduct (fun p => cap p 2) momentGroup2) (10155389/10000000:ℚ) := by decide +kernel
private theorem prefix_2_2 : BoundedProduct (primeProduct (fun p => cap p 2) momentPrefix2) (40131758/10000000:ℚ) :=
  appendBounded (fun p => cap p 2) momentPrefix1 momentGroup2 prefix_2_1 small_2_2 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_2_3 : BoundedProduct (primeProduct (fun p => cap p 2) momentGroup3) (10080139/10000000:ℚ) := by decide +kernel
private theorem prefix_2_3 : BoundedProduct (primeProduct (fun p => cap p 2) momentPrefix3) (40453370/10000000:ℚ) :=
  appendBounded (fun p => cap p 2) momentPrefix2 momentGroup3 prefix_2_2 small_2_3 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_2_4 : BoundedProduct (primeProduct (fun p => cap p 2) momentGroup4) (10048352/10000000:ℚ) := by decide +kernel
private theorem prefix_2_4 : BoundedProduct (primeProduct (fun p => cap p 2) momentPrefix4) (40648971/10000000:ℚ) :=
  appendBounded (fun p => cap p 2) momentPrefix3 momentGroup4 prefix_2_3 small_2_4 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_2_5 : BoundedProduct (primeProduct (fun p => cap p 2) momentGroup5) (10032868/10000000:ℚ) := by decide +kernel
private theorem prefix_2_5 : BoundedProduct (primeProduct (fun p => cap p 2) momentPrefix5) (40782577/10000000:ℚ) :=
  appendBounded (fun p => cap p 2) momentPrefix4 momentGroup5 prefix_2_4 small_2_5 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_2_6 : BoundedProduct (primeProduct (fun p => cap p 2) momentGroup6) (10023745/10000000:ℚ) := by decide +kernel
private theorem prefix_2_6 : BoundedProduct (primeProduct (fun p => cap p 2) momentPrefix6) (40879416/10000000:ℚ) :=
  appendBounded (fun p => cap p 2) momentPrefix5 momentGroup6 prefix_2_5 small_2_6 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_2_7 : BoundedProduct (primeProduct (fun p => cap p 2) momentGroup7) (10018415/10000000:ℚ) := by decide +kernel
private theorem prefix_2_7 : BoundedProduct (primeProduct (fun p => cap p 2) momentPrefix7) (40954696/10000000:ℚ) :=
  appendBounded (fun p => cap p 2) momentPrefix6 momentGroup7 prefix_2_6 small_2_7 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_2_8 : BoundedProduct (primeProduct (fun p => cap p 2) momentGroup8) (10014129/10000000:ℚ) := by decide +kernel
private theorem prefix_2_8 : BoundedProduct (primeProduct (fun p => cap p 2) momentPrefix8) (41012561/10000000:ℚ) :=
  appendBounded (fun p => cap p 2) momentPrefix7 momentGroup8 prefix_2_7 small_2_8 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_2_9 : BoundedProduct (primeProduct (fun p => cap p 2) momentGroup9) (10011486/10000000:ℚ) := by decide +kernel
private theorem prefix_2_9 : BoundedProduct (primeProduct (fun p => cap p 2) momentPrefix9) (41059669/10000000:ℚ) :=
  appendBounded (fun p => cap p 2) momentPrefix8 momentGroup9 prefix_2_8 small_2_9 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_2_10 : BoundedProduct (primeProduct (fun p => cap p 2) momentGroup10) (10009595/10000000:ℚ) := by decide +kernel
private theorem prefix_2_10 : BoundedProduct (primeProduct (fun p => cap p 2) momentPrefix10) (41099066/10000000:ℚ) :=
  appendBounded (fun p => cap p 2) momentPrefix9 momentGroup10 prefix_2_9 small_2_10 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_2_11 : BoundedProduct (primeProduct (fun p => cap p 2) momentGroup11) (10008243/10000000:ℚ) := by decide +kernel
private theorem prefix_2_11 : BoundedProduct (primeProduct (fun p => cap p 2) momentPrefix11) (41132944/10000000:ℚ) :=
  appendBounded (fun p => cap p 2) momentPrefix10 momentGroup11 prefix_2_10 small_2_11 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_2_12 : BoundedProduct (primeProduct (fun p => cap p 2) momentGroup12) (10006873/10000000:ℚ) := by decide +kernel
private theorem prefix_2_12 : BoundedProduct (primeProduct (fun p => cap p 2) momentPrefix12) (41161215/10000000:ℚ) :=
  appendBounded (fun p => cap p 2) momentPrefix11 momentGroup12 prefix_2_11 small_2_12 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_2_13 : BoundedProduct (primeProduct (fun p => cap p 2) momentGroup13) (10005992/10000000:ℚ) := by decide +kernel
private theorem prefix_2_13 : BoundedProduct (primeProduct (fun p => cap p 2) momentPrefix13) (41185879/10000000:ℚ) :=
  appendBounded (fun p => cap p 2) momentPrefix12 momentGroup13 prefix_2_12 small_2_13 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_2_14 : BoundedProduct (primeProduct (fun p => cap p 2) momentGroup14) (10005362/10000000:ℚ) := by decide +kernel
private theorem prefix_2_14 : BoundedProduct (primeProduct (fun p => cap p 2) momentPrefix14) (41207963/10000000:ℚ) :=
  appendBounded (fun p => cap p 2) momentPrefix13 momentGroup14 prefix_2_13 small_2_14 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_2_15 : BoundedProduct (primeProduct (fun p => cap p 2) momentGroup15) (10004751/10000000:ℚ) := by decide +kernel
private theorem prefix_2_15 : BoundedProduct (primeProduct (fun p => cap p 2) momentPrefix15) (41227541/10000000:ℚ) :=
  appendBounded (fun p => cap p 2) momentPrefix14 momentGroup15 prefix_2_14 small_2_15 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_2_16 : BoundedProduct (primeProduct (fun p => cap p 2) momentGroup16) (10004221/10000000:ℚ) := by decide +kernel
private theorem prefix_2_16 : BoundedProduct (primeProduct (fun p => cap p 2) momentPrefix16) (41244944/10000000:ℚ) :=
  appendBounded (fun p => cap p 2) momentPrefix15 momentGroup16 prefix_2_15 small_2_16 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_2_17 : BoundedProduct (primeProduct (fun p => cap p 2) momentGroup17) (10003751/10000000:ℚ) := by decide +kernel
private theorem prefix_2_17 : BoundedProduct (primeProduct (fun p => cap p 2) momentPrefix17) (41260415/10000000:ℚ) :=
  appendBounded (fun p => cap p 2) momentPrefix16 momentGroup17 prefix_2_16 small_2_17 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_2_18 : BoundedProduct (primeProduct (fun p => cap p 2) momentGroup18) (10003441/10000000:ℚ) := by decide +kernel
private theorem prefix_2_18 : BoundedProduct (primeProduct (fun p => cap p 2) momentPrefix18) (41274613/10000000:ℚ) :=
  appendBounded (fun p => cap p 2) momentPrefix17 momentGroup18 prefix_2_17 small_2_18 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_2_19 : BoundedProduct (primeProduct (fun p => cap p 2) momentGroup19) (10003101/10000000:ℚ) := by decide +kernel
private theorem prefix_2_19 : BoundedProduct (primeProduct (fun p => cap p 2) momentPrefix19) (41287413/10000000:ℚ) :=
  appendBounded (fun p => cap p 2) momentPrefix18 momentGroup19 prefix_2_18 small_2_19 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_2_20 : BoundedProduct (primeProduct (fun p => cap p 2) momentGroup20) (10002831/10000000:ℚ) := by decide +kernel
private theorem prefix_2_20 : BoundedProduct (primeProduct (fun p => cap p 2) momentPrefix20) (41299102/10000000:ℚ) :=
  appendBounded (fun p => cap p 2) momentPrefix19 momentGroup20 prefix_2_19 small_2_20 (by decide +kernel)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem small_2_21 : BoundedProduct (primeProduct (fun p => cap p 2) momentGroup21) (10001001/10000000:ℚ) := by decide +kernel
private theorem prefix_2_21 : BoundedProduct (primeProduct (fun p => cap p 2) momentPrefix21) (41303237/10000000:ℚ) :=
  appendBounded (fun p => cap p 2) momentPrefix20 momentGroup21 prefix_2_20 small_2_21 (by decide +kernel)
private theorem product_bound_2 : productCap 2 ≤ (87/20:ℚ) := by
  have h : BoundedProduct ((15/14:ℚ)*present 2*(100/131)^2) (10465582/10000000:ℚ) := by decide +kernel
  unfold productCap
  rw [oddProduct_eq (fun p => cap p 2)]
  exact (mulBounded h prefix_2_21 (by decide +kernel : (10465582/10000000:ℚ)*(41303237/10000000:ℚ) ≤ (87/20:ℚ))).2
theorem caps_checked : productCap 0 ≤ 49/2 ∧ productCap 1 ≤ 83/10 ∧ productCap 2 ≤ 87/20 :=
  ⟨product_bound_0, product_bound_1, product_bound_2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem roots_checked (p : ℕ) (hp : 2 ≤ p) (hm : p ≤ 1024) :
    1 < root2 p ∧ root2 p ^ 2 ≤ p ∧ 0 < root38 p ∧ root38 p ^ 38 ≤ p := by
  simp only [root2, root38, dif_pos hp]
  exact ⟨(lowerRoots p hp).sq_gt, (lowerRoots p hp).sq_le,
    (lowerRoots p hp).r38_pos, (lowerRoots p hp).r38_le⟩
theorem three_moments {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 100/131)
    (h0 : v ≤ 49/2) (h1 : v*u ≤ 83/10) (h2 : v*u^2 ≤ 87/20) :
    v < 38*(1-u) := by
  by_contra! h
  by_cases a : u ≤ 7/20
  · linarith
  by_cases b : u ≤ 3/5
  · have e := mul_le_mul_of_nonneg_right h hu
    nlinarith [mul_nonneg (show 0 ≤ u-7/20 by linarith) (show 0 ≤ 3/5-u by linarith)]
  by_cases c : u ≤ 7/10
  · have e := mul_le_mul_of_nonneg_right h (sq_nonneg u)
    have hsq : (3/5:ℝ)^2 ≤ u^2 := by nlinarith [sq_nonneg (u-3/5)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (show 0 ≤ 1-u by linarith),
      mul_nonneg (show 0 ≤ u-3/5 by linarith) (show 0 ≤ 7/10-u by linarith),
      mul_nonneg (show 0 ≤ u^2-(3/5)^2 by linarith) (show 0 ≤ 7/10-u by linarith)]
  · have e := mul_le_mul_of_nonneg_right h (sq_nonneg u)
    have hsq : (7/10:ℝ)^2 ≤ u^2 := by nlinarith [sq_nonneg (u-7/10)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (show 0 ≤ 1-u by linarith)]
end GoldbachMomentProducts
end

section
namespace GoldbachMomentProducts
open Finset
noncomputable def a (p : ℕ) : ℝ :=
  (1 + 1/(((p:ℝ)-1)*(Real.sqrt p-1))) / (1-1/((p:ℝ)-1)^2)
noncomputable def b (p : ℕ) : ℝ :=
  (1+1/Real.sqrt p)/(p:ℝ)^(1/38:ℝ)
theorem prime_bounds (p : ℕ) (hp : 2 ≤ p) (hm : p ≤ 1024) :
    b p ≤ (present p : ℝ) ∧ (2 < p → a p ≤ (absent p : ℝ)) := by
  obtain ⟨rlo,rs,ulo,us⟩ := roots_checked p hp hm
  have hr : (1:ℝ) < (root2 p : ℝ) := by exact_mod_cast rlo
  have hr2 : (root2 p : ℝ)^2 ≤ p := by exact_mod_cast rs
  have hu : (0:ℝ) < (root38 p : ℝ) := by exact_mod_cast ulo
  have hu38 : (root38 p : ℝ)^38 ≤ p := by exact_mod_cast us
  have sqrt_le := (Real.le_sqrt (by linarith : 0 ≤ (root2 p : ℝ)) (by positivity : (0:ℝ) ≤ p)).2 hr2
  have rpow_le : (root38 p : ℝ) ≤ (p:ℝ)^(1/38:ℝ) := by
    calc
      _ = ((root38 p : ℝ)^38)^(1/38:ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hu.le 38) hu38 (by norm_num)
  constructor
  · unfold b present
    push_cast
    apply div_le_div₀ (by positivity) _ hu rpow_le
    exact add_le_add_right (one_div_le_one_div_of_le (by linarith) sqrt_le) _
  · intro hp3
    have hpr : (2:ℝ) < p := by exact_mod_cast hp3
    have hden : 0 < 1 - 1/((p:ℝ)-1)^2 := by
      have hsq : (1:ℝ) < ((p:ℝ)-1)^2 := by nlinarith [sq_nonneg ((p:ℝ)-2)]
      exact sub_pos.mpr ((div_lt_one (by linarith)).2 hsq)
    unfold a absent
    push_cast
    apply div_le_div_of_nonneg_right _ hden.le
    apply add_le_add_right
    apply one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith))
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
noncomputable def selected (n p : ℕ) : ℝ := if p ∣ n then b p else a p
def massFactor (n p : ℕ) : ℚ := if p ∣ n then ratio p else 1
namespace GoldbachBundlePrivate15
private theorem term_bound (n p t : ℕ) (hp : p ∈ oddPrimes) :
    0 ≤ selected n p * (massFactor n p : ℝ)^t ∧
      selected n p * (massFactor n p : ℝ)^t ≤ (cap p t : ℝ) := by
  have hp' := mem_Icc.mp (mem_filter.mp hp).1
  have hpr : (2:ℝ) < p := by exact_mod_cast (show 2 < p by omega)
  obtain ⟨hb,ha'⟩ := prime_bounds p (by omega) hp'.2
  have ha := ha' (by omega)
  have ht : max (absent p) (present p * ratio p^t) ≤ cap p t := by
    apply (le_div_iff₀ (by norm_num [scale])).mpr
    exact Int.le_ceil _
  have rat : 0 ≤ ratio p := by
    unfold ratio
    have hpq : (2:ℚ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
    exact div_nonneg (by linarith) (by linarith)
  have hmx : selected n p * (massFactor n p : ℝ)^t ≤
      (max (absent p) (present p * ratio p^t) : ℚ) := by
    unfold selected massFactor
    split_ifs with hd
    · have h := mul_le_mul_of_nonneg_right hb (pow_nonneg (show (0:ℝ) ≤ (ratio p : ℝ) by exact_mod_cast rat) t)
      push_cast
      exact h.trans (le_max_right _ _)
    · push_cast
      simpa using ha.trans (le_max_left _ ((present p:ℝ)*(ratio p:ℝ)^t))
  refine ⟨?_, hmx.trans (by exact_mod_cast ht)⟩
  have hq : 1 < Real.sqrt p := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  unfold selected massFactor
  split_ifs
  · unfold b
    have r : (0:ℝ) ≤ (ratio p : ℝ) := by exact_mod_cast rat
    positivity
  · simp only [Rat.cast_one, one_pow, mul_one]
    unfold a
    have den : 0 < 1 - 1/((p:ℝ)-1)^2 := by
      have hsq : (1:ℝ) < ((p:ℝ)-1)^2 := by nlinarith [sq_nonneg ((p:ℝ)-2)]
      exact sub_pos.mpr ((div_lt_one (by linarith)).2 hsq)
    apply div_nonneg _ den.le
    have hpos := mul_pos (show (0:ℝ)<p-1 by linarith) (show 0<Real.sqrt p-1 by linarith)
    positivity
end GoldbachBundlePrivate15
open GoldbachBundlePrivate15
theorem product_bound (n t : ℕ) :
    (15/14:ℝ) * b 2 * (100/131:ℝ)^t *
      ∏ p ∈ oddPrimes, (selected n p * (massFactor n p : ℝ)^t) ≤ (productCap t : ℝ) := by
  have hb := (prime_bounds 2 (by decide) (by decide)).1
  have bp : 0 ≤ b 2 := by unfold b; positivity
  have hh := Finset.prod_le_prod (fun p hp => (term_bound n p t hp).1)
    (fun p hp => (term_bound n p t hp).2)
  unfold productCap
  push_cast
  have hpos := Finset.prod_nonneg (fun p hp => (term_bound n p t hp).1)
  have pp := bp.trans hb
  gcongr
noncomputable def U (n : ℕ) : ℝ := (100/131) * ∏ p ∈ oddPrimes, (massFactor n p : ℝ)
noncomputable def V (n : ℕ) : ℝ := (15/14) * b 2 * ∏ p ∈ oddPrimes, selected n p
namespace GoldbachBundlePrivate15
private theorem mass_bounds (n p : ℕ) (hp : p ∈ oddPrimes) :
    0 ≤ (massFactor n p : ℝ) ∧ (massFactor n p : ℝ) ≤ 1 := by
  have h := (mem_Icc.mp (mem_filter.mp hp).1).1
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast h
  unfold massFactor ratio
  split_ifs
  · push_cast
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  · norm_num
end GoldbachBundlePrivate15
theorem mixed_bounds (n t : ℕ) : V n * U n ^ t ≤ productCap t := by
  simpa only [V, U, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow, mul_assoc,
    mul_left_comm, mul_comm] using product_bound n t
theorem normalized_margin (n : ℕ) : V n < 38 * (1-U n) := by
  have u0 : (0:ℝ) ≤ U n := by
    apply mul_nonneg (by norm_num : (0:ℝ) ≤ 100/131)
    exact prod_nonneg (fun p hp => (mass_bounds n p hp).1)
  have u1 : U n ≤ 100/131 := by
    have h := Finset.prod_le_prod (fun p hp => (mass_bounds n p hp).1)
      (fun p hp => (mass_bounds n p hp).2)
    simpa [U] using mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 100/131)
  obtain ⟨a0,a1,a2⟩ := caps_checked
  apply three_moments u0 u1
  · have h : (productCap 0 : ℝ) ≤ 49/2 := by simpa using (Rat.cast_le (K := ℝ)).mpr a0
    simpa using (mixed_bounds n 0).trans h
  · have h : (productCap 1 : ℝ) ≤ 83/10 := by simpa using (Rat.cast_le (K := ℝ)).mpr a1
    simpa using (mixed_bounds n 1).trans h
  · have h : (productCap 2 : ℝ) ≤ 87/20 := by simpa using (Rat.cast_le (K := ℝ)).mpr a2
    exact (mixed_bounds n 2).trans h
end GoldbachMomentProducts
end

open GoldbachMomentProducts
theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1_H2_R1_H1_R1.H1 := by
  intro n
  change V n ≤ 49/2 ∧ V n * U n ≤ 83/10 ∧ V n * U n^2 ≤ 87/20
  obtain ⟨b0,b1,b2⟩ := caps_checked
  have h0 : (productCap 0 : ℝ) ≤ 49/2 := by simpa using (Rat.cast_le (K:=ℝ)).mpr b0
  have h1 : (productCap 1 : ℝ) ≤ 83/10 := by simpa using (Rat.cast_le (K:=ℝ)).mpr b1
  have h2 : (productCap 2 : ℝ) ≤ 87/20 := by simpa using (Rat.cast_le (K:=ℝ)).mpr b2
  exact ⟨by simpa using (mixed_bounds n 0).trans h0, by simpa using (mixed_bounds n 1).trans h1,
    (mixed_bounds n 2).trans h2⟩
