import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
import Mathlib

/-! Finite von Mangoldt certificates of Harald Andrés Helfgott and Claude, Gerald1/RSBounds at 82d7a55f02e52cd071cd8ed800cc889a23ad3e61, Apache-2.0. -/

section
open scoped ArithmeticFunction.vonMangoldt
namespace TernaryGoldbach.RSBounds.LambdaInputs
def WeightSumBound : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 2 ^ 20 → ∑ k ∈ Finset.Icc 2 n, |Λ k - 1| ≤ 2 * ((n : ℝ) - 1)
noncomputable def G (N : ℕ) : ℝ := ∑ k ∈ Finset.Icc 2 N, |Λ k - 1| / k
noncomputable def H (N : ℕ) : ℝ := ∑ k ∈ Finset.Icc 2 N, |Λ k - 1| / Real.sqrt k
structure GHRow where
  N : ℕ
  gLo : ℕ
  gHi : ℕ
  hLo : ℕ
  hHi : ℕ
def ghTable : List GHRow := [
  ⟨2, 153425, 153428, 216976, 216979⟩,
  ⟨4, 263009, 263012, 427336, 427339⟩,
  ⟨8, 725050, 725053, 1574143, 1574146⟩,
  ⟨16, 1324076, 1324079, 3669610, 3669613⟩,
  ⟨32, 2172669, 2172672, 7739983, 7739986⟩,
  ⟨64, 3118778, 3118781, 14188447, 14188450⟩,
  ⟨128, 4149121, 4149124, 24045638, 24045641⟩,
  ⟨256, 5238840, 5238843, 38780708, 38780711⟩,
  ⟨512, 6389670, 6389673, 60808676, 60808679⟩,
  ⟨1000, 7507601, 7507604, 90909167, 90909170⟩,
  ⟨1024, 7550021, 7550024, 92259731, 92259734⟩,
  ⟨1333, 8007966, 8007969, 107938956, 107938959⟩,
  ⟨1778, 8497603, 8497606, 127197814, 127197817⟩,
  ⟨2048, 8738324, 8738327, 137718575, 137718578⟩,
  ⟨2371, 8993873, 8993876, 149720420, 149720423⟩,
  ⟨3162, 9487995, 9487998, 175568650, 175568653⟩,
  ⟨4096, 9950515, 9950518, 203325610, 203325613⟩,
  ⟨4216, 9997696, 9997699, 206366300, 206366303⟩,
  ⟨5623, 10504193, 10504196, 241729197, 241729200⟩,
  ⟨7498, 11012091, 11012094, 282656723, 282656726⟩,
  ⟨8192, 11171202, 11171205, 296735705, 296735708⟩,
  ⟨10000, 11528567, 11528570, 330751461, 330751464⟩,
  ⟨13335, 12042119, 12042122, 386007655, 386007658⟩,
  ⟨16384, 12410780, 12410783, 430861784, 430861787⟩,
  ⟨17782, 12555859, 12555862, 449819226, 449819229⟩,
  ⟨23713, 13074384, 13074387, 524199820, 524199823⟩,
  ⟨31622, 13591481, 13591484, 609838851, 609838854⟩,
  ⟨32768, 13656141, 13656144, 621440932, 621440935⟩,
  ⟨42169, 14113583, 14113586, 709686470, 709686473⟩,
  ⟨56234, 14635127, 14635130, 824882839, 824882842⟩,
  ⟨65536, 14912994, 14912997, 893339724, 893339727⟩,
  ⟨74989, 15159062, 15159065, 958503775, 958503778⟩,
  ⟨100000, 15684394, 15684397, 1113239457, 1113239460⟩,
  ⟨131072, 16178630, 16178633, 1280618735, 1280618738⟩,
  ⟨133352, 16210387, 16210390, 1292166914, 1292166917⟩,
  ⟨177827, 16736609, 16736612, 1498830996, 1498830999⟩,
  ⟨237137, 17265676, 17265679, 1738754846, 1738754849⟩,
  ⟨262144, 17449982, 17449985, 1830786392, 1830786395⟩,
  ⟨316227, 17795079, 17795082, 2016018541, 2016018544⟩,
  ⟨421696, 18325924, 18325927, 2337046887, 2337046890⟩,
  ⟨524288, 18728660, 18728663, 2613350870, 2613350873⟩,
  ⟨562341, 18857629, 18857632, 2708387053, 2708387056⟩,
  ⟨749894, 19390128, 19390131, 3137845019, 3137845022⟩,
  ⟨1000000, 19923643, 19923646, 3634705402, 3634705405⟩,
  ⟨1048576, 20011880, 20011883, 3723992674, 3723992677⟩]
def GHBounds : Prop :=
  ∀ r ∈ ghTable, (r.gLo : ℝ) / 10 ^ 6 ≤ G r.N ∧ G r.N ≤ (r.gHi : ℝ) / 10 ^ 6 ∧
    (r.hLo : ℝ) / 10 ^ 6 ≤ H r.N ∧ H r.N ≤ (r.hHi : ℝ) / 10 ^ 6
end TernaryGoldbach.RSBounds.LambdaInputs
end

section
namespace TernaryGoldbach.RSBounds.LambdaInputs.Cert
def S : Nat := 1000000000000000000000000
def S2 : Nat := 2000000000000000000000000
def R : Nat := 1000000000000000
def RR : Nat := 1000000000000000000000000000000
def SR : Nat := 1000000000000000000000000000000000000000
def TOP : Nat := 1048576
def smallPrimes : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021]
def hpList : List (Nat × Nat × Nat) := [(4, 2, 2), (8, 2, 3), (9, 3, 2), (16, 2, 4), (25, 5, 2), (27, 3, 3), (32, 2, 5), (49, 7, 2), (64, 2, 6), (81, 3, 4), (121, 11, 2), (125, 5, 3), (128, 2, 7), (169, 13, 2), (243, 3, 5), (256, 2, 8), (289, 17, 2), (343, 7, 3), (361, 19, 2), (512, 2, 9), (529, 23, 2), (625, 5, 4), (729, 3, 6), (841, 29, 2), (961, 31, 2), (1024, 2, 10), (1331, 11, 3), (1369, 37, 2), (1681, 41, 2), (1849, 43, 2), (2048, 2, 11), (2187, 3, 7), (2197, 13, 3), (2209, 47, 2), (2401, 7, 4), (2809, 53, 2), (3125, 5, 5), (3481, 59, 2), (3721, 61, 2), (4096, 2, 12), (4489, 67, 2), (4913, 17, 3), (5041, 71, 2), (5329, 73, 2), (6241, 79, 2), (6561, 3, 8), (6859, 19, 3), (6889, 83, 2), (7921, 89, 2), (8192, 2, 13), (9409, 97, 2), (10201, 101, 2), (10609, 103, 2), (11449, 107, 2), (11881, 109, 2), (12167, 23, 3), (12769, 113, 2), (14641, 11, 4), (15625, 5, 6), (16129, 127, 2), (16384, 2, 14), (16807, 7, 5), (17161, 131, 2), (18769, 137, 2), (19321, 139, 2), (19683, 3, 9), (22201, 149, 2), (22801, 151, 2), (24389, 29, 3), (24649, 157, 2), (26569, 163, 2), (27889, 167, 2), (28561, 13, 4), (29791, 31, 3), (29929, 173, 2), (32041, 179, 2), (32761, 181, 2), (32768, 2, 15), (36481, 191, 2), (37249, 193, 2), (38809, 197, 2), (39601, 199, 2), (44521, 211, 2), (49729, 223, 2), (50653, 37, 3), (51529, 227, 2), (52441, 229, 2), (54289, 233, 2), (57121, 239, 2), (58081, 241, 2), (59049, 3, 10), (63001, 251, 2), (65536, 2, 16), (66049, 257, 2), (68921, 41, 3), (69169, 263, 2), (72361, 269, 2), (73441, 271, 2), (76729, 277, 2), (78125, 5, 7), (78961, 281, 2), (79507, 43, 3), (80089, 283, 2), (83521, 17, 4), (85849, 293, 2), (94249, 307, 2), (96721, 311, 2), (97969, 313, 2), (100489, 317, 2), (103823, 47, 3), (109561, 331, 2), (113569, 337, 2), (117649, 7, 6), (120409, 347, 2), (121801, 349, 2), (124609, 353, 2), (128881, 359, 2), (130321, 19, 4), (131072, 2, 17), (134689, 367, 2), (139129, 373, 2), (143641, 379, 2), (146689, 383, 2), (148877, 53, 3), (151321, 389, 2), (157609, 397, 2), (160801, 401, 2), (161051, 11, 5), (167281, 409, 2), (175561, 419, 2), (177147, 3, 11), (177241, 421, 2), (185761, 431, 2), (187489, 433, 2), (192721, 439, 2), (196249, 443, 2), (201601, 449, 2), (205379, 59, 3), (208849, 457, 2), (212521, 461, 2), (214369, 463, 2), (218089, 467, 2), (226981, 61, 3), (229441, 479, 2), (237169, 487, 2), (241081, 491, 2), (249001, 499, 2), (253009, 503, 2), (259081, 509, 2), (262144, 2, 18), (271441, 521, 2), (273529, 523, 2), (279841, 23, 4), (292681, 541, 2), (299209, 547, 2), (300763, 67, 3), (310249, 557, 2), (316969, 563, 2), (323761, 569, 2), (326041, 571, 2), (332929, 577, 2), (344569, 587, 2), (351649, 593, 2), (357911, 71, 3), (358801, 599, 2), (361201, 601, 2), (368449, 607, 2), (371293, 13, 5), (375769, 613, 2), (380689, 617, 2), (383161, 619, 2), (389017, 73, 3), (390625, 5, 8), (398161, 631, 2), (410881, 641, 2), (413449, 643, 2), (418609, 647, 2), (426409, 653, 2), (434281, 659, 2), (436921, 661, 2), (452929, 673, 2), (458329, 677, 2), (466489, 683, 2), (477481, 691, 2), (491401, 701, 2), (493039, 79, 3), (502681, 709, 2), (516961, 719, 2), (524288, 2, 19), (528529, 727, 2), (531441, 3, 12), (537289, 733, 2), (546121, 739, 2), (552049, 743, 2), (564001, 751, 2), (571787, 83, 3), (573049, 757, 2), (579121, 761, 2), (591361, 769, 2), (597529, 773, 2), (619369, 787, 2), (635209, 797, 2), (654481, 809, 2), (657721, 811, 2), (674041, 821, 2), (677329, 823, 2), (683929, 827, 2), (687241, 829, 2), (703921, 839, 2), (704969, 89, 3), (707281, 29, 4), (727609, 853, 2), (734449, 857, 2), (737881, 859, 2), (744769, 863, 2), (769129, 877, 2), (776161, 881, 2), (779689, 883, 2), (786769, 887, 2), (822649, 907, 2), (823543, 7, 7), (829921, 911, 2), (844561, 919, 2), (863041, 929, 2), (877969, 937, 2), (885481, 941, 2), (896809, 947, 2), (908209, 953, 2), (912673, 97, 3), (923521, 31, 4), (935089, 967, 2), (942841, 971, 2), (954529, 977, 2), (966289, 983, 2), (982081, 991, 2), (994009, 997, 2), (1018081, 1009, 2), (1026169, 1013, 2), (1030301, 101, 3), (1038361, 1019, 2), (1042441, 1021, 2), (1048576, 2, 20)]
def geom (p c : Nat) : Nat := (2 ^ (c * p) - 1) / (2 ^ p - 1)
def firstMult (p L : Nat) : Nat := p * max 2 ((L + p - 1) / p)
def pat (p L B : Nat) : Nat :=
  if firstMult p L < L + B then
    2 ^ (firstMult p L - L) * geom p ((L + B - firstMult p L + p - 1) / p)
  else 0
def compMask (L B : Nat) : Nat := smallPrimes.foldr (fun p acc => pat p L B ||| acc) 0
def hpMask (L B : Nat) : Nat :=
  hpList.foldr (fun e acc => (if L ≤ e.1 ∧ e.1 < L + B then 2 ^ (e.1 - L) else 0) ||| acc) 0
def hpLookup (k : Nat) (l : List (Nat × Nat × Nat)) : Nat :=
  l.foldr (fun e r => cond (Nat.beq e.1 k) e.2.2 r) 0
def serTail (g2 D2 fuel : Nat) : Nat → Nat → Nat → Nat × Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat × Nat)
    (fun _ pn pd => (0, Nat.div (Nat.sub (Nat.add (Nat.mul S pn) pd) 1) pd))
    (fun _ ih i pn pd =>
      cond (Nat.blt (Nat.mul S pn) pd) (0, 1)
        ((fun (t : Nat) (r : Nat × Nat) => (Nat.add t r.1, Nat.add (Nat.add t 1) r.2))
          (Nat.div (Nat.mul S2 pn) (Nat.mul (Nat.add (Nat.mul 2 i) 1) pd))
          (ih (Nat.add i 1) (Nat.mul pn g2) (Nat.mul pd D2)))) fuel
def logRatio (g D : Nat) : Nat × Nat :=
  (fun (t : Nat) (r : Nat × Nat) => (Nat.add t r.1, Nat.add (Nat.add t 1) r.2))
    (Nat.div (Nat.mul S2 g) D)
    (serTail (Nat.mul g g) (Nat.mul D D) 30 1 (Nat.mul (Nat.mul g g) g) (Nat.mul (Nat.mul D D) D))
def newton (N fuel : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun x => x)
    (fun _ ih x => (fun y => cond (Nat.blt y x) (ih y) x) (Nat.div (Nat.add x (Nat.div N x)) 2)) fuel
def aBounds (lo hi : Nat) : Bool × Nat × Nat :=
  cond (Nat.ble hi S) (true, Nat.sub S hi, Nat.sub S lo)
    (cond (Nat.ble S lo) (true, Nat.sub lo S, Nat.sub hi S) (false, 0, 0))
structure State where
  n : Nat
  q : Nat
  llo : Nat
  lhi : Nat
  ahi : Nat
  glo : Nat
  ghi : Nat
  hlo : Nat
  hhi : Nat
  sq : Nat
deriving Repr
def State.beq (a b : State) : Bool :=
  Nat.beq a.n b.n && Nat.beq a.q b.q && Nat.beq a.llo b.llo && Nat.beq a.lhi b.lhi &&
    Nat.beq a.ahi b.ahi && Nat.beq a.glo b.glo && Nat.beq a.ghi b.ghi && Nat.beq a.hlo b.hlo &&
    Nat.beq a.hhi b.hhi && Nat.beq a.sq b.sq
def nextNP (s : State) (k x : Nat) : State :=
  ⟨k, s.q, s.llo, s.lhi, Nat.add s.ahi S, Nat.add s.glo (Nat.div S k),
    Nat.add s.ghi (Nat.add (Nat.div S k) 1), Nat.add s.hlo (Nat.div SR (Nat.add x 1)),
    Nat.add s.hhi (Nat.add (Nat.div SR x) 1), x⟩
def nextPP (s : State) (k x l1 l2 al ah : Nat) : State :=
  ⟨k, k, l1, l2, Nat.add s.ahi ah, Nat.add s.glo (Nat.div al k),
    Nat.add s.ghi (Nat.add (Nat.div ah k) 1), Nat.add s.hlo (Nat.div (Nat.mul al R) (Nat.add x 1)),
    Nat.add s.hhi (Nat.add (Nat.div (Nat.mul ah R) x) 1), x⟩
def commonOK (s t : State) (k x : Nat) : Bool :=
  Nat.ble 1 x && Nat.ble (Nat.mul x x) (Nat.mul k RR) &&
    Nat.ble (Nat.mul k RR) (Nat.mul (Nat.add x 1) (Nat.add x 1)) && Nat.ble k TOP &&
    Nat.ble t.ahi (Nat.mul (Nat.mul 2 s.n) S) && Nat.ble t.q k && Nat.ble t.llo t.lhi &&
    Nat.ble t.glo t.ghi && Nat.ble t.hlo t.hhi
def ppFinish (s : State) (k x l1 l2 : Nat) (a : Bool × Nat × Nat) : Option State :=
  (fun (t : State) =>
    cond (a.1 && Nat.blt s.q k && Nat.ble (Nat.mul 3 (Nat.sub k s.q)) (Nat.add k s.q) &&
        commonOK s t k x) (some t) none)
    (nextPP s k x l1 l2 a.2.1 a.2.2)
def ppLogs (s : State) (k x j : Nat) (d : Nat × Nat) : Option State :=
  (fun (l1 l2 : Nat) => ppFinish s k x l1 l2 (aBounds (Nat.div l1 j) (Nat.add (Nat.div l2 j) 1)))
    (Nat.add s.llo d.1) (Nat.add s.lhi d.2)
def stepPP (s : State) (k x j : Nat) : Option State :=
  ppLogs s k x j (logRatio (Nat.sub k s.q) (Nat.add k s.q))
def stepNP (s : State) (k x : Nat) : Option State :=
  (fun (t : State) => cond (commonOK s t k x) (some t) none) (nextNP s k x)
def stepHP (s : State) (k x j : Nat) : Option State :=
  cond (Nat.beq j 0) none (stepPP s k x j)
def advanceX (s : State) (cb hb k x : Nat) : Option State :=
  cond (Nat.beq hb 1) (stepHP s k x (hpLookup k hpList))
    (cond (Nat.beq cb 0) (stepPP s k x 1) (stepNP s k x))
def advance (s : State) (cb hb : Nat) : Option State :=
  advanceX s cb hb (Nat.add s.n 1)
    (newton (Nat.mul (Nat.add s.n 1) RR) 8 (Nat.add s.sq (Nat.add (Nat.div RR (Nat.mul 2 s.sq)) 1)))
def runSeg (fuel : Nat) : State → Nat → Nat → Option State :=
  Nat.rec (motive := fun _ => State → Nat → Nat → Option State) (fun s _ _ => some s)
    (fun _ ih s cm hm =>
      (advance s (Nat.mod cm 2) (Nat.mod hm 2)).bind (fun t => ih t (Nat.div cm 2) (Nat.div hm 2)))
    fuel
def checkSeg (a b : State) : Bool :=
  match runSeg (b.n - a.n) a (compMask (a.n + 1) (b.n - a.n)) (hpMask (a.n + 1) (b.n - a.n)) with
  | some c => c.beq b
  | none => false
def init : State := ⟨1, 1, 0, 0, 0, 0, 0, 0, 0, R⟩
end TernaryGoldbach.RSBounds.LambdaInputs.Cert
end

section
namespace TernaryGoldbach.RSBounds.LambdaInputs.Cert
def noDiv (n fuel : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun d => decide (n < d * d))
    (fun _ ih d => if n < d * d then true else (n % d != 0) && ih (d + 1)) fuel
theorem noDiv_sound (n : Nat) :
    ∀ fuel d, noDiv n fuel d = true → ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro fuel
  induction fuel with
  | zero =>
    intro d h m hdm hmn _
    have h' : n < d * d := by simpa [noDiv] using h
    have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
    omega
  | succ f ih =>
    intro d h m hdm hmn hmd
    have hstep : noDiv n (f + 1) d =
        (if n < d * d then true else (n % d != 0) && noDiv n f (d + 1)) := rfl
    rw [hstep] at h
    by_cases hlt : n < d * d
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · simp only [hlt, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hdm with rfl | hlt'
      · exact h.1 (Nat.mod_eq_zero_of_dvd hmd)
      · exact ih (d + 1) h.2 m hlt' hmn hmd
theorem noDiv_complete (n : Nat) (hn : n.Prime) :
    ∀ fuel d, 2 ≤ d → n < (d + fuel) * (d + fuel) → noDiv n fuel d = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ h
    simpa [noDiv] using h
  | succ f ih =>
    intro d hd h
    have hstep : noDiv n (f + 1) d =
        (if n < d * d then true else (n % d != 0) && noDiv n f (d + 1)) := rfl
    rw [hstep]
    by_cases hlt : n < d * d
    · simp only [hlt, ↓reduceIte]
    · simp only [hlt, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine ⟨?_, ih (d + 1) (by omega) (by rw [show d + 1 + f = d + (f + 1) by omega]; exact h)⟩
      intro hmod
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases (Nat.dvd_prime hn).1 hdvd with h1 | h1
      · omega
      · subst h1
        have : d < d * d := by nlinarith
        omega
def isPrimeTD (n : Nat) : Bool := decide (2 ≤ n) && noDiv n 40 2
theorem isPrimeTD_iff (n : Nat) (hn : n < 42 * 42) : isPrimeTD n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrimeTD, Bool.and_eq_true, decide_eq_true_eq] at h
    by_contra hp
    have hn0 : 0 < n := by omega
    have hn1 : n ≠ 1 := by omega
    have hm := Nat.minFac_prime hn1
    have hsq := Nat.minFac_sq_le_self hn0 hp
    exact noDiv_sound n 40 2 h.2 n.minFac hm.two_le (by nlinarith) (Nat.minFac_dvd n)
  · intro hp
    simp only [isPrimeTD, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hp.two_le, noDiv_complete n hp 40 2 le_rfl (by omega)⟩
def smallPrimesSound : Bool := smallPrimes.all isPrimeTD
def smallPrimesComplete : Bool :=
  (List.range 1025).all (fun n => !isPrimeTD n || smallPrimes.contains n)
theorem smallPrimesSound_eq : smallPrimesSound = true := by decide +kernel
theorem smallPrimesComplete_eq : smallPrimesComplete = true := by decide +kernel
theorem prime_of_mem_smallPrimes {p : Nat} (hp : p ∈ smallPrimes) : p.Prime := by
  have h := smallPrimesSound_eq
  simp only [smallPrimesSound, List.all_eq_true] at h
  have hle : p ≤ 1021 := by
    have : ∀ x ∈ smallPrimes, x ≤ 1021 := by decide +kernel
    exact this p hp
  exact (isPrimeTD_iff p (by omega)).1 (h p hp)
theorem mem_smallPrimes_of_prime {p : Nat} (hp : p.Prime) (hle : p ≤ 1024) : p ∈ smallPrimes := by
  have h := smallPrimesComplete_eq
  simp only [smallPrimesComplete, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_eq_eq_not, Bool.not_true, List.contains_iff_mem] at h
  rcases h p (by omega) with h1 | h1
  · rw [(isPrimeTD_iff p (by omega)).2 hp] at h1
    exact absurd h1 (by decide)
  · exact h1
def hpListSound : Bool :=
  hpList.all (fun e => smallPrimes.contains e.2.1 && Nat.beq (e.2.1 ^ e.2.2) e.1 && Nat.ble 1 e.2.2)
def hpListComplete : Bool :=
  smallPrimes.all (fun p => (List.range 21).all (fun j =>
    decide (j < 2) || decide (TOP < p ^ j) || hpList.any (fun e => Nat.beq e.1 (p ^ j))))
theorem hpListSound_eq : hpListSound = true := by decide +kernel
theorem hpListComplete_eq : hpListComplete = true := by decide +kernel
theorem hpList_sound {e : Nat × Nat × Nat} (he : e ∈ hpList) :
    e.2.1.Prime ∧ e.2.1 ^ e.2.2 = e.1 ∧ 1 ≤ e.2.2 := by
  have h := hpListSound_eq
  simp only [hpListSound, List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem,
    Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h e he
  exact ⟨prime_of_mem_smallPrimes h1, h2, h3⟩
theorem hpList_complete {p j : Nat} (hp : p.Prime) (hj : 2 ≤ j) (hle : p ^ j ≤ TOP) :
    ∃ e ∈ hpList, e.1 = p ^ j := by
  have hTOP : TOP = 2 ^ 20 := rfl
  have hp2 := hp.two_le
  have hj20 : j < 21 := by
    by_contra hc
    have : 2 ^ 21 ≤ p ^ j :=
      (Nat.pow_le_pow_left hp2 21).trans (Nat.pow_le_pow_right (by omega) (by omega))
    rw [hTOP] at hle
    omega
  have hp1024 : p ≤ 1024 := by
    have : p ^ 2 ≤ p ^ j := Nat.pow_le_pow_right (by omega) hj
    rw [hTOP] at hle
    nlinarith
  have hmem := mem_smallPrimes_of_prime hp hp1024
  have h := hpListComplete_eq
  simp only [hpListComplete, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true, Nat.beq_eq] at h
  rcases h p hmem j hj20 with (h1 | h1) | ⟨e, he, h1⟩
  · omega
  · omega
  · exact ⟨e, he, h1⟩
end TernaryGoldbach.RSBounds.LambdaInputs.Cert
end

section
namespace TernaryGoldbach.RSBounds.LambdaInputs.Cert
def geomR (p : Nat) : Nat → Nat
  | 0 => 0
  | c + 1 => 2 ^ p * geomR p c + 1
theorem geomR_mul (p : Nat) : ∀ c, (2 ^ p - 1) * geomR p c + 1 = 2 ^ (c * p)
  | 0 => by simp [geomR]
  | c + 1 => by
    have ih := geomR_mul p c
    have hu : 2 ^ p = (2 ^ p - 1) + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
    calc (2 ^ p - 1) * geomR p (c + 1) + 1 = (2 ^ p - 1) * (2 ^ p * geomR p c + 1) + 1 := rfl
      _ = 2 ^ p * ((2 ^ p - 1) * geomR p c + 1) := by
          generalize 2 ^ p - 1 = v at hu ⊢
          rw [hu]; ring
      _ = 2 ^ p * 2 ^ (c * p) := by rw [ih]
      _ = 2 ^ ((c + 1) * p) := by rw [← pow_add]; ring_nf
theorem geom_eq (p c : Nat) (hp : 1 ≤ p) : geom p c = geomR p c := by
  have h := geomR_mul p c
  have hpos : 0 < 2 ^ p - 1 := by
    have : 2 ≤ 2 ^ p := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
    omega
  unfold geom
  rw [show 2 ^ (c * p) - 1 = (2 ^ p - 1) * geomR p c by omega]
  exact Nat.mul_div_cancel_left _ hpos
theorem testBit_geomR (p : Nat) (hp : 1 ≤ p) :
    ∀ c i, (geomR p c).testBit i = true ↔ p ∣ i ∧ i / p < c
  | 0, i => by simp [geomR]
  | c + 1, i => by
    have ih := testBit_geomR p hp c
    have h1 : 1 < 2 ^ p := Nat.one_lt_two_pow (by omega)
    show (2 ^ p * geomR p c + 1).testBit i = true ↔ _
    rw [Nat.testBit_two_pow_mul_add _ h1]
    by_cases hi : i < p
    · simp only [hi, ↓reduceIte, Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro rfl; simp
      · rintro ⟨hd, _⟩
        exact Nat.eq_zero_of_dvd_of_lt hd hi
    · simp only [hi, ↓reduceIte]
      rw [ih]
      have hpi : p ≤ i := by omega
      have e : i = (i - p) + p := by omega
      have hdiv : i / p = (i - p) / p + 1 := by
        conv_lhs => rw [e]
        exact Nat.add_div_right _ (by omega)
      constructor
      · rintro ⟨hd, hlt⟩
        refine ⟨?_, by omega⟩
        rw [e]; exact Nat.dvd_add hd (dvd_refl p)
      · rintro ⟨hd, hlt⟩
        refine ⟨?_, by omega⟩
        rw [e] at hd
        exact (Nat.dvd_add_right (dvd_refl p)).1 (by simpa [add_comm] using hd)
theorem firstMult_ge (p L : Nat) (hp : 1 ≤ p) : L ≤ firstMult p L := by
  unfold firstMult
  have h1 := Nat.div_add_mod (L + p - 1) p
  have h2 := Nat.mod_lt (L + p - 1) (show 0 < p by omega)
  have h3 : p * ((L + p - 1) / p) ≤ p * max 2 ((L + p - 1) / p) :=
    Nat.mul_le_mul_left _ (le_max_right _ _)
  generalize (L + p - 1) / p = Q at h1 h2 h3
  generalize p * Q = M at h1 h2 h3
  omega
theorem two_mul_le_firstMult (p L : Nat) : 2 * p ≤ firstMult p L := by
  unfold firstMult
  calc 2 * p = p * 2 := by ring
    _ ≤ p * max 2 ((L + p - 1) / p) := Nat.mul_le_mul_left _ (le_max_left _ _)
theorem dvd_firstMult (p L : Nat) : p ∣ firstMult p L := Dvd.intro _ rfl
theorem firstMult_le (p L k : Nat) (hp : 1 ≤ p) (hdvd : p ∣ k) (h2 : 2 * p ≤ k) (hL : L ≤ k) :
    firstMult p L ≤ k := by
  obtain ⟨m, rfl⟩ := hdvd
  unfold firstMult
  apply Nat.mul_le_mul_left
  apply max_le
  · by_contra hc
    have : m ≤ 1 := by omega
    have : p * m ≤ p * 1 := Nat.mul_le_mul_left _ this
    omega
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have : p * m + p = (m + 1) * p := by ring
    show L + p - 1 < (m + 1) * p
    omega
theorem testBit_pat (p L B i : Nat) (hp : 1 ≤ p) :
    (pat p L B).testBit i = true ↔
      firstMult p L < L + B ∧ firstMult p L - L ≤ i ∧ p ∣ (i - (firstMult p L - L)) ∧
        (i - (firstMult p L - L)) / p < (L + B - firstMult p L + p - 1) / p := by
  unfold pat
  by_cases hf : firstMult p L < L + B
  · simp only [hf, ↓reduceIte, true_and]
    rw [Nat.testBit_two_pow_mul, geom_eq p _ hp]
    simp only [Bool.and_eq_true, decide_eq_true_eq, testBit_geomR p hp]
  · simp [hf]
theorem testBit_foldr_or {α : Type} (l : List α) (f : α → Nat) (i : Nat) :
    (l.foldr (fun a acc => f a ||| acc) 0).testBit i = true ↔ ∃ a ∈ l, (f a).testBit i = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih]
    simp
theorem testBit_compMask (L B i : Nat) :
    (compMask L B).testBit i = true ↔ ∃ p ∈ smallPrimes, (pat p L B).testBit i = true :=
  testBit_foldr_or smallPrimes (fun p => pat p L B) i
theorem compMask_bit_of_dvd {L B p k : Nat} (hp : p ∈ smallPrimes) (hdvd : p ∣ k)
    (h2 : 2 * p ≤ k) (hL : L ≤ k) (hB : k < L + B) : (compMask L B).testBit (k - L) = true := by
  rw [testBit_compMask]
  refine ⟨p, hp, ?_⟩
  have hp1 : 1 ≤ p := (prime_of_mem_smallPrimes hp).one_lt.le
  have hf := firstMult_le p L k hp1 hdvd h2 hL
  have hfL := firstMult_ge p L hp1
  rw [testBit_pat p L B _ hp1]
  have e : k - L - (firstMult p L - L) = k - firstMult p L := by omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [e]; exact Nat.dvd_sub hdvd (dvd_firstMult p L)
  · rw [e, Nat.div_lt_iff_lt_mul (by omega)]
    have h1 := Nat.div_add_mod (L + B - firstMult p L + p - 1) p
    have h2 := Nat.mod_lt (L + B - firstMult p L + p - 1) (show 0 < p by omega)
    have hm : (L + B - firstMult p L + p - 1) / p * p = p * ((L + B - firstMult p L + p - 1) / p) :=
      by ring
    rw [hm]
    generalize (L + B - firstMult p L + p - 1) / p = Q at h1 h2 ⊢
    generalize p * Q = M at h1 h2 ⊢
    omega
theorem dvd_of_compMask_bit {L B i : Nat} (h : (compMask L B).testBit i = true) :
    ∃ p ∈ smallPrimes, p ∣ L + i ∧ 2 * p ≤ L + i := by
  rw [testBit_compMask] at h
  obtain ⟨p, hp, hb⟩ := h
  have hp1 : 1 ≤ p := (prime_of_mem_smallPrimes hp).one_lt.le
  rw [testBit_pat p L B _ hp1] at hb
  obtain ⟨_, h1, h2, _⟩ := hb
  have hfL := firstMult_ge p L hp1
  have h2p := two_mul_le_firstMult p L
  refine ⟨p, hp, ?_, by omega⟩
  have e : L + i = firstMult p L + (i - (firstMult p L - L)) := by omega
  rw [e]
  exact Nat.dvd_add (dvd_firstMult p L) h2
theorem hpMask_bit {L B : Nat} {e : Nat × Nat × Nat} (he : e ∈ hpList) (hL : L ≤ e.1)
    (hB : e.1 < L + B) : (hpMask L B).testBit (e.1 - L) = true := by
  unfold hpMask
  rw [testBit_foldr_or hpList (fun e => if L ≤ e.1 ∧ e.1 < L + B then 2 ^ (e.1 - L) else 0)]
  refine ⟨e, he, ?_⟩
  simp only [hL, hB, and_self, ↓reduceIte, Nat.testBit_two_pow, decide_true]
theorem prime_of_compMask_bit_false {L B i : Nat} (hk2 : 2 ≤ L + i) (hkT : L + i ≤ TOP)
    (hiB : i < B) (h : (compMask L B).testBit i = false) : (L + i).Prime := by
  by_contra hnp
  set k := L + i with hk
  have hk0 : 0 < k := by omega
  have hk1 : k ≠ 1 := by omega
  have hm := Nat.minFac_prime hk1
  have hsq := Nat.minFac_sq_le_self hk0 hnp
  have hm2 := hm.two_le
  have hTOP : TOP = 1048576 := rfl
  have hle : k.minFac ≤ 1024 := by
    rw [hTOP] at hkT
    nlinarith
  have hmem := mem_smallPrimes_of_prime hm hle
  have h2 : 2 * k.minFac ≤ k := by nlinarith
  have hbit := compMask_bit_of_dvd (L := L) (B := B) hmem (Nat.minFac_dvd k) h2 (by omega) (by omega)
  rw [show k - L = i by omega, h] at hbit
  exact absurd hbit (by decide)
theorem not_isPrimePow_of_bits {L B i : Nat} (hiB : i < B) (hkT : L + i ≤ TOP)
    (hc : (compMask L B).testBit i = true) (hh : (hpMask L B).testBit i = false) :
    ¬ IsPrimePow (L + i) := by
  obtain ⟨p, hp, hdvd, h2⟩ := dvd_of_compMask_bit hc
  have hpp := prime_of_mem_smallPrimes hp
  rw [isPrimePow_nat_iff]
  rintro ⟨r, j, hr, hj, hrj⟩
  have hpr : p = r := (Nat.prime_dvd_prime_iff_eq hpp hr).1 (hpp.dvd_of_dvd_pow (hrj ▸ hdvd))
  subst hpr
  rcases Nat.lt_or_ge j 2 with hj1 | hj2
  · have : j = 1 := by omega
    subst this
    have := hpp.two_le
    simp at hrj
    omega
  · obtain ⟨e, he, he1⟩ := hpList_complete hr hj2 (hrj ▸ hkT)
    have hbit := hpMask_bit (L := L) (B := B) he (by omega) (by omega)
    rw [he1, hrj, show L + i - L = i by omega, hh] at hbit
    exact absurd hbit (by decide)
def MaskFacts (cm hm k : Nat) : Prop :=
  k ≤ TOP → (cm % 2 = 0 → k.Prime) ∧ (cm % 2 ≠ 0 → hm % 2 ≠ 1 → ¬ IsPrimePow k)
theorem maskFacts_seg (L B i : Nat) (hL : 2 ≤ L) (hi : i < B) :
    MaskFacts (compMask L B / 2 ^ i) (hpMask L B / 2 ^ i) (L + i) := by
  intro hkT
  constructor
  · intro h0
    apply prime_of_compMask_bit_false (by omega) hkT hi
    rw [Nat.testBit_eq_decide_div_mod_eq, h0]; decide
  · intro hc hh
    apply not_isPrimePow_of_bits hi hkT
    · rw [Nat.testBit_eq_decide_div_mod_eq]
      simp only [decide_eq_true_eq]
      omega
    · rw [Nat.testBit_eq_decide_div_mod_eq]
      simp only [decide_eq_false_iff_not]
      exact hh
end TernaryGoldbach.RSBounds.LambdaInputs.Cert
end

section
namespace TernaryGoldbach.RSBounds.LambdaInputs.Cert
open Real
noncomputable def lterm (x : ℝ) (i : ℕ) : ℝ := 2 * (1 / (2 * i + 1)) * x ^ (2 * i + 1)
noncomputable def ltail (x : ℝ) (i : ℕ) : ℝ := ∑' t, lterm x (t + i)
theorem lterm_nonneg {x : ℝ} (hx : 0 ≤ x) (i : ℕ) : 0 ≤ lterm x i := by
  unfold lterm; positivity
theorem lterm_hasSum {x : ℝ} (hx : |x| < 1) : HasSum (lterm x) (log (1 + x) - log (1 - x)) :=
  hasSum_log_sub_log_of_abs_lt_one hx
theorem lterm_summable_shift {x : ℝ} (hx : |x| < 1) (i : ℕ) :
    Summable (fun t => lterm x (t + i)) :=
  (summable_nat_add_iff i).2 (lterm_hasSum hx).summable
theorem ltail_zero {x : ℝ} (hx : |x| < 1) : ltail x 0 = log (1 + x) - log (1 - x) := by
  simp only [ltail, add_zero]
  exact (lterm_hasSum hx).tsum_eq
theorem ltail_succ {x : ℝ} (hx : |x| < 1) (i : ℕ) : ltail x i = lterm x i + ltail x (i + 1) := by
  unfold ltail
  rw [(lterm_summable_shift hx i).tsum_eq_zero_add]
  simp only [zero_add]
  congr 1
  apply tsum_congr
  intro t
  congr 1
  ring
theorem ltail_nonneg {x : ℝ} (hx0 : 0 ≤ x) (i : ℕ) : 0 ≤ ltail x i :=
  tsum_nonneg (fun _ => lterm_nonneg hx0 _)
theorem ltail_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 3) {i : ℕ} (hi : 1 ≤ i) :
    ltail x i ≤ x ^ (2 * i + 1) := by
  have hxabs : |x| < 1 := by rw [abs_of_nonneg hx0]; linarith
  have hx2 : x ^ 2 < 1 := by nlinarith
  have hx2' : 0 ≤ x ^ 2 := by positivity
  set c : ℝ := 2 * (1 / (2 * (i : ℝ) + 1)) * x ^ (2 * i + 1) with hc
  have hterm : ∀ t : ℕ, lterm x (t + i) ≤ c * (x ^ 2) ^ t := by
    intro t
    unfold lterm
    have h1 : 1 / (2 * ((t + i : ℕ) : ℝ) + 1) ≤ 1 / (2 * (i : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      push_cast; linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
    have h2 : x ^ (2 * (t + i) + 1) = x ^ (2 * i + 1) * (x ^ 2) ^ t := by
      rw [← pow_mul, ← pow_add]; ring_nf
    rw [h2, hc]
    have : 0 ≤ x ^ (2 * i + 1) * (x ^ 2) ^ t := by positivity
    calc 2 * (1 / (2 * ((t + i : ℕ) : ℝ) + 1)) * (x ^ (2 * i + 1) * (x ^ 2) ^ t)
        ≤ 2 * (1 / (2 * (i : ℝ) + 1)) * (x ^ (2 * i + 1) * (x ^ 2) ^ t) := by gcongr
      _ = 2 * (1 / (2 * (i : ℝ) + 1)) * x ^ (2 * i + 1) * (x ^ 2) ^ t := by ring
  have hsum : Summable (fun t : ℕ => c * (x ^ 2) ^ t) :=
    (summable_geometric_of_lt_one hx2' hx2).mul_left c
  calc ltail x i ≤ ∑' t : ℕ, c * (x ^ 2) ^ t :=
        Summable.tsum_le_tsum hterm (lterm_summable_shift hxabs i) hsum
    _ = c * (1 - x ^ 2)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hx2' hx2]
    _ ≤ x ^ (2 * i + 1) := by
        have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
        have hxp : 0 ≤ x ^ (2 * i + 1) := by positivity
        have h1x : 8 / 9 ≤ 1 - x ^ 2 := by nlinarith
        have hinv : (1 - x ^ 2)⁻¹ ≤ 9 / 8 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        have hfrac : 2 * (1 / (2 * (i : ℝ) + 1)) ≤ 2 / 3 := by
          rw [mul_one_div]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        rw [hc]
        calc 2 * (1 / (2 * (i : ℝ) + 1)) * x ^ (2 * i + 1) * (1 - x ^ 2)⁻¹
            ≤ 2 / 3 * x ^ (2 * i + 1) * (9 / 8) := by
              gcongr
          _ ≤ x ^ (2 * i + 1) := by nlinarith
theorem cast_div_le' (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := Nat.cast_div_le
theorem le_cast_div_add_one (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ ((a / b + 1 : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := a) hb
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have : (a : ℝ) < ((a / b) * b + b : ℕ) := by exact_mod_cast h
  push_cast at this ⊢
  nlinarith
theorem le_cast_ceil_div (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  have h3 : a ≤ b * ((a + b - 1) / b) := by
    generalize (a + b - 1) / b = Q at h1 h2 ⊢
    generalize b * Q = M at h1 h2 ⊢
    omega
  have : (a : ℝ) ≤ (b * ((a + b - 1) / b) : ℕ) := by exact_mod_cast h3
  push_cast at this
  linarith
theorem serTail_zero (g2 D2 i pn pd : ℕ) :
    serTail g2 D2 0 i pn pd = (0, (S * pn + pd - 1) / pd) := rfl
theorem serTail_succ (g2 D2 f i pn pd : ℕ) :
    serTail g2 D2 (f + 1) i pn pd =
      cond (Nat.blt (S * pn) pd) (0, 1)
        (S2 * pn / ((2 * i + 1) * pd) + (serTail g2 D2 f (i + 1) (pn * g2) (pd * D2)).1,
          S2 * pn / ((2 * i + 1) * pd) + 1 + (serTail g2 D2 f (i + 1) (pn * g2) (pd * D2)).2) :=
  rfl
theorem S_pos : (0 : ℝ) < (S : ℕ) := by norm_num [S]
theorem S2_eq : (S2 : ℕ) = 2 * S := by norm_num [S, S2]
theorem S_mul_lterm (g D : ℕ) (hD : 0 < D) (i : ℕ) :
    (S : ℝ) * lterm ((g : ℝ) / D) i = ((S2 * g ^ (2 * i + 1) : ℕ) : ℝ) / (((2 * i + 1) * D ^ (2 * i + 1) : ℕ) : ℝ) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  unfold lterm
  rw [S2_eq]
  push_cast
  rw [div_pow]
  field_simp
theorem serTail_sound (g D : ℕ) (hD : 0 < D) (hg3 : 3 * g ≤ D) :
    ∀ fuel i, 1 ≤ i →
      ((serTail (g * g) (D * D) fuel i (g ^ (2 * i + 1)) (D ^ (2 * i + 1))).1 : ℝ) ≤
          (S : ℝ) * ltail ((g : ℝ) / D) i ∧
        (S : ℝ) * ltail ((g : ℝ) / D) i ≤
          (serTail (g * g) (D * D) fuel i (g ^ (2 * i + 1)) (D ^ (2 * i + 1))).2 := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hx0 : (0 : ℝ) ≤ (g : ℝ) / D := by positivity
  have hx3 : (g : ℝ) / D ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hD' (by norm_num)]
    have : ((3 * g : ℕ) : ℝ) ≤ D := by exact_mod_cast hg3
    push_cast at this; linarith
  have hxabs : |(g : ℝ) / D| < 1 := by rw [abs_of_nonneg hx0]; linarith
  have hpow : ∀ i : ℕ, ((g : ℝ) / D) ^ (2 * i + 1) =
      ((g ^ (2 * i + 1) : ℕ) : ℝ) / ((D ^ (2 * i + 1) : ℕ) : ℝ) := by
    intro i; push_cast; rw [div_pow]
  have htail_le : ∀ i, 1 ≤ i → (S : ℝ) * ltail ((g : ℝ) / D) i ≤
      ((S * g ^ (2 * i + 1) : ℕ) : ℝ) / ((D ^ (2 * i + 1) : ℕ) : ℝ) := by
    intro i hi
    have h := ltail_le hx0 hx3 hi
    rw [hpow] at h
    have hS := S_pos
    calc (S : ℝ) * ltail ((g : ℝ) / D) i ≤ (S : ℝ) * (((g ^ (2 * i + 1) : ℕ) : ℝ) /
          ((D ^ (2 * i + 1) : ℕ) : ℝ)) := by gcongr
      _ = ((S * g ^ (2 * i + 1) : ℕ) : ℝ) / ((D ^ (2 * i + 1) : ℕ) : ℝ) := by
          push_cast; ring
  intro fuel
  induction fuel with
  | zero =>
    intro i hi
    rw [serTail_zero]
    refine ⟨?_, ?_⟩
    · simp only [Nat.cast_zero]
      exact mul_nonneg S_pos.le (ltail_nonneg hx0 i)
    · refine (htail_le i hi).trans ?_
      exact le_cast_ceil_div _ _ (by positivity)
  | succ f ih =>
    intro i hi
    rw [serTail_succ]
    have hpd : 0 < D ^ (2 * i + 1) := by positivity
    cases hb : Nat.blt (S * g ^ (2 * i + 1)) (D ^ (2 * i + 1)) with
    | true =>
      simp only [Bool.cond_true, Nat.cast_zero, Nat.cast_one]
      refine ⟨mul_nonneg S_pos.le (ltail_nonneg hx0 i), ?_⟩
      have hlt : S * g ^ (2 * i + 1) < D ^ (2 * i + 1) := by simpa [Nat.blt_eq] using hb
      refine (htail_le i hi).trans ?_
      rw [div_le_one (by exact_mod_cast hpd)]
      exact_mod_cast hlt.le
    | false =>
      simp only [Bool.cond_false]
      have hrec := ih (i + 1) (by omega)
      have e1 : g ^ (2 * i + 1) * (g * g) = g ^ (2 * (i + 1) + 1) := by ring
      have e2 : D ^ (2 * i + 1) * (D * D) = D ^ (2 * (i + 1) + 1) := by ring
      rw [e1, e2]
      have hsplit : (S : ℝ) * ltail ((g : ℝ) / D) i =
          (S : ℝ) * lterm ((g : ℝ) / D) i + (S : ℝ) * ltail ((g : ℝ) / D) (i + 1) := by
        rw [ltail_succ hxabs i]; ring
      have hterm := S_mul_lterm g D hD i
      have hden : 0 < (2 * i + 1) * D ^ (2 * i + 1) := by positivity
      have hlo := cast_div_le' (S2 * g ^ (2 * i + 1)) ((2 * i + 1) * D ^ (2 * i + 1))
      have hhi := le_cast_div_add_one (S2 * g ^ (2 * i + 1)) ((2 * i + 1) * D ^ (2 * i + 1)) hden
      rw [hsplit, hterm]
      constructor
      · push_cast at hlo hrec ⊢
        linarith [hrec.1]
      · push_cast at hhi hrec ⊢
        linarith [hrec.2]
theorem logRatio_eq (g D : ℕ) :
    logRatio g D = (S2 * g / D + (serTail (g * g) (D * D) 30 1 (g * g * g) (D * D * D)).1,
      S2 * g / D + 1 + (serTail (g * g) (D * D) 30 1 (g * g * g) (D * D * D)).2) := rfl
theorem logRatio_sound (k q : ℕ) (hq : 0 < q) (hqk : q < k) (h3 : 3 * (k - q) ≤ k + q) :
    ((logRatio (k - q) (k + q)).1 : ℝ) ≤ (S : ℝ) * (log k - log q) ∧
      (S : ℝ) * (log k - log q) ≤ (logRatio (k - q) (k + q)).2 := by
  obtain ⟨g, hg⟩ : ∃ g, g = k - q := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D, D = k + q := ⟨_, rfl⟩
  rw [← hg, ← hDdef]
  rw [← hg, ← hDdef] at h3
  have hD : 0 < D := by omega
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hx0 : (0 : ℝ) ≤ (g : ℝ) / D := by positivity
  have hx3 : (g : ℝ) / D ≤ 1 / 3 := by
    rw [div_le_div_iff₀ hD' (by norm_num)]
    have : ((3 * g : ℕ) : ℝ) ≤ D := by exact_mod_cast h3
    push_cast at this; linarith
  have hxabs : |(g : ℝ) / D| < 1 := by rw [abs_of_nonneg hx0]; linarith
  have hgk : (g : ℝ) = k - q := by rw [hg]; push_cast [hqk.le]; ring
  have hDk : (D : ℝ) = k + q := by rw [hDdef]; push_cast; ring
  have h1 : 1 + (g : ℝ) / D = 2 * k / D := by
    field_simp; rw [hgk, hDk]; ring
  have h2 : 1 - (g : ℝ) / D = 2 * q / D := by
    field_simp; rw [hgk, hDk]; ring
  have hlog : log k - log q = ltail ((g : ℝ) / D) 0 := by
    rw [ltail_zero hxabs, h1, h2, log_div (by positivity) hD'.ne', log_div (by positivity) hD'.ne',
      log_mul (by norm_num) hk'.ne', log_mul (by norm_num) hq'.ne']
    ring
  rw [hlog, ltail_succ hxabs 0, logRatio_eq]
  have hrec := serTail_sound g D hD h3 30 1 le_rfl
  have e1 : g ^ (2 * 1 + 1) = g * g * g := by ring
  have e2 : D ^ (2 * 1 + 1) = D * D * D := by ring
  rw [e1, e2] at hrec
  have hterm := S_mul_lterm g D hD 0
  simp only [mul_zero, zero_add, pow_one, one_mul] at hterm
  have hlo := cast_div_le' (S2 * g) D
  have hhi := le_cast_div_add_one (S2 * g) D hD
  dsimp only
  rw [mul_add, hterm]
  constructor
  · push_cast at hlo hrec ⊢
    linarith [hrec.1]
  · push_cast at hhi hrec ⊢
    linarith [hrec.2]
end TernaryGoldbach.RSBounds.LambdaInputs.Cert
end

section
namespace TernaryGoldbach.RSBounds.LambdaInputs.Cert
open scoped ArithmeticFunction.vonMangoldt
open Real
noncomputable def Asum (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc 2 n, |Λ k - 1|
structure Inv (s : State) : Prop where
  n_pos : 1 ≤ s.n
  n_le : s.n ≤ TOP
  q_pos : 1 ≤ s.q
  q_le : s.q ≤ s.n
  llo : (s.llo : ℝ) ≤ S * log s.q
  lhi : (S : ℝ) * log s.q ≤ s.lhi
  ahi : (S : ℝ) * Asum s.n ≤ s.ahi
  hist : ∀ m, 1 ≤ m → m ≤ s.n → Asum m ≤ 2 * ((m : ℝ) - 1)
  glo : (s.glo : ℝ) ≤ S * G s.n
  ghi : (S : ℝ) * G s.n ≤ s.ghi
  hlo : (s.hlo : ℝ) ≤ S * H s.n
  hhi : (S : ℝ) * H s.n ≤ s.hhi
theorem div_raw (x y : ℕ) : Nat.div x y = x / y := rfl
theorem mod_raw (x y : ℕ) : Nat.mod x y = x % y := rfl
theorem S_eq : S = 10 ^ 24 := by norm_num [S]
theorem R_eq : R = 10 ^ 15 := by norm_num [R]
theorem RR_eq : RR = R * R := by norm_num [R, RR]
theorem SR_eq : SR = S * R := by norm_num [S, R, SR]
theorem Asum_succ (n : ℕ) (hn : 1 ≤ n) : Asum (n + 1) = Asum n + |Λ (n + 1) - 1| :=
  Finset.sum_Icc_succ_top (by omega) _
theorem G_succ (n : ℕ) (hn : 1 ≤ n) :
    G (n + 1) = G n + |Λ (n + 1) - 1| / ((n + 1 : ℕ) : ℝ) :=
  Finset.sum_Icc_succ_top (by omega) _
theorem H_succ (n : ℕ) (hn : 1 ≤ n) :
    H (n + 1) = H n + |Λ (n + 1) - 1| / Real.sqrt ((n + 1 : ℕ) : ℝ) :=
  Finset.sum_Icc_succ_top (by omega) _
theorem sqrt_bounds (k x : ℕ) (hx : 1 ≤ x) (h1 : x * x ≤ k * RR) (h2 : k * RR ≤ (x + 1) * (x + 1)) :
    (R : ℝ) / (x + 1) ≤ 1 / Real.sqrt k ∧ 1 / Real.sqrt k ≤ (R : ℝ) / x := by
  have hR : (0 : ℝ) < R := by norm_num [R]
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1' : (x : ℝ) ^ 2 ≤ k * (R : ℝ) ^ 2 := by
    have : ((x * x : ℕ) : ℝ) ≤ ((k * (R * R) : ℕ) : ℝ) := by rw [← RR_eq]; exact_mod_cast h1
    push_cast at this; nlinarith
  have h2' : (k : ℝ) * (R : ℝ) ^ 2 ≤ ((x : ℝ) + 1) ^ 2 := by
    have : ((k * (R * R) : ℕ) : ℝ) ≤ (((x + 1) * (x + 1) : ℕ) : ℝ) := by
      rw [← RR_eq]; exact_mod_cast h2
    push_cast at this; nlinarith
  have e : Real.sqrt ((k : ℝ) * (R : ℝ) ^ 2) = R * Real.sqrt k := by
    rw [Real.sqrt_mul hk0, Real.sqrt_sq hR.le]; ring
  have hA : (x : ℝ) ≤ R * Real.sqrt k := by
    rw [← e]; exact (Real.le_sqrt' (by linarith)).2 h1'
  have hB : (R : ℝ) * Real.sqrt k ≤ x + 1 := by
    rw [← e]; exact Real.sqrt_le_iff.2 ⟨by positivity, h2'⟩
  have hk1 : (1 : ℝ) ≤ k := by
    by_contra hc
    rw [not_le] at hc
    have hk00 : k = 0 := by
      have : (k : ℝ) < 1 := hc
      exact_mod_cast (show k < 1 by exact_mod_cast this) |> Nat.lt_one_iff.1
    subst hk00
    simp at h1'
    nlinarith
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 (by linarith)
  constructor
  · rw [div_le_div_iff₀ (by linarith) hsk]; linarith
  · rw [div_le_div_iff₀ hsk (by linarith)]; linarith
theorem update_sums (s : State) (k x al ah : ℕ) (hs : Inv s) (hk : k = s.n + 1)
    (hαl : (al : ℝ) ≤ S * |Λ k - 1|) (hαh : (S : ℝ) * |Λ k - 1| ≤ ah)
    (hx1 : 1 ≤ x) (hxx : x * x ≤ k * RR) (hxk : k * RR ≤ (x + 1) * (x + 1))
    (hA : s.ahi + ah ≤ 2 * s.n * S) :
    (S : ℝ) * Asum k ≤ ((s.ahi + ah : ℕ) : ℝ) ∧
      (∀ m, 1 ≤ m → m ≤ k → Asum m ≤ 2 * ((m : ℝ) - 1)) ∧
      ((s.glo + al / k : ℕ) : ℝ) ≤ S * G k ∧ (S : ℝ) * G k ≤ ((s.ghi + (ah / k + 1) : ℕ) : ℝ) ∧
      ((s.hlo + al * R / (x + 1) : ℕ) : ℝ) ≤ S * H k ∧
      (S : ℝ) * H k ≤ ((s.hhi + (ah * R / x + 1) : ℕ) : ℝ) := by
  have hn := hs.n_pos
  subst hk
  have hS := S_pos
  have hk0 : (0 : ℝ) < ((s.n + 1 : ℕ) : ℝ) := by positivity
  have hα0 : (0 : ℝ) ≤ |Λ (s.n + 1) - 1| := abs_nonneg _
  set α := |Λ (s.n + 1) - 1| with hα
  obtain ⟨hsl, hsh⟩ := sqrt_bounds (s.n + 1) x hx1 hxx hxk
  have hsq0 : 0 < Real.sqrt ((s.n + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 hk0
  have hAk : (S : ℝ) * Asum (s.n + 1) ≤ ((s.ahi + ah : ℕ) : ℝ) := by
    rw [Asum_succ s.n hn]; push_cast; nlinarith [hs.ahi]
  refine ⟨hAk, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm1 hm
    rcases Nat.lt_or_ge m (s.n + 1) with hlt | hge
    · exact hs.hist m hm1 (by omega)
    · have hm' : m = s.n + 1 := by omega
      subst hm'
      have hA' : ((s.ahi + ah : ℕ) : ℝ) ≤ ((2 * s.n * S : ℕ) : ℝ) := by exact_mod_cast hA
      push_cast at hA' ⊢
      have : (S : ℝ) * Asum (s.n + 1) ≤ 2 * s.n * S := by push_cast at hAk; linarith
      have : Asum (s.n + 1) ≤ 2 * s.n := by
        by_contra hc; rw [not_le] at hc; nlinarith
      linarith
  · rw [G_succ s.n hn]
    have h1 := cast_div_le' al (s.n + 1)
    have h2 : (al : ℝ) / ((s.n + 1 : ℕ) : ℝ) ≤ S * α / ((s.n + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hαl hk0.le
    have hg := hs.glo
    push_cast at h1 h2 ⊢
    rw [mul_add, mul_div_assoc']
    linarith
  · rw [G_succ s.n hn]
    have h1 := le_cast_div_add_one ah (s.n + 1) (by omega)
    have h2 : S * α / ((s.n + 1 : ℕ) : ℝ) ≤ (ah : ℝ) / ((s.n + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right hαh hk0.le
    have hg := hs.ghi
    push_cast at h1 h2 ⊢
    rw [mul_add, mul_div_assoc']
    linarith
  · rw [H_succ s.n hn]
    have h1 := cast_div_le' (al * R) (x + 1)
    have hal0 : (0 : ℝ) ≤ al := Nat.cast_nonneg al
    have h2 : ((al * R : ℕ) : ℝ) / ((x + 1 : ℕ) : ℝ) ≤ S * α / Real.sqrt ((s.n + 1 : ℕ) : ℝ) := by
      have e1 : ((al * R : ℕ) : ℝ) / ((x + 1 : ℕ) : ℝ) = al * ((R : ℝ) / (x + 1)) := by
        push_cast; ring
      have e2 : S * α / Real.sqrt ((s.n + 1 : ℕ) : ℝ) = (S * α) * (1 / Real.sqrt ((s.n + 1 : ℕ) : ℝ)) := by
        ring
      rw [e1, e2]
      have hR0 : (0 : ℝ) ≤ (R : ℝ) / (x + 1) := by positivity
      calc (al : ℝ) * ((R : ℝ) / (x + 1)) ≤ (S * α) * ((R : ℝ) / (x + 1)) :=
            mul_le_mul_of_nonneg_right hαl hR0
        _ ≤ (S * α) * (1 / Real.sqrt ((s.n + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hsl (by positivity)
    have hh := hs.hlo
    push_cast at h1 h2 ⊢
    rw [mul_add, mul_div_assoc']
    linarith
  · rw [H_succ s.n hn]
    have hx0 : 0 < x := by omega
    have h1 := le_cast_div_add_one (ah * R) x hx0
    have h2 : S * α / Real.sqrt ((s.n + 1 : ℕ) : ℝ) ≤ ((ah * R : ℕ) : ℝ) / (x : ℝ) := by
      have e1 : ((ah * R : ℕ) : ℝ) / (x : ℝ) = ah * ((R : ℝ) / x) := by push_cast; ring
      have e2 : S * α / Real.sqrt ((s.n + 1 : ℕ) : ℝ) = (S * α) * (1 / Real.sqrt ((s.n + 1 : ℕ) : ℝ)) := by
        ring
      rw [e1, e2]
      have hsq0' : (0 : ℝ) ≤ 1 / Real.sqrt ((s.n + 1 : ℕ) : ℝ) := by positivity
      calc (S * α) * (1 / Real.sqrt ((s.n + 1 : ℕ) : ℝ)) ≤ ah * (1 / Real.sqrt ((s.n + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hαh hsq0'
        _ ≤ ah * ((R : ℝ) / x) := mul_le_mul_of_nonneg_left hsh (Nat.cast_nonneg _)
    have hh := hs.hhi
    push_cast at h1 h2 ⊢
    rw [mul_add, mul_div_assoc']
    linarith
theorem State.eq_of_beq {a b : State} (h : a.beq b = true) : a = b := by
  cases a; cases b
  simp only [State.beq, Bool.and_eq_true, Nat.beq_eq, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  rfl
theorem commonOK_spec {s t : State} {k x : ℕ} (h : commonOK s t k x = true) :
    1 ≤ x ∧ x * x ≤ k * RR ∧ k * RR ≤ (x + 1) * (x + 1) ∧ k ≤ TOP ∧ t.ahi ≤ 2 * s.n * S := by
  simp only [commonOK, Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq, Nat.add_eq, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩
theorem aBounds_spec {lo hi al ah : ℕ} (h : aBounds lo hi = (true, al, ah)) {lam : ℝ}
    (hlo : (lo : ℝ) ≤ S * lam) (hhi : (S : ℝ) * lam ≤ hi) :
    (al : ℝ) ≤ S * |lam - 1| ∧ (S : ℝ) * |lam - 1| ≤ ah := by
  have hS := S_pos
  unfold aBounds at h
  cases h1 : Nat.ble hi S with
  | true =>
    rw [h1] at h
    simp only [Bool.cond_true, Prod.mk.injEq, true_and] at h
    obtain ⟨rfl, rfl⟩ := h
    have hle : hi ≤ S := by simpa using h1
    have hle' : (hi : ℝ) ≤ S := by exact_mod_cast hle
    have hloS : lo ≤ S := by
      have : (lo : ℝ) ≤ S := by linarith
      exact_mod_cast this
    have hlam : lam ≤ 1 := by
      by_contra hc
      have : (S : ℝ) * 1 < S * lam := mul_lt_mul_of_pos_left (by linarith) hS
      linarith
    rw [abs_of_nonpos (by linarith)]
    simp only [Nat.sub_eq]
    push_cast [hle, hloS]
    constructor <;> nlinarith
  | false =>
    rw [h1] at h
    simp only [Bool.cond_false] at h
    cases h2 : Nat.ble S lo with
    | true =>
      rw [h2] at h
      simp only [Bool.cond_true, Prod.mk.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := h
      have hle : S ≤ lo := by simpa using h2
      have hle' : (S : ℝ) ≤ lo := by exact_mod_cast hle
      have hhiS : S ≤ hi := by
        have : (S : ℝ) ≤ hi := by linarith
        exact_mod_cast this
      have hlam : 1 ≤ lam := by
        by_contra hc
        have : (S : ℝ) * lam < S * 1 := mul_lt_mul_of_pos_left (by linarith) hS
        linarith
      rw [abs_of_nonneg (by linarith)]
      simp only [Nat.sub_eq]
      push_cast [hle, hhiS]
      constructor <;> nlinarith
    | false =>
      rw [h2] at h
      simp at h
theorem ppFinish_some {s t : State} {k x l1 l2 : ℕ} {a : Bool × ℕ × ℕ}
    (h : ppFinish s k x l1 l2 a = some t) :
    a.1 = true ∧ s.q < k ∧ 3 * (k - s.q) ≤ k + s.q ∧ commonOK s t k x = true ∧
      t = nextPP s k x l1 l2 a.2.1 a.2.2 := by
  unfold ppFinish at h
  beta_reduce at h
  by_cases hc : (a.1 && Nat.blt s.q k && Nat.ble (Nat.mul 3 (Nat.sub k s.q)) (Nat.add k s.q) &&
      commonOK s (nextPP s k x l1 l2 a.2.1 a.2.2) k x) = true
  · rw [hc] at h
    simp only [Bool.cond_true, Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.mul_eq, Nat.sub_eq, Nat.add_eq,
      and_assoc] at hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    exact ⟨h1, h2, h3, h4, rfl⟩
  · rw [Bool.not_eq_true] at hc
    rw [hc] at h
    simp at h
theorem stepPP_some {s t : State} {k x j : ℕ} (h : stepPP s k x j = some t) :
    (aBounds ((s.llo + (logRatio (k - s.q) (k + s.q)).1) / j)
        ((s.lhi + (logRatio (k - s.q) (k + s.q)).2) / j + 1)).1 = true ∧
      s.q < k ∧ 3 * (k - s.q) ≤ k + s.q ∧ commonOK s t k x = true ∧
      t = nextPP s k x (s.llo + (logRatio (k - s.q) (k + s.q)).1)
        (s.lhi + (logRatio (k - s.q) (k + s.q)).2)
        (aBounds ((s.llo + (logRatio (k - s.q) (k + s.q)).1) / j)
          ((s.lhi + (logRatio (k - s.q) (k + s.q)).2) / j + 1)).2.1
        (aBounds ((s.llo + (logRatio (k - s.q) (k + s.q)).1) / j)
          ((s.lhi + (logRatio (k - s.q) (k + s.q)).2) / j + 1)).2.2 :=
  ppFinish_some h
theorem nextPP_eq (s : State) (k x l1 l2 al ah : ℕ) :
    nextPP s k x l1 l2 al ah = ⟨k, k, l1, l2, s.ahi + ah, s.glo + al / k, s.ghi + (ah / k + 1),
      s.hlo + al * R / (x + 1), s.hhi + (ah * R / x + 1), x⟩ := rfl
theorem nextNP_eq (s : State) (k x : ℕ) :
    nextNP s k x = ⟨k, s.q, s.llo, s.lhi, s.ahi + S, s.glo + S / k, s.ghi + (S / k + 1),
      s.hlo + S * R / (x + 1), s.hhi + (S * R / x + 1), x⟩ := by
  rw [← SR_eq]; rfl
theorem inv_stepPP {s t : State} {k x j : ℕ} (hs : Inv s) (hk : k = s.n + 1) (hj : 1 ≤ j)
    (hpp : ∃ p, p.Prime ∧ p ^ j = k) (h : stepPP s k x j = some t) : Inv t ∧ t.n = k := by
  obtain ⟨ha, hqk, h3, hok, rfl⟩ := stepPP_some h
  have hk1 : 1 ≤ k := by omega
  generalize hd : logRatio (k - s.q) (k + s.q) = d at ha hok ⊢
  generalize hab : aBounds ((s.llo + d.1) / j) ((s.lhi + d.2) / j + 1) = a at ha hok ⊢
  obtain ⟨b, al, ah⟩ := a
  simp only at ha
  subst ha
  rw [nextPP_eq] at hok ⊢
  obtain ⟨hx1, hxx, hxk, hkT, hA⟩ := commonOK_spec hok
  simp only at hA
  have hS := S_pos
  -- logarithm of `k`
  have hq0 := hs.q_pos
  have hlog := logRatio_sound k s.q (by omega) hqk h3
  rw [hd] at hlog
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hl1 : ((s.llo + d.1 : ℕ) : ℝ) ≤ S * log k := by
    push_cast; nlinarith [hs.llo, hlog.1]
  have hl2 : (S : ℝ) * log k ≤ ((s.lhi + d.2 : ℕ) : ℝ) := by
    push_cast; nlinarith [hs.lhi, hlog.2]
  -- `Λ k = log p` and `log k = j log p`
  obtain ⟨p, hp, hpk⟩ := hpp
  have hΛ : Λ k = log p := by
    rw [← hpk, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  have hlogk : log k = j * log p := by
    rw [← hpk]; push_cast; rw [Real.log_pow]
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hlamlo : (((s.llo + d.1) / j : ℕ) : ℝ) ≤ S * Λ k := by
    have := cast_div_le' (s.llo + d.1) j
    rw [hΛ]
    calc (((s.llo + d.1) / j : ℕ) : ℝ) ≤ ((s.llo + d.1 : ℕ) : ℝ) / j := this
      _ ≤ S * log k / j := div_le_div_of_nonneg_right hl1 hj0.le
      _ = S * log p := by rw [hlogk]; field_simp
  have hlamhi : (S : ℝ) * Λ k ≤ (((s.lhi + d.2) / j + 1 : ℕ) : ℝ) := by
    have := le_cast_div_add_one (s.lhi + d.2) j hj
    rw [hΛ]
    calc (S : ℝ) * log p = S * log k / j := by rw [hlogk]; field_simp
      _ ≤ ((s.lhi + d.2 : ℕ) : ℝ) / j := div_le_div_of_nonneg_right hl2 hj0.le
      _ ≤ _ := this
  obtain ⟨hal, hah⟩ := aBounds_spec hab hlamlo hlamhi
  obtain ⟨hAk, hhist, hglo, hghi, hhlo, hhhi⟩ :=
    update_sums s k x al ah hs hk hal hah hx1 hxx hxk hA
  refine ⟨⟨hk1, hkT, hk1, le_rfl, hl1, hl2, hAk, hhist, hglo, hghi, hhlo, hhhi⟩, rfl⟩
theorem inv_stepNP {s t : State} {k x : ℕ} (hs : Inv s) (hk : k = s.n + 1)
    (hnpp : ¬ IsPrimePow k) (h : stepNP s k x = some t) : Inv t ∧ t.n = k := by
  unfold stepNP at h
  beta_reduce at h
  by_cases hc : commonOK s (nextNP s k x) k x = true
  · rw [hc] at h
    simp only [Bool.cond_true, Option.some.injEq] at h
    subst h
    rw [nextNP_eq] at hc ⊢
    obtain ⟨hx1, hxx, hxk, hkT, hA⟩ := commonOK_spec hc
    simp only at hA
    have hΛ : Λ k = 0 := ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hnpp
    have hα : |Λ k - 1| = 1 := by rw [hΛ]; norm_num
    have hal : ((S : ℕ) : ℝ) ≤ S * |Λ k - 1| := by rw [hα, mul_one]
    have hah : (S : ℝ) * |Λ k - 1| ≤ ((S : ℕ) : ℝ) := by rw [hα, mul_one]
    obtain ⟨hAk, hhist, hglo, hghi, hhlo, hhhi⟩ :=
      update_sums s k x S S hs hk hal hah hx1 hxx hxk hA
    have hq := hs.q_le
    exact ⟨⟨show 1 ≤ k by omega, hkT, hs.q_pos, show s.q ≤ k by omega, hs.llo, hs.lhi, hAk, hhist,
      hglo, hghi, hhlo, hhhi⟩, rfl⟩
  · rw [Bool.not_eq_true] at hc
    rw [hc] at h
    simp at h
theorem hpLookup_spec (k : ℕ) :
    ∀ l : List (ℕ × ℕ × ℕ), hpLookup k l ≠ 0 → ∃ e ∈ l, e.1 = k ∧ e.2.2 = hpLookup k l := by
  intro l
  induction l with
  | nil => intro h; simp [hpLookup] at h
  | cons e l ih =>
    intro h
    have he : hpLookup k (e :: l) = cond (Nat.beq e.1 k) e.2.2 (hpLookup k l) := rfl
    cases hb : Nat.beq e.1 k with
    | true =>
      rw [he, hb, Bool.cond_true]
      exact ⟨e, List.mem_cons_self, by simpa using hb, rfl⟩
    | false =>
      rw [he, hb, Bool.cond_false] at h ⊢
      obtain ⟨e', he', h1, h2⟩ := ih h
      exact ⟨e', List.mem_cons_of_mem _ he', h1, h2⟩
theorem stepPP_n {s t : State} {k x j : ℕ} (h : stepPP s k x j = some t) : k ≤ TOP := by
  obtain ⟨-, -, -, hok, -⟩ := stepPP_some h
  exact (commonOK_spec hok).2.2.2.1
theorem stepNP_n {s t : State} {k x : ℕ} (h : stepNP s k x = some t) : k ≤ TOP := by
  unfold stepNP at h
  beta_reduce at h
  by_cases hc : commonOK s (nextNP s k x) k x = true
  · exact (commonOK_spec hc).2.2.2.1
  · rw [Bool.not_eq_true] at hc
    rw [hc] at h
    simp at h
theorem inv_advance {s t : State} {cm hm : ℕ} (hs : Inv s) (hmf : MaskFacts cm hm (s.n + 1))
    (h : advance s (cm % 2) (hm % 2) = some t) : Inv t ∧ t.n = s.n + 1 := by
  unfold advance advanceX at h
  generalize newton _ _ _ = x at h
  have hk : Nat.add s.n 1 = s.n + 1 := rfl
  rw [hk] at h
  cases hhb : Nat.beq (hm % 2) 1 with
  | true =>
    rw [hhb, Bool.cond_true] at h
    unfold stepHP at h
    cases hj : Nat.beq (hpLookup (s.n + 1) hpList) 0 with
    | true =>
      rw [hj] at h
      simp at h
    | false =>
      rw [hj, Bool.cond_false] at h
      have hj0 : hpLookup (s.n + 1) hpList ≠ 0 := Nat.ne_of_beq_eq_false hj
      obtain ⟨e, he, he1, he2⟩ := hpLookup_spec (s.n + 1) hpList hj0
      obtain ⟨hp, hpe, hj1⟩ := hpList_sound he
      refine inv_stepPP hs rfl (by omega) ⟨e.2.1, hp, ?_⟩ h
      rw [← he2, hpe, he1]
  | false =>
    rw [hhb, Bool.cond_false] at h
    have hhb' : hm % 2 ≠ 1 := Nat.ne_of_beq_eq_false hhb
    cases hcb : Nat.beq (cm % 2) 0 with
    | true =>
      rw [hcb, Bool.cond_true] at h
      have hcb' : cm % 2 = 0 := Nat.eq_of_beq_eq_true hcb
      have hkT := stepPP_n h
      have hprime := (hmf hkT).1 hcb'
      exact inv_stepPP hs rfl le_rfl ⟨s.n + 1, hprime, pow_one _⟩ h
    | false =>
      rw [hcb, Bool.cond_false] at h
      have hcb' : cm % 2 ≠ 0 := Nat.ne_of_beq_eq_false hcb
      have hkT := stepNP_n h
      exact inv_stepNP hs rfl ((hmf hkT).2 hcb' hhb') h
theorem runSeg_succ (f : ℕ) (s : State) (cm hm : ℕ) :
    runSeg (f + 1) s cm hm = (advance s (cm % 2) (hm % 2)).bind (fun t => runSeg f t (cm / 2) (hm / 2)) :=
  rfl
theorem inv_runSeg : ∀ (fuel : ℕ) (s : State) (cm hm : ℕ) (t : State), Inv s →
    (∀ i < fuel, MaskFacts (cm / 2 ^ i) (hm / 2 ^ i) (s.n + 1 + i)) →
    runSeg fuel s cm hm = some t → Inv t := by
  intro fuel
  induction fuel with
  | zero =>
    intro s cm hm t hs _ h
    have : runSeg 0 s cm hm = some s := rfl
    rw [this] at h
    cases h
    exact hs
  | succ f ih =>
    intro s cm hm t hs hmf h
    rw [runSeg_succ] at h
    cases hadv : advance s (cm % 2) (hm % 2) with
    | none => rw [hadv] at h; simp at h
    | some u =>
      rw [hadv] at h
      simp only [Option.bind_some] at h
      have h0 := hmf 0 (by omega)
      simp only [pow_zero, Nat.div_one, add_zero] at h0
      obtain ⟨hu, hun⟩ := inv_advance hs h0 hadv
      refine ih u (cm / 2) (hm / 2) t hu ?_ h
      intro i hi
      have := hmf (i + 1) (by omega)
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, hun]
      rw [pow_succ, mul_comm] at this
      rw [show s.n + 1 + 1 + i = s.n + 1 + (i + 1) by omega]
      exact this
theorem inv_checkSeg {a b : State} (h : checkSeg a b = true) (ha : Inv a) : Inv b := by
  unfold checkSeg at h
  split at h
  · rename_i c hc
    have hcb := State.eq_of_beq h
    subst hcb
    refine inv_runSeg _ a _ _ c ha ?_ hc
    intro i hi
    have := maskFacts_seg (a.n + 1) (c.n - a.n) i (by have := ha.n_pos; omega) hi
    exact this
  · simp at h
theorem inv_init : Inv init where
  n_pos := le_rfl
  n_le := by norm_num [init, TOP]
  q_pos := le_rfl
  q_le := le_rfl
  llo := by simp [init]
  lhi := by simp [init]
  ahi := by simp [init, Asum]
  hist := by
    intro m hm1 hm
    have : m = 1 := by simp [init] at hm; omega
    subst this
    simp [Asum]
  glo := by simp [init, G]
  ghi := by simp [init, G]
  hlo := by simp [init, H]
  hhi := by simp [init, H]
end TernaryGoldbach.RSBounds.LambdaInputs.Cert
end

namespace TernaryGoldbach.RSBounds.LambdaInputs.Cert
open Finset Real
open scoped ArithmeticFunction.vonMangoldt
def st0 : State := init
def st1 : State := ⟨2, 2, 693147180559945309417221, 693147180559945309417247, 306852819440054690582779, 153426409720027345291376, 153426409720027345291390, 216977709452273782604940, 216977709452273936031370, 1414213562373095⟩
def st2 : State := ⟨4, 4, 1386294361119890618834440, 1386294361119890618834499, 712317927548219072560830, 263010377469410915068805, 263010377469410915068844, 427337950580239240638046, 427337950580239503648486, 2000000000000000⟩
def st3 : State := ⟨8, 8, 2079441541679835928251654, 2079441541679835928251754, 3574518808477687442849820, 725051250346520679422075, 725051250346520679422150, 1574144446825652565044083, 1574144446825653290095480, 2828427124746190⟩
def st4 : State := ⟨16, 16, 2772588722239781237668862, 2772588722239781237669011, 10942828546845759104943465, 1324077152194167924285495, 1324077152194167924285608, 3669611587959838883990711, 3669611587959840208068121, 4000000000000000⟩
def st5 : State := ⟨32, 32, 3465735902799726547086061, 3465735902799726547086288, 30672161141011450365700638, 2172670253362701907448281, 2172670253362701907448461, 7739984480518932675796657, 7739984480518934848467420, 5656854249492380⟩
def st6 : State := ⟨64, 64, 4158883083359671856503260, 4158883083359671856503571, 75019465027890124153430495, 3118779717605801925737128, 3118779717605801925737381, 14188448882265575449911072, 14188448882265578568691631, 8000000000000000⟩
def st7 : State := ⟨128, 128, 4852030263919617165920437, 4852030263919617165920883, 170227332194243451079212973, 4149122877861967964219700, 4149122877861967964220077, 24045639774912735098766355, 24045639774912739247890691, 11313708498984760⟩
def st8 : State := ⟨256, 256, 5545177444479562475337589, 5545177444479562475338223, 371402715209415163091071389, 5238841930848896753761360, 5238841930848896753761938, 38780709112659403358186234, 38780709112659408597030692, 16000000000000000⟩
def st9 : State := ⟨512, 512, 6238324625039507784754692, 6238324625039507784755634, 797321652766878827593292973, 6389671901299625997831174, 6389671901299625997832102, 60808677967450280269261313, 60808677967450286658937813, 22627416997969520⟩
def st10 : State := ⟨1000, 997, 6904750769961838330240140, 6904750769961838330241536, 1615204262997096224693594282, 7507602637727072125624585, 7507602637727072125626116, 90909168517688958160267178, 90909168517688965667878039, 31622776601683793⟩
def st11 : State := ⟨1024, 1024, 6931471805599453094171726, 6931471805599453094173149, 1658203617192525962090335943, 7550022815601654668754961, 7550022815601654668756523, 92259732643971279574743292, 92259732643971287124774538, 32000000000000000⟩
def st12 : State := ⟨1333, 1331, 7193685818395111632185130, 7193685818395111632186815, 2195840159013968223678477391, 8007967380966052480611609, 8007967380966052480613542, 107938957693922644655351922, 107938957693922652663330101, 36510272527057367⟩
def st13 : State := ⟨1778, 1777, 7482681828154651333178265, 7482681828154651333180276, 2954560682198036011847490395, 8497604030801581934861800, 8497604030801581934864242, 127197815016055993620904299, 127197815016056002118522344, 42166337284616030⟩
def st14 : State := ⟨2048, 2048, 7624618986159398403588650, 7624618986159398403590855, 3414563469706563913339314085, 8738325794469319695701406, 8738325794469319695704157, 137718576449671456102346113, 137718576449671464840687856, 45254833995939041⟩
def st15 : State := ⟨2371, 2371, 7771067086065405480130500, 7771067086065405480132943, 3978487620799635595824761374, 8993874859832978803197720, 8993874859832978803200840, 149720421807173909803499947, 149720421807173918797393209, 48692915295759402⟩
def st16 : State := ⟨3162, 3137, 8051022208190678148881349, 8051022208190678148884291, 5332900228832402669369561550, 9487996364317839301148903, 9487996364317839301152905, 175568651024307917183776161, 175568651024307926671796653, 56231663678038194⟩
def st17 : State := ⟨4096, 4096, 8317766166719343713005363, 8317766166719343713008898, 7000997808290142252287637172, 9950516822023598611618454, 9950516822023598611623500, 203325611666386368933317971, 203325611666386378883866293, 64000000000000000⟩
def st18 : State := ⟨4216, 4211, 8345455428161927773646624, 8345455428161927773650218, 7196966840045898392895922303, 9997697476602250624721886, 9997697476602250624727059, 206366301165645065392271675, 206366301165645075390001428, 64930732322991706⟩
def st19 : State := ⟨5623, 5623, 8634620608292201703953716, 8634620608292201703958120, 9670249508970225551464564117, 10504194704199590207483227, 10504194704199590207489941, 241729198727412727832771724, 241729198727412738337009506, 74986665481270735⟩
def st20 : State := ⟨7498, 7489, 8921190556249367086671375, 8921190556249367086676792, 12973948178310325328962640663, 11012092794443567555962903, 11012092794443567555971653, 282656724469939821654050932, 282656724469939832666201557, 86590992603157056⟩
def st21 : State := ⟨8192, 8192, 9010913347279289022421691, 9010913347279289022427483, 14219947598525697950862203865, 11171203099914029205594090, 11171203099914029205603587, 296735706499596996818236608, 296735706499597007989503290, 90509667991878083⟩
def st22 : State := ⟨10000, 9973, 9207636720401867948535425, 9207636720401867948542119, 17460374866568556205678215641, 11528568519057912307767752, 11528568519057912307779185, 330751462519853312630749071, 330751462519853324159396189, 100000000000000000⟩
def st23 : State := ⟨12288, 12281, 9415808631610384103341397, 9415808631610384103349180, 21516176698981845245097402015, 11893723004639506043191835, 11893723004639506043205725, 369217881359625185642447727, 369217881359625197536268255, 110851251684408146⟩
def st24 : State := ⟨13335, 13331, 9497847429113676970669066, 9497847429113676970677351, 23416046995950251918712662147, 12042120118144120102244737, 12042120118144120102259740, 386007656214084225731418585, 386007656214084237773645414, 115477270490776668⟩
def st25 : State := ⟨16384, 16384, 9704060527839234331837407, 9704060527839234331847079, 28878106779081965431917480119, 12410781000349657086693446, 12410781000349657086711681, 430861785363196878196951290, 430861785363196890607865516, 128000000000000000⟩
def st26 : State := ⟨17782, 17761, 9784760321267326800816899, 9784760321267326800827170, 31355605886571128378315090083, 12555860303452681786520694, 12555860303452681786540410, 449819227153499632867937950, 449819227153499645423943535, 133349165726674120⟩
def st27 : State := ⟨20480, 20479, 9927155249836312385566813, 9927155249836312385578242, 36203864992722846071693526965, 12809680935218439856341068, 12809680935218439856363629, 484891526129600469585679759, 484891526129600482395530163, 143108350559986540⟩
def st28 : State := ⟨23713, 23689, 10072766084358126804283670, 10072766084358126804296462, 42043677262967960168558779780, 13074385414890608498540918, 13074385414890608498566872, 524199821451786249473816050, 524199821451786262548400709, 153990259432212140⟩
def st29 : State := ⟨24576, 24571, 10109322164727700655994068, 10109322164727700656007226, 43620028320531619964638200936, 13139709359503456307334809, 13139709359503456307361679, 534347271594649457323406825, 534347271594649470463323670, 156767343538123398⟩
def st30 : State := ⟨28672, 28669, 10263571678603950639271887, 10263571678603950639286695, 50993770831623163026270124563, 13416980116333287297441429, 13416980116333287297472595, 579552489197483003616197086, 579552489197483017033423142, 169328083908133797⟩
def st31 : State := ⟨31622, 31607, 10361133894030637135951055, 10361133894030637135966999, 56251270481719295000829927760, 13591482739957100250614650, 13591482739957100250648903, 609838852256280220470609822, 609838852256280234062366028, 177825757414385838⟩
def st32 : State := ⟨32768, 32768, 10397207708399179641252079, 10397207708399179641268484, 58333125069581487446380417915, 13656142266778648734660319, 13656142266778648734695773, 621440933548341698865667664, 621440933548341712522094650, 181019335983756166⟩
def st33 : State := ⟨36864, 36857, 10514800838871937335940682, 10514800838871937335958692, 65781116757646852563533396653, 13870377296448223737581982, 13870377296448223737621736, 661380292024665961175897660, 661380292024665975046600385, 192000000000000000⟩
def st34 : State := ⟨40960, 40949, 10620082668958621807521395, 10620082668958621807540952, 73142846104024086706641074259, 14059772364233148596252483, 14059772364233148596296511, 698715959694630595706569504, 698715959694630609766707733, 202385770250776277⟩
def st35 : State := ⟨42169, 42169, 10649440632919003513011641, 10649440632919003513031677, 75379409922035981356055659758, 14113584483094568520763617, 14113584483094568520808922, 709686471738619439969062280, 709686471738619454083025383, 205350919160348537⟩
def st36 : State := ⟨45056, 45053, 10715594853494096007504214, 10715594853494096007525343, 80622620451070290754209973611, 14233888990883132495895852, 14233888990883132495944174, 734800669321887283696755412, 734800669321887297931052719, 212263986582745590⟩
def st37 : State := ⟨49152, 49139, 10802408295847755615115634, 10802408295847755615138265, 87986238856005063129699481009, 14390268726247779792936056, 14390268726247779792988658, 768732057699199257732374375, 768732057699199272123093124, 221702503368816293⟩
def st38 : State := ⟨53248, 53239, 10882546489462625083570245, 10882546489462625083594419, 95463311002444140338144428231, 14536391810649849112609183, 14536391810649849112666022, 801783922498699933574414247, 801783922498699948111299767, 230755281629695314⟩
def st39 : State := ⟨56234, 56209, 10936832165409119774954731, 10936832165409119774979993, 100867493236594564914475705444, 14635128860133318440129994, 14635128860133318440189947, 824882840357913557459552539, 824882840357913572095206792, 237137091151932619⟩
def st40 : State := ⟨57344, 57331, 10956596768624888976882133, 10956596768624888976907843, 102974101338461453802159891939, 14672223922305751669802254, 14672223922305751669863371, 833722758298091292832482068, 833722758298091307505244422, 239466072753532248⟩
def st41 : State := ⟨61440, 61417, 11025441948777157500838282, 11025441948777157500865463, 110354364791796651047914890469, 14796579659973943243116750, 14796579659973943243182101, 864016129013285454532334948, 864016129013285469329496854, 247870934157274680⟩
def st42 : State := ⟨65536, 65536, 11090354888959124950664686, 11090354888959124950693303, 117741219755189588521734760631, 14912995663895533657594835, 14912995663895533657664448, 893339725524064577320882596, 893339725524064592234504879, 256000000000000000⟩
def st43 : State := ⟨69632, 69623, 11150850251502822283357295, 11150850251502822283387338, 125165748701556423571659578888, 15022928914883547367973867, 15022928914883547368047733, 921907892118990758471627808, 921907892118990773495228681, 263878760039530275⟩
def st44 : State := ⟨73728, 73727, 11208124361155469541404998, 11208124361155469541436502, 132711352779652417110593464594, 15128225622926636199859686, 15128225622926636199937803, 950094301173693685470724397, 950094301173693700599669297, 271529003975634249⟩
def st45 : State := ⟨74989, 74959, 11224696576375080168214827, 11224696576375080168246768, 135004649734748956601420149838, 15159063182279182313555538, 15159063182279182313634954, 958503776306074016795074909, 958503776306074031954871653, 273841194855704644⟩
def st46 : State := ⟨77824, 77813, 11262063791323330308952470, 11262063791323330308985410, 140209805537380969854829056452, 15227179285115971038975314, 15227179285115971039057677, 977333130056582924130781371, 977333130056582939358727129, 278969532386603107⟩
def st47 : State := ⟨81920, 81919, 11313486233167578294124221, 11313486233167578294158574, 147658370526057531703230007545, 15320431108003024749080408, 15320431108003024749167020, 1003687537335835831595136218, 1003687537335835846916380935, 286216701119973081⟩
def st48 : State := ⟨86016, 86011, 11362230474032989081831823, 11362230474032989081867553, 155064388509047958677667831596, 15408667093743407447220480, 15408667093743407447311336, 1029250101558828802948062714, 1029250101558828818357590413, 293284844477173760⟩
def st49 : State := ⟨90112, 90107, 11408753132032544646461671, 11408753132032544646498815, 162576892714575233236669018272, 15493978414877002997991093, 15493978414877002998086192, 1054565551309066363833132927, 1054565551309066379328020759, 300186608628699491⟩
def st50 : State := ⟨94208, 94207, 11453249767782373303067785, 11453249767782373303106324, 170068177082946531175323237885, 15575271099044640172118941, 15575271099044640172218281, 1079242703551038529531230232, 1079242703551038545107459689, 306933217492014050⟩
def st51 : State := ⟨98304, 98299, 11495769133143533561114365, 11495769133143533561154281, 177510230440109677611809333309, 15652621798457991660854767, 15652621798457991660958344, 1103234920742979086119399264, 1103234920742979101773028270, 313534687076246796⟩
def st52 : State := ⟨100000, 99991, 11512835460919985403670776, 11512835460919985403711285, 180660383315880036001147717248, 15684395301851279131671340, 15684395301851279131776684, 1113239458836190121163111611, 1113239458836190136848535373, 316227766016837933⟩
def st53 : State := ⟨102400, 102397, 11536612694283382637722347, 11536612694283382637763690, 185093025511655980501629911184, 15728189319354231102725934, 15728189319354231102833779, 1127172188828379796715669287, 1127172188828379812444916954, 320000000000000000⟩
def st54 : State := ⟨106496, 106487, 11575778190953290068427633, 11575778190953290068470325, 192497531431400278563836577778, 15799076139135573109521026, 15799076139135573109633099, 1150082122473221984502795946, 1150082122473222000302979594, 326337248869938229⟩
def st55 : State := ⟨110592, 110587, 11613557820474762612809220, 11613557820474762612853269, 199936349382932112538040942347, 15867615458755109931321552, 15867615458755109931437852, 1172661680592354286183624578, 1172661680592354302052397519, 332553755053224440⟩
def st56 : State := ⟨114688, 114679, 11649892200042998643724777, 11649892200042998643770176, 207378391131736288646264693760, 15933695197885600532732610, 15933695197885600532853154, 1194837222905752362504250082, 1194837222905752378439153175, 338656167816267595⟩
def st57 : State := ⟨118784, 118757, 11684834667527980846761291, 11684834667527980846808051, 214857958559635752564533994138, 15997777538833840096498531, 15997777538833840096623306, 1216730052170552001950771807, 1216730052170552017949808563, 344650547656608258⟩
def st58 : State := ⟨122880, 122869, 11718874026145336610603588, 11718874026145336610651740, 222435062091490459771252582626, 16060487152995642279446380, 16060487152995642279575397, 1238527895274206661190563841, 1238527895274206677252363295, 350542436803306312⟩
def st59 : State := ⟨126976, 126967, 11751682489156126600221787, 11751682489156126600271288, 229903358462621360762066945164, 16120275725423788280272925, 16120275725423788280406186, 1259658652231241825543130339, 1259658652231241841664770317, 356336919221121403⟩
def st60 : State := ⟨131072, 131072, 11783502069519070260073598, 11783502069519070260124439, 237431953248221235068831123045, 16178631129020684644240607, 16178631129020684644378112, 1280618736490399416242105431, 1280618736490399432422154039, 362038671967512332⟩
def st61 : State := ⟨133352, 133351, 11800740028644659671503902, 11800740028644659671555480, 241631282331170540180290160877, 16210388882791944065726800, 16210388882791944065866665, 1292166915251959343803995092, 1292166915251959360015831349, 365173931161576756⟩
def st62 : State := ⟨135168, 135151, 11814147950863309352175468, 11814147950863309352227588, 244843857822853097810844670060, 16234316994929738102204711, 16234316994929738102346451, 1300934502162792549729722724, 1300934502162792565965509056, 367652009378433834⟩
def st63 : State := ⟨139264, 139241, 11843961523743883499410840, 11843961523743883499464292, 252403444611034242261232501373, 16289430131793680229572450, 16289430131793680229718419, 1321345893131090668786493235, 1321345893131090685077447071, 373180921270099230⟩
def st64 : State := ⟨143360, 143357, 11873093301650512785778556, 11873093301650512785833323, 259930079402965797582126202111, 16342709328872904869231988, 16342709328872904869382186, 1341371029593455299962305401, 1341371029593455316306592628, 378629106118375426⟩
def st65 : State := ⟨147456, 147451, 11901251196180411351481421, 11901251196180411351537500, 267415469667509927092388838815, 16394187044016875190847851, 16394187044016875191002272, 1361000710890431384539085860, 1361000710890431400934904766, 384000000000000000⟩
def st66 : State := ⟨151552, 151549, 11928664283981830070284516, 11928664283981830070341929, 274997654125520945193572963061, 16444900720019804606833853, 16444900720019804606992504, 1380609751601390507119084539, 1380609751601390523565672868, 389296801939086060⟩
def st67 : State := ⟨155648, 155627, 11955217397524152997474464, 11955217397524152997533178, 282523609819886655798865943844, 16493904479285372299685169, 16493904479285372299848038, 1399813776592462301938671748, 1399813776592462318434319087, 394522496190014492⟩
def st68 : State := ⟨159744, 159739, 11981296512279004205537768, 11981296512279004205597748, 289963014715766609954539621249, 16541082046883894650429038, 16541082046883894650596125, 1418547917465482160261001379, 1418547917465482176803880537, 399679871897497485⟩
def st69 : State := ⟨163840, 163819, 12006517438790187937710339, 12006517438790187937771603, 297431362780644763016912297834, 16587246849541205645231258, 16587246849541205645402577, 1437115906173965248601205634, 1437115906173965265190304594, 404771540501552554⟩
def st70 : State := ⟨167936, 167917, 12031225088684612297852526, 12031225088684612297915061, 304887759385508467268429820813, 16632196928120006143918322, 16632196928120006144093851, 1455423317234170949813294841, 1455423317234170966447398953, 409799951195702315⟩
def st71 : State := ⟨172032, 172031, 12055429972113793403322406, 12055429972113793403386223, 312358470218724454386227091441, 16676141481182284854800562, 16676141481182284854980308, 1473542178981211114453105111, 1473542178981211131131209328, 414767404698103054⟩
def st72 : State := ⟨176128, 176123, 12078937893565179170156582, 12078937893565179170221666, 319810858732048481995078691748, 16718955716676111141697983, 16718955716676111141881950, 1491404558257234739533790772, 1491404558257234756254764841, 419676065555328041⟩
def st73 : State := ⟨177827, 177823, 12088543952525955499822138, 12088543952525955499887759, 322934750469443845089012017189, 16736610652502016879633340, 16736610652502016879819061, 1498830997644124563337120119, 1498830997644124580075772822, 421695387691162683⟩
def st74 : State := ⟨180224, 180221, 12101939154547354938866382, 12101939154547354938932800, 327482049621048581157414179198, 16762010959393339553931190, 16762010959393339554119378, 1509578200600750946112978731, 1509578200600750962877067348, 424527973165491180⟩
def st75 : State := ⟨184320, 184309, 12124368975889367427686964, 12124368975889367427754641, 334945828297809081826497865824, 16802957140142611838566098, 16802957140142611838758517, 1527059906246824305262888047, 1527059906246824322067979279, 429325051679959621⟩
def st76 : State := ⟨188416, 188407, 12146359795423554503265506, 12146359795423554503334487, 342516227908083505235481961592, 16843582755262124907224890, 16843582755262124907421519, 1544596984238131963319337073, 1544596984238131980165112309, 434069118920017160⟩
def st77 : State := ⟨192512, 192499, 12167846237891288113948266, 12167846237891288114018474, 350035178985867235714842961363, 16883062509663368042067749, 16883062509663368042268595, 1561826130306386169163490535, 1561826130306386186048803365, 438761894425666823⟩
def st78 : State := ⟨196608, 196597, 12188911227168807767601110, 12188911227168807767672526, 357549076764758837347761050588, 16921687468366866979609538, 16921687468366866979814578, 1578862012342275887591493232, 1578862012342275904515489042, 443405006737632587⟩
def st79 : State := ⟨200704, 200699, 12209561552210980138266596, 12209561552210980138339218, 365051588984281319010478176939, 16959458022168621751522864, 16959458022168621751732118, 1595695655945650283686540547, 1595695655945650300648364958, 448000000000000000⟩
def st80 : State := ⟨204800, 204797, 12229774523602700363252511, 12229774523602700363326328, 372513968996172962069474665321, 16996265520310888937492279, 16996265520310888937705753, 1612268803212560415309653417, 1612268803212560432308342991, 452548339959390415⟩
def st81 : State := ⟨208896, 208891, 12249567863801822137939080, 12249567863801822138014138, 380128417346846508170715877039, 17033077258477180589080955, 17033077258477180589298644, 1629010929919842091302163982, 1629010929919842108337725676, 457051419426742399⟩
def st82 : State := ⟨212992, 212987, 12268986409965131378484961, 12268986409965131378561233, 387665294047462165543471710606, 17068813879550532234141143, 17068813879550532234363055, 1645422524010409118584380926, 1645422524010409135655738632, 461510563259390629⟩
def st83 : State := ⟨217088, 217081, 12288025834763377191969383, 12288025834763377192046846, 395105905656754412315696030701, 17103418800854026770323036, 17103418800854026770549177, 1661468701691810737759036861, 1661468701691810754865057533, 465927032913953169⟩
def st84 : State := ⟨221184, 221173, 12306700479697386761660660, 12306700479697386761739341, 402696885188870889467068396504, 17138060147019771441120624, 17138060147019771441350989, 1677684738619634764362655006, 1677684738619634781503377724, 470302030614370194⟩
def st85 : State := ⟨225280, 225263, 12325023887456713974162182, 12325023887456713974242067, 410238397729977579202524035557, 17171845034571304951759793, 17171845034571304951994375, 1693646798572489974539714658, 1693646798572489991714282406, 474636703174122428⟩
def st86 : State := ⟨229376, 229373, 12343104778406909004938828, 12343104778406909005019930, 417808812393983602330003602677, 17205146045406973450329161, 17205146045406973450567972, 1709524478887646501450781378, 1709524478887646518658711012, 478932145507064497⟩
def st87 : State := ⟨233472, 233437, 12360667512406042540473092, 12360667512406042540555398, 425325015019774132719083760724, 17237630719067070086059886, 17237630719067070086302909, 1725150091763979168706890350, 1725150091763979185947364922, 483189403857327980⟩
def st88 : State := ⟨237137, 237137, 12376393312177211676814296, 12376393312177211676897630, 431924322333429348210250532436, 17265677650325531884643408, 17265677650325531884890175, 1738754847942640036188310253, 1738754847942640053456883747, 486967144682267039⟩
def st89 : State := ⟨237568, 237563, 12378188130438676689938615, 12378188130438676690022061, 432670824094167822004722148159, 17268823022186205370105895, 17268823022186205370353101, 1740287174758091336447136222, 1740287174758091353718860734, 487409478775290130⟩
def st90 : State := ⟨241664, 241663, 12395299472639806799154768, 12395299472639806799239446, 440271375085504178592042069715, 17300542925424831601411975, 17300542925424831601663412, 1755814159705740575228481971, 1755814159705740592531988454, 491593327863590923⟩
def st91 : State := ⟨245760, 245759, 12412106659922749285795999, 12412106659922749285881887, 447863044999618251320207756256, 17331693064248298487490569, 17331693064248298487746224, 1771192071222132083093997523, 1771192071222132100428716266, 495741868314549361⟩
def st92 : State := ⟨249856, 249853, 12428628023904587762447604, 12428628023904587762534710, 455464533713046886139220667761, 17362367584971024100874546, 17362367584971024101134421, 1786461999840475347705940243, 1786461999840475365071396134, 499855979258025881⟩
def st93 : State := ⟨253952, 253951, 12444896614004666173464563, 12444896614004666173552834, 462977631299574965941119504694, 17392191448212379171606460, 17392191448212379171870552, 1801430912808056693211403870, 1801430912808056710606744968, 503936503936755905⟩
def st94 : State := ⟨258048, 258031, 12460835011724475679897220, 12460835011724475679986631, 470418542356654219519023403848, 17421259046149318293597879, 17421259046149318293866183, 1816137655192596764142345454, 1816137655192596781566814389, 507984251724401393⟩
def st95 : State := ⟨262144, 262144, 12476649250079015569476094, 12476649250079015569566651, 477888975817635016584541668106, 17449983839991197009902800, 17449983839991197010175300, 1830786393656811592391579253, 1830786393656811609844833993, 512000000000000000⟩
theorem row_of_inv {s : State} (hs : Inv s) (r : GHRow) (hN : s.n = r.N)
    (h : r.gLo * 10 ^ 18 ≤ s.glo ∧ s.ghi ≤ r.gHi * 10 ^ 18 ∧ r.hLo * 10 ^ 18 ≤ s.hlo ∧
      s.hhi ≤ r.hHi * 10 ^ 18) :
    (r.gLo : ℝ) / 10 ^ 6 ≤ G r.N ∧ G r.N ≤ (r.gHi : ℝ) / 10 ^ 6 ∧
      (r.hLo : ℝ) / 10 ^ 6 ≤ H r.N ∧ H r.N ≤ (r.hHi : ℝ) / 10 ^ 6 := by
  rw [← hN]
  have hS : ((S : ℕ) : ℝ) = 10 ^ 24 := by norm_num [S]
  obtain ⟨h1, h2, h3, h4⟩ := h
  have c1 : ((r.gLo * 10 ^ 18 : ℕ) : ℝ) ≤ s.glo := by exact_mod_cast h1
  have c2 : (s.ghi : ℝ) ≤ ((r.gHi * 10 ^ 18 : ℕ) : ℝ) := by exact_mod_cast h2
  have c3 : ((r.hLo * 10 ^ 18 : ℕ) : ℝ) ≤ s.hlo := by exact_mod_cast h3
  have c4 : (s.hhi : ℝ) ≤ ((r.hHi * 10 ^ 18 : ℕ) : ℝ) := by exact_mod_cast h4
  have i1 := hs.glo
  have i2 := hs.ghi
  have i3 := hs.hlo
  have i4 := hs.hhi
  rw [hS] at i1 i2 i3 i4
  push_cast at c1 c2 c3 c4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by norm_num)]; linarith
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by norm_num)]; linarith
  · rw [le_div_iff₀ (by norm_num)]; linarith
theorem inv0 : Inv st0 := inv_init
def Outcome : Prop := let n : ℕ := 262144; let K : ℝ := 10^24; let a := ∑ k ∈ Icc 2 n, |Λ k-1|; let g := ∑ k ∈ Icc 2 n, |Λ k-1|/k; let h := ∑ k ∈ Icc 2 n, |Λ k-1|/sqrt k; (12476649250079015569476094≤K*log 262144 ∧ K*log 262144≤12476649250079015569566651) ∧ K*a≤477888975817635016584541668106 ∧ (∀ m : ℕ, 1 ≤ m → m ≤ n → (∑ k ∈ Icc 2 m, |Λ k-1|) ≤ 2*((m:ℝ)-1)) ∧ (17449983839991197009902800≤K*g ∧ K*g≤17449983839991197010175300) ∧ (1830786393656811592391579253≤K*h ∧ K*h≤1830786393656811609844833993)
theorem bounds_of_seed (h : Inv st95) : Outcome := by
  have scale : (S : ℝ) = 10^24 := by norm_num [S]
  simp only [Outcome, ← scale]
  exact ⟨⟨h.llo,h.lhi⟩,h.ahi,h.hist,⟨h.glo,h.ghi⟩,h.hlo,h.hhi⟩
theorem inv1 : Inv st1 := inv_checkSeg (a:=st0) (b:=st1) (by decide +kernel) inv0
theorem inv2 : Inv st2 := inv_checkSeg (a:=st1) (b:=st2) (by decide +kernel) inv1
theorem inv3 : Inv st3 := inv_checkSeg (a:=st2) (b:=st3) (by decide +kernel) inv2
theorem inv4 : Inv st4 := inv_checkSeg (a:=st3) (b:=st4) (by decide +kernel) inv3
theorem inv5 : Inv st5 := inv_checkSeg (a:=st4) (b:=st5) (by decide +kernel) inv4
theorem inv6 : Inv st6 := inv_checkSeg (a:=st5) (b:=st6) (by decide +kernel) inv5
theorem inv7 : Inv st7 := inv_checkSeg (a:=st6) (b:=st7) (by decide +kernel) inv6
theorem inv8 : Inv st8 := inv_checkSeg (a:=st7) (b:=st8) (by decide +kernel) inv7
theorem inv9 : Inv st9 := inv_checkSeg (a:=st8) (b:=st9) (by decide +kernel) inv8
theorem inv10 : Inv st10 := inv_checkSeg (a:=st9) (b:=st10) (by decide +kernel) inv9
theorem inv11 : Inv st11 := inv_checkSeg (a:=st10) (b:=st11) (by decide +kernel) inv10
theorem inv12 : Inv st12 := inv_checkSeg (a:=st11) (b:=st12) (by decide +kernel) inv11
theorem inv13 : Inv st13 := inv_checkSeg (a:=st12) (b:=st13) (by decide +kernel) inv12
theorem inv14 : Inv st14 := inv_checkSeg (a:=st13) (b:=st14) (by decide +kernel) inv13
theorem inv15 : Inv st15 := inv_checkSeg (a:=st14) (b:=st15) (by decide +kernel) inv14
theorem inv16 : Inv st16 := inv_checkSeg (a:=st15) (b:=st16) (by decide +kernel) inv15
theorem inv17 : Inv st17 := inv_checkSeg (a:=st16) (b:=st17) (by decide +kernel) inv16
theorem inv18 : Inv st18 := inv_checkSeg (a:=st17) (b:=st18) (by decide +kernel) inv17
theorem inv19 : Inv st19 := inv_checkSeg (a:=st18) (b:=st19) (by decide +kernel) inv18
theorem inv20 : Inv st20 := inv_checkSeg (a:=st19) (b:=st20) (by decide +kernel) inv19
theorem inv21 : Inv st21 := inv_checkSeg (a:=st20) (b:=st21) (by decide +kernel) inv20
theorem inv22 : Inv st22 := inv_checkSeg (a:=st21) (b:=st22) (by decide +kernel) inv21
theorem inv23 : Inv st23 := inv_checkSeg (a:=st22) (b:=st23) (by decide +kernel) inv22
theorem inv24 : Inv st24 := inv_checkSeg (a:=st23) (b:=st24) (by decide +kernel) inv23
theorem inv25 : Inv st25 := inv_checkSeg (a:=st24) (b:=st25) (by decide +kernel) inv24
theorem inv26 : Inv st26 := inv_checkSeg (a:=st25) (b:=st26) (by decide +kernel) inv25
theorem inv27 : Inv st27 := inv_checkSeg (a:=st26) (b:=st27) (by decide +kernel) inv26
theorem inv28 : Inv st28 := inv_checkSeg (a:=st27) (b:=st28) (by decide +kernel) inv27
theorem inv29 : Inv st29 := inv_checkSeg (a:=st28) (b:=st29) (by decide +kernel) inv28
theorem inv30 : Inv st30 := inv_checkSeg (a:=st29) (b:=st30) (by decide +kernel) inv29
theorem inv31 : Inv st31 := inv_checkSeg (a:=st30) (b:=st31) (by decide +kernel) inv30
theorem inv32 : Inv st32 := inv_checkSeg (a:=st31) (b:=st32) (by decide +kernel) inv31
theorem inv33 : Inv st33 := inv_checkSeg (a:=st32) (b:=st33) (by decide +kernel) inv32
theorem inv34 : Inv st34 := inv_checkSeg (a:=st33) (b:=st34) (by decide +kernel) inv33
theorem inv35 : Inv st35 := inv_checkSeg (a:=st34) (b:=st35) (by decide +kernel) inv34
theorem inv36 : Inv st36 := inv_checkSeg (a:=st35) (b:=st36) (by decide +kernel) inv35
theorem inv37 : Inv st37 := inv_checkSeg (a:=st36) (b:=st37) (by decide +kernel) inv36
theorem inv38 : Inv st38 := inv_checkSeg (a:=st37) (b:=st38) (by decide +kernel) inv37
theorem inv39 : Inv st39 := inv_checkSeg (a:=st38) (b:=st39) (by decide +kernel) inv38
theorem inv40 : Inv st40 := inv_checkSeg (a:=st39) (b:=st40) (by decide +kernel) inv39
theorem inv41 : Inv st41 := inv_checkSeg (a:=st40) (b:=st41) (by decide +kernel) inv40
theorem inv42 : Inv st42 := inv_checkSeg (a:=st41) (b:=st42) (by decide +kernel) inv41
theorem inv43 : Inv st43 := inv_checkSeg (a:=st42) (b:=st43) (by decide +kernel) inv42
theorem inv44 : Inv st44 := inv_checkSeg (a:=st43) (b:=st44) (by decide +kernel) inv43
theorem inv45 : Inv st45 := inv_checkSeg (a:=st44) (b:=st45) (by decide +kernel) inv44
theorem inv46 : Inv st46 := inv_checkSeg (a:=st45) (b:=st46) (by decide +kernel) inv45
theorem inv47 : Inv st47 := inv_checkSeg (a:=st46) (b:=st47) (by decide +kernel) inv46
theorem inv48 : Inv st48 := inv_checkSeg (a:=st47) (b:=st48) (by decide +kernel) inv47
theorem inv49 : Inv st49 := inv_checkSeg (a:=st48) (b:=st49) (by decide +kernel) inv48
theorem inv50 : Inv st50 := inv_checkSeg (a:=st49) (b:=st50) (by decide +kernel) inv49
theorem inv51 : Inv st51 := inv_checkSeg (a:=st50) (b:=st51) (by decide +kernel) inv50
theorem inv52 : Inv st52 := inv_checkSeg (a:=st51) (b:=st52) (by decide +kernel) inv51
theorem inv53 : Inv st53 := inv_checkSeg (a:=st52) (b:=st53) (by decide +kernel) inv52
theorem inv54 : Inv st54 := inv_checkSeg (a:=st53) (b:=st54) (by decide +kernel) inv53
theorem inv55 : Inv st55 := inv_checkSeg (a:=st54) (b:=st55) (by decide +kernel) inv54
theorem inv56 : Inv st56 := inv_checkSeg (a:=st55) (b:=st56) (by decide +kernel) inv55
theorem inv57 : Inv st57 := inv_checkSeg (a:=st56) (b:=st57) (by decide +kernel) inv56
theorem inv58 : Inv st58 := inv_checkSeg (a:=st57) (b:=st58) (by decide +kernel) inv57
theorem inv59 : Inv st59 := inv_checkSeg (a:=st58) (b:=st59) (by decide +kernel) inv58
theorem inv60 : Inv st60 := inv_checkSeg (a:=st59) (b:=st60) (by decide +kernel) inv59
theorem inv61 : Inv st61 := inv_checkSeg (a:=st60) (b:=st61) (by decide +kernel) inv60
theorem inv62 : Inv st62 := inv_checkSeg (a:=st61) (b:=st62) (by decide +kernel) inv61
theorem inv63 : Inv st63 := inv_checkSeg (a:=st62) (b:=st63) (by decide +kernel) inv62
theorem inv64 : Inv st64 := inv_checkSeg (a:=st63) (b:=st64) (by decide +kernel) inv63
theorem inv65 : Inv st65 := inv_checkSeg (a:=st64) (b:=st65) (by decide +kernel) inv64
theorem inv66 : Inv st66 := inv_checkSeg (a:=st65) (b:=st66) (by decide +kernel) inv65
theorem inv67 : Inv st67 := inv_checkSeg (a:=st66) (b:=st67) (by decide +kernel) inv66
theorem inv68 : Inv st68 := inv_checkSeg (a:=st67) (b:=st68) (by decide +kernel) inv67
theorem inv69 : Inv st69 := inv_checkSeg (a:=st68) (b:=st69) (by decide +kernel) inv68
theorem inv70 : Inv st70 := inv_checkSeg (a:=st69) (b:=st70) (by decide +kernel) inv69
theorem inv71 : Inv st71 := inv_checkSeg (a:=st70) (b:=st71) (by decide +kernel) inv70
theorem inv72 : Inv st72 := inv_checkSeg (a:=st71) (b:=st72) (by decide +kernel) inv71
theorem inv73 : Inv st73 := inv_checkSeg (a:=st72) (b:=st73) (by decide +kernel) inv72
theorem inv74 : Inv st74 := inv_checkSeg (a:=st73) (b:=st74) (by decide +kernel) inv73
theorem inv75 : Inv st75 := inv_checkSeg (a:=st74) (b:=st75) (by decide +kernel) inv74
theorem inv76 : Inv st76 := inv_checkSeg (a:=st75) (b:=st76) (by decide +kernel) inv75
theorem inv77 : Inv st77 := inv_checkSeg (a:=st76) (b:=st77) (by decide +kernel) inv76
theorem inv78 : Inv st78 := inv_checkSeg (a:=st77) (b:=st78) (by decide +kernel) inv77
theorem inv79 : Inv st79 := inv_checkSeg (a:=st78) (b:=st79) (by decide +kernel) inv78
theorem inv80 : Inv st80 := inv_checkSeg (a:=st79) (b:=st80) (by decide +kernel) inv79
theorem inv81 : Inv st81 := inv_checkSeg (a:=st80) (b:=st81) (by decide +kernel) inv80
theorem inv82 : Inv st82 := inv_checkSeg (a:=st81) (b:=st82) (by decide +kernel) inv81
theorem inv83 : Inv st83 := inv_checkSeg (a:=st82) (b:=st83) (by decide +kernel) inv82
theorem inv84 : Inv st84 := inv_checkSeg (a:=st83) (b:=st84) (by decide +kernel) inv83
theorem inv85 : Inv st85 := inv_checkSeg (a:=st84) (b:=st85) (by decide +kernel) inv84
theorem inv86 : Inv st86 := inv_checkSeg (a:=st85) (b:=st86) (by decide +kernel) inv85
theorem inv87 : Inv st87 := inv_checkSeg (a:=st86) (b:=st87) (by decide +kernel) inv86
theorem inv88 : Inv st88 := inv_checkSeg (a:=st87) (b:=st88) (by decide +kernel) inv87
theorem inv89 : Inv st89 := inv_checkSeg (a:=st88) (b:=st89) (by decide +kernel) inv88
theorem inv90 : Inv st90 := inv_checkSeg (a:=st89) (b:=st90) (by decide +kernel) inv89
theorem inv91 : Inv st91 := inv_checkSeg (a:=st90) (b:=st91) (by decide +kernel) inv90
theorem inv92 : Inv st92 := inv_checkSeg (a:=st91) (b:=st92) (by decide +kernel) inv91
theorem inv93 : Inv st93 := inv_checkSeg (a:=st92) (b:=st93) (by decide +kernel) inv92
theorem inv94 : Inv st94 := inv_checkSeg (a:=st93) (b:=st94) (by decide +kernel) inv93
theorem inv95 : Inv st95 := inv_checkSeg (a:=st94) (b:=st95) (by decide +kernel) inv94
def word (i : ℕ) : ℕ := 7631061658281823781858740085699372946083092693150335970296645480761569243097319033997390433840861110568798421457233660594637968924391789608024634382461313327028597429221141139677587541962004401452686260744091573600792405369117566849560397141521229809672625808531568936972570960844957824778493375933352656925554523817111102034204802287851546128761294824849741234348485686740688149004763638588143296276016505311585330746994261565956080001779928810234335519244321932911139555799886333672460352551823302969866353096709122806991683670157049906995346191852379108880349745934844127984349207583760930480040736207792859371299824581491513286820486168337727211907858462004710482718944239948647851310193401363269399537557171264597900379290394427248214575471782756196463697192276975121334957302582850475107780389630346446012666738348329835330323633386973033855276677927345821648420683756615984514500395010 / 2^(78*i)
def row (i : ℕ) : GHRow :=
  let n := word i % 2^21
  let g := word i / 2^21 % 2^25
  let h := word i / 2^46 % 2^32
  ⟨n,g,g+3,h,h+3⟩
def Enclosed (r : GHRow) : Prop :=
  (r.gLo:ℝ)/10^6≤G r.N ∧ G r.N≤(r.gHi:ℝ)/10^6 ∧
  (r.hLo:ℝ)/10^6≤H r.N ∧ H r.N≤(r.hHi:ℝ)/10^6
set_option maxRecDepth 20000 in
theorem enclosed (i : Fin 38) : Enclosed (row i) := by
  fin_cases i
  · exact row_of_inv (inv1) _ rfl (by decide +kernel)
  · exact row_of_inv (inv2) _ rfl (by decide +kernel)
  · exact row_of_inv (inv3) _ rfl (by decide +kernel)
  · exact row_of_inv (inv4) _ rfl (by decide +kernel)
  · exact row_of_inv (inv5) _ rfl (by decide +kernel)
  · exact row_of_inv (inv6) _ rfl (by decide +kernel)
  · exact row_of_inv (inv7) _ rfl (by decide +kernel)
  · exact row_of_inv (inv8) _ rfl (by decide +kernel)
  · exact row_of_inv (inv9) _ rfl (by decide +kernel)
  · exact row_of_inv (inv10) _ rfl (by decide +kernel)
  · exact row_of_inv (inv11) _ rfl (by decide +kernel)
  · exact row_of_inv (inv12) _ rfl (by decide +kernel)
  · exact row_of_inv (inv13) _ rfl (by decide +kernel)
  · exact row_of_inv (inv14) _ rfl (by decide +kernel)
  · exact row_of_inv (inv15) _ rfl (by decide +kernel)
  · exact row_of_inv (inv16) _ rfl (by decide +kernel)
  · exact row_of_inv (inv17) _ rfl (by decide +kernel)
  · exact row_of_inv (inv18) _ rfl (by decide +kernel)
  · exact row_of_inv (inv19) _ rfl (by decide +kernel)
  · exact row_of_inv (inv20) _ rfl (by decide +kernel)
  · exact row_of_inv (inv21) _ rfl (by decide +kernel)
  · exact row_of_inv (inv22) _ rfl (by decide +kernel)
  · exact row_of_inv (inv24) _ rfl (by decide +kernel)
  · exact row_of_inv (inv25) _ rfl (by decide +kernel)
  · exact row_of_inv (inv26) _ rfl (by decide +kernel)
  · exact row_of_inv (inv28) _ rfl (by decide +kernel)
  · exact row_of_inv (inv31) _ rfl (by decide +kernel)
  · exact row_of_inv (inv32) _ rfl (by decide +kernel)
  · exact row_of_inv (inv35) _ rfl (by decide +kernel)
  · exact row_of_inv (inv39) _ rfl (by decide +kernel)
  · exact row_of_inv (inv42) _ rfl (by decide +kernel)
  · exact row_of_inv (inv45) _ rfl (by decide +kernel)
  · exact row_of_inv (inv52) _ rfl (by decide +kernel)
  · exact row_of_inv (inv60) _ rfl (by decide +kernel)
  · exact row_of_inv (inv61) _ rfl (by decide +kernel)
  · exact row_of_inv (inv73) _ rfl (by decide +kernel)
  · exact row_of_inv (inv88) _ rfl (by decide +kernel)
  · exact row_of_inv (inv95) _ rfl (by decide +kernel)
theorem checkedPoints : ∀ i : ℕ, i<38 → ∀ b : Bool, let r : ℕ := 7631061658281823781858740085699372946083092693150335970296645480761569243097319033997390433840861110568798421457233660594637968924391789608024634382461313327028597429221141139677587541962004401452686260744091573600792405369117566849560397141521229809672625808531568936972570960844957824778493375933352656925554523817111102034204802287851546128761294824849741234348485686740688149004763638588143296276016505311585330746994261565956080001779928810234335519244321932911139555799886333672460352551823302969866353096709122806991683670157049906995346191852379108880349745934844127984349207583760930480040736207792859371299824581491513286820486168337727211907858462004710482718944239948647851310193401363269399537557171264597900379290394427248214575471782756196463697192276975121334957302582850475107780389630346446012666738348329835330323633386973033855276677927345821648420683756615984514500395010/2^(78*i); let n : ℕ := r%2^21; let q : ℕ := if b then r/2^46%2^32 else r/2^21%2^25; let x : ℝ := ∑ k ∈ Icc 2 n, |Λ k-1|/(if b then sqrt k else (k:ℝ)); (q:ℝ)/10^6≤x ∧ x≤(q+3:ℕ)/10^6 := by
  intro i inside b
  have v := enclosed ⟨i,inside⟩
  cases b
  · exact ⟨v.1,v.2.1⟩
  · exact ⟨v.2.2.1,v.2.2.2⟩
end TernaryGoldbach.RSBounds.LambdaInputs.Cert
open TernaryGoldbach.RSBounds.LambdaInputs.Cert
theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
  refine ⟨?_,checkedPoints⟩
  exact bounds_of_seed (inv95)
