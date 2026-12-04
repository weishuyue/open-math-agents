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
def st95 : State := ⟨262144, 262144, 12476649250079015569476094, 12476649250079015569566651, 477888975817635016584541668106, 17449983839991197009902800, 17449983839991197010175300, 1830786393656811592391579253, 1830786393656811609844833993, 512000000000000000⟩
def st96 : State := ⟨266240, 266239, 12492149680598311617232897, 12492149680598311617324627, 485465826389901453694797650540, 17478662794811715364779993, 17478662794811715365056714, 1845527325207038903330015898, 1845527325207038920812012580, 515984495891107177⟩
def st97 : State := ⟨270336, 270329, 12507395014707870036976792, 12507395014707870037069718, 493131744095392770834788742229, 17507237406919513556241556, 17507237406919513556522491, 1860327648506087114867415095, 1860327648506087132378051108, 519938457896701463⟩
def st98 : State := ⟨274432, 274423, 12522425990563213338570824, 12522425990563213338664902, 500600997848284126657442394973, 17534661507285343139735759, 17534661507285343140020895, 1874639762323766026521443334, 1874639762323766044059565021, 523862577399836798⟩
def st99 : State := ⟨278528, 278503, 12537184110284276937966183, 12537184110284276938061414, 508129691140321905512174264048, 17561894341079438314151840, 17561894341079438314441184, 1888958516725240268613487420, 1888958516725240286178904735, 527757520079060550⟩
def st100 : State := ⟨282624, 282617, 12551847903120381101885656, 12551847903120381101982059, 515738191769918679811049198995, 17589011604594741863115826, 17589011604594741863409367, 1903322388129634749034492830, 1903322388129634766627091802, 531623927226756790⟩
def st101 : State := ⟨286720, 286711, 12566230018767113185659389, 12566230018767113185756934, 523234212350895149864599765664, 17615344312891171913238958, 17615344312891171913536717, 1917371931947904517911226394, 1917371931947904535530220644, 535462416981808350⟩
def st102 : State := ⟨290816, 290803, 12580401340956926227124351, 12580401340956926227223029, 530713778720166118812688141957, 17641243133323973592141247, 17641243133323973592443205, 1931289946866924023115420634, 1931289946866924040760376247, 539273585483286952⟩
def st103 : State := ⟨294912, 294911, 12594428894887636217345214, 12594428894887636217445010, 538138529665506771018169112981, 17666595857056081033458693, 17666595857056081033764839, 1945009891570140438174232084, 1945009891570140455844602173, 543058007951268498⟩
def st104 : State := ⟨299008, 298999, 12608195507885625336631469, 12608195507885625336732373, 545542116487983837342903446614, 17691528639287435525329701, 17691528639287435525640053, 1958596329504291712429488996, 1958596329504291730124853449, 546816239700321994⟩
def st105 : State := ⟨303104, 303097, 12621808165273388141561861, 12621808165273388141663934, 553136985331391952519839667928, 17716756151976331040897108, 17716756151976331041211677, 1972438255138697952977996623, 1972438255138697970698653684, 550548817090728113⟩
def st106 : State := ⟨307200, 307189, 12635218472322891114651747, 12635218472322891114755027, 560846686133474780692553668130, 17742021916794942745112537, 17742021916794942745431334, 1986395001087099340654961015, 1986395001087099358400951126, 554256258422040733⟩
def st107 : State := ⟨311296, 311293, 12648489869829303146251103, 12648489869829303146355493, 568256645901712897305543852261, 17765983097961764239255530, 17765983097961764239578544, 1999719817991899114911045881, 1999719817991899132681059392, 557939064773206214⟩
def st108 : State := ⟨315392, 315389, 12661562076555385868362480, 12661562076555385868468011, 575804867346808251064090905301, 17790073149466849747190908, 17790073149466849747518127, 2013204491267610711122542963, 2013204491267610728916711395, 561597720793095811⟩
def st109 : State := ⟨316227, 316223, 12664202939885100955894638, 12664202939885100956000414, 577386268040068467015100421453, 17795080663538865067268611, 17795080663538865067596688, 2016018542620722599200718558, 2016018542620722616999908511, 562340644093951295⟩
def st110 : State := ⟨319488, 319483, 12674459343246408192560819, 12674459343246408192667539, 583564351304252945772953492218, 17814516945261732539124632, 17814516945261732539456070, 2026976585457053307682060831, 2026976585457053325500741892, 565232695444982198⟩
def st111 : State := ⟨323584, 323581, 12687204747980413026508995, 12687204747980413026616838, 591131594308928113867538807722, 17838053089397921174734606, 17838053089397921175070254, 2040322113495265195063861152, 2040322113495265212906143979, 568844442708197686⟩
def st112 : State := ⟨327680, 327673, 12699771438860360544854002, 12699771438860360544962989, 598786555926298037659062812308, 17861560690378588498742249, 17861560690378588499082101, 2053736627686001662780769548, 2053736627686001680646627373, 572433402239946162⟩
def st113 : State := ⟨331776, 331769, 12712194222596673602204516, 12712194222596673602314624, 606340611389180548184153630006, 17884470524472336498986574, 17884470524472336499330623, 2066891915645844182628553408, 2066891915645844200517386755, 576000000000000000⟩
def st114 : State := ⟨335872, 335857, 12724440753115888291285212, 12724440753115888291396440, 613860129209426829920117173693, 17906996136953043835450206, 17906996136953043835798464, 2079906569412432445483776601, 2079906569412432463395200900, 579544648840794664⟩
def st115 : State := ⟨339968, 339959, 12736580301085704197327198, 12736580301085704197439533, 621346930529781738331024236985, 17929153670403566242776266, 17929153670403566243128742, 2092786342456564661295989711, 2092786342456564679229636417, 583067749065235128⟩
def st116 : State := ⟨344064, 344053, 12748550994255449580244530, 12748550994255449580357984, 628912777621055267310493747249, 17951275699052178812552595, 17951275699052178812909266, 2105723551879587013273500123, 2105723551879587031229335304, 586569688954347520⟩
def st117 : State := ⟨348160, 348149, 12760385828041420449336368, 12760385828041420449450945, 636497607047629145815333712996, 17973190592740686560268745, 17973190592740686560629619, 2118616195028885942227281863, 2118616195028885960205098921, 590050845266744787⟩
def st118 : State := ⟨352256, 352249, 12772093590864065190656605, 12772093590864065190772306, 644086261689423346933372233170, 17994859884991725010651890, 17994859884991725011016955, 2131439622977294302110325860, 2131439622977294320109879474, 593511583711725040⟩
def st119 : State := ⟨356352, 356351, 12783671479155909545672584, 12783671479155909545789421, 651717380957587649832804118516, 18016399456827836866361350, 18016399456827836866730606, 2144260332292742025151648246, 2144260332292742043172809634, 596952259397684162⟩
def st120 : State := ⟨360448, 360439, 12795078011958264506391301, 12795078011958264506509220, 659153966366566758577108797385, 18037148958667099643974532, 18037148958667099644347985, 2156682290294213184374618134, 2156682290294213202416593860, 600373217257398982⟩
def st121 : State := ⟨364544, 364543, 12806399793294631212321708, 12806399793294631212440720, 666689068805266947672166960160, 18057934095906471303844920, 18057934095906471304222579, 2169196990754250451735668878, 2169196990754250469798496542, 603774792451622643⟩
def st122 : State := ⟨368640, 368633, 12817556848154043065747843, 12817556848154043065867987, 674292558851944050159883685466, 18078675426975121209267189, 18078675426975121209649028, 2181755099714685529260049648, 2181755099714685547343686802, 607157310752328831⟩
def st123 : State := ⟨372736, 372733, 12828617624611770696434253, 12828617624611770696555422, 681571164304813661726725110309, 18098309657018363151559987, 18098309657018363151946003, 2193709573756368344780416588, 2193709573756368362883750369, 610521088906845215⟩
def st124 : State := ⟨376832, 376823, 12839530860161162076698597, 12839530860161162076820903, 689246846084461548804809917235, 18118789788679862441136537, 18118789788679862441526746, 2206247459579277005471200411, 2206247459579277023595084148, 613866434984028101⟩
def st125 : State := ⟨380928, 380917, 12850336782607537165383127, 12850336782607537165506504, 696720061871260006255352417760, 18138514243993195054139683, 18138514243993195054534088, 2218388495598670509721724615, 2218388495598670527865399040, 617193648703549119⟩
def st126 : State := ⟨385024, 385013, 12861032378933621070792083, 12861032378933621070916539, 704261768092750099908513934670, 18158206380571526487206546, 18158206380571526487605133, 2230575043791216896089124738, 2230575043791216914252558971, 620503021749290113⟩
def st127 : State := ⟨389120, 389117, 12871635348586217258915949, 12871635348586217259041466, 711750336002007489440024639216, 18177553983251976716443471, 18177553983251976716846254, 2242611882697279419252871771, 2242611882697279437435720451, 623794838067773690⟩
def st128 : State := ⟨393216, 393209, 12882096556108150966180934, 12882096556108150966307596, 719544122517735451546588944854, 18197477561133674638610922, 18197477561133674639017904, 2255073012461544535756024020, 2255073012461544553958868880, 627069374152493593⟩
def st129 : State := ⟨397312, 397303, 12892454492743222914199955, 12892454492743222914327675, 727036938047853376186230269530, 18216434843011299210611812, 18216434843011299211023000, 2266991195878226967051081932, 2266991195878226985272951297, 630326899314950702⟩
def st130 : State := ⟨401408, 401407, 12902731154155945164876902, 12902731154155945165005682, 734559206729332963431525777332, 18235271634230442273946831, 18235271634230442274362222, 2278894770883280805744977480, 2278894770883280823985751573, 633567675943146581⟩
def st131 : State := ⟨405504, 405499, 12912873686443318479695203, 12912873686443318479825004, 741938466282797243525973215923, 18253561726038983023797411, 18253561726038983024216996, 2290512302802157890264546778, 2290512302802157908523676328, 636791959748236771⟩
def st132 : State := ⟨409600, 409597, 12922929028461862859877032, 12922929028461862860007901, 749495466046379756217956372727, 18272103766522753308399682, 18272103766522753308823469, 2302349612410817349605507411, 2302349612410817367883247784, 640000000000000000⟩
def st133 : State := ⟨413696, 413689, 12932869762780071326750647, 12932869762780071326882578, 757009853308490171259923678020, 18290359674362492769586649, 18290359674362492770014629, 2314062070876811078640452391, 2314062070876811096936516890, 643192039751736977⟩
def st134 : State := ⟨417792, 417773, 12942693501794251609211481, 12942693501794251609344503, 764627805263580064089597398179, 18308684159345254652324011, 18308684159345254652756187, 2325877093646116835879870610, 2325877093646116854194329872, 646368316055172989⟩
def st135 : State := ⟨421696, 421691, 12952028097320515100223633, 12952028097320515100357676, 771864253791186613440470360439, 18325925288977681299018039, 18325925288977681299454217, 2337046888745498427247719981, 2337046888745498445579487062, 649381243954581737⟩
def st136 : State := ⟨421888, 421847, 12952397968035950460564754, 12952397968035950460698843, 772209584171545278040583728041, 18326744045890630555548073, 18326744045890630555984447, 2337578623298516665340179960, 2337578623298516683672768892, 649529060165902045⟩
def st137 : State := ⟨425984, 425977, 12962140633183633371069539, 12962140633183633371204701, 779811911768401731016889603485, 18344677389463163891344856, 18344677389463163891785437, 2349254876628749405431083361, 2349254876628749423781675919, 652674497739876458⟩
def st138 : State := ⟨430080, 430061, 12971682338073617174339733, 12971682338073617174475965, 787388976361377488816018187034, 18362378107942273529007073, 18362378107942273529451854, 2360835862283289672190356405, 2360835862283289690558719670, 655804849021414296⟩
def st139 : State := ⟨434176, 434167, 12981184531695573238726152, 12981184531695573238863483, 795052339117939503884687253503, 18380112006962415061184287, 18380112006962415061633251, 2372493523117971076386848432, 2372493523117971094773017316, 658920329023168020⟩
def st140 : State := ⟨438272, 438271, 12990592719490562719893902, 12990592719490562720032303, 802628795075707198655893831382, 18397482313318753927643266, 18397482313318753928096425, 2383965450575562822616378245, 2383965450575562841019987709, 662021147698470430⟩
def st141 : State := ⟨442368, 442367, 12999895133279665740740015, 12999895133279665740879479, 810210308851104452505464940215, 18414700151728593325654639, 18414700151728593326111995, 2395390731524900554207669085, 2395390731524900572628566838, 665107510106448880⟩
def st142 : State := ⟨446464, 446461, 13009107329459168576278501, 13009107329459168576419035, 817871716687907677373167449608, 18431940873569309079488270, 18431940873569309079949827, 2406883684580154374664005247, 2406883684580154393102215841, 668179616570275211⟩
def st143 : State := ⟨450560, 450557, 13018239874108911007802051, 13018239874108911007943597, 825348995982857756573752652015, 18448610379007135884038778, 18448610379007135884504514, 2418048017525743244457714067, 2418048017525743262912662891, 671237662828896990⟩
def st144 : State := ⟨454656, 454637, 13027254577321746582923138, 13027254577321746583065695, 832756304460255149788690616994, 18464977201589294348492922, 18464977201589294348962841, 2429058643844178464911600660, 2429058643844178483382983832, 674281840182575286⟩
def st145 : State := ⟨458752, 458747, 13036254138819997608932715, 13036254138819997609076307, 840287678573315509171669961200, 18481468685343206984522331, 18481468685343206984996446, 2440203298501363860941777486, 2440203298501363879429722199, 677312335632535191⟩
def st146 : State := ⟨462848, 462841, 13045138861561788164315044, 13045138861561788164459628, 847673797649441863549405111465, 18497498024810441213355964, 18497498024810441213834265, 2451084218179759174994083498, 2451084218179759193498124897, 680329332015017562⟩
def st147 : State := ⟨466944, 466919, 13053911074069797441370672, 13053911074069797441516301, 855243850659595006930836023744, 18513782289990490501240726, 18513782289990490501723214, 2462187035739658723117294039, 2462187035739658741637690748, 683333008130003917⟩
def st148 : State := ⟨471040, 471007, 13062628234883870151647976, 13062628234883870151794696, 863000162204718542963028520242, 18530320600341587400177895, 18530320600341587400664578, 2473512938957435215665519282, 2473512938957435234202529062, 686323538864870931⟩
def st149 : State := ⟨475136, 475109, 13071299530375930110080400, 13071299530375930110228168, 870593342106563365430298361812, 18546370999181316064474140, 18546370999181316064965028, 2484552566426396174473819520, 2484552566426396193026951430, 689301095313216516⟩
def st150 : State := ⟨479232, 479231, 13079938014842914181722674, 13079938014842914181871512, 878260218233431202884131852924, 18562438525174542739668756, 18562438525174542740163841, 2495651554515669300405800854, 2495651554515669318975073636, 692265844889085944⟩
def st151 : State := ⟨483328, 483323, 13088440446189761906040920, 13088440446189761906190795, 885847742907089252865167043467, 18578203881787318706171752, 18578203881787318706671025, 2506588640637179154493493079, 2506588640637179173078603122, 695217951436813806⟩
def st152 : State := ⟨487424, 487423, 13096887608226877803965538, 13096887608226877804116397, 893204997945687924591093298113, 18593361618859899200019645, 18593361618859899200523107, 2517148904222865793740644383, 2517148904222865812340979673, 698157575336685722⟩
def st153 : State := ⟨491520, 491503, 13105223322314718195502410, 13105223322314718195654347, 900913377964420418489909734974, 18609110549454824286083534, 18609110549454824286591186, 2528167005840650755219902021, 2528167005840650773836060804, 701084873606612625⟩
def st154 : State := ⟨495616, 495613, 13113550659224417771235142, 13113550659224417771388135, 908555691353538092355027220929, 18624593515384001132520326, 18624593515384001133032189, 2539044758656460104954969613, 2539044758656460123586684750, 704000000000000000⟩
def st155 : State := ⟨499712, 499711, 13121785210297934028028468, 13121785210297934028182517, 916176024105795709799826990869, 18639905148251503572905565, 18639905148251503573421620, 2549846590376129311821439017, 2549846590376129330468538842, 706903105099984689⟩
def st156 : State := ⟨503808, 503803, 13129940597626863462871801, 13129940597626863463026847, 923592076419976602256887994195, 18654685771534314309316416, 18654685771534314309836656, 2560316247615539458928605487, 2560316247615539477590555195, 709794336410202698⟩
def st157 : State := ⟨507904, 507901, 13138041825678912188165005, 13138041825678912188321086, 931195258592398000004435982599, 18669716815463918600234565, 18669716815463918600758986, 2571006598886801976338531302, 2571006598886801995015585064, 712673838442242806⟩
def st158 : State := ⟨512000, 511997, 13146074044629478631999876, 13146074044629478632156985, 938778733463158210650285063687, 18684587684859845889380953, 18684587684859845889909563, 2581626048621608457979801144, 2581626048621608476671798487, 715541752799932702⟩
def st159 : State := ⟨516096, 516091, 13154038385503851889659692, 13154038385503851889817793, 946219749025175530736663272520, 18699063195247256182229583, 18699063195247256182762376, 2592004505121137762187232868, 2592004505121137780893775741, 718398218260596746⟩
def st160 : State := ⟨520192, 520151, 13161874433019542558800104, 13161874433019542558959277, 953980103470699270308061209387, 18714041560799752867909806, 18714041560799752868446803, 2602785844286780154105770730, 2602785844286780172827368432, 721243370853417272⟩
def st161 : State := ⟨524288, 524288, 13169796430638960878867931, 13169796430638960879028149, 961614986159989578764567702523, 18728661294368596694796265, 18728661294368596695337469, 2613350871834481995899820271, 2613350871834482014636111812, 724077343935024664⟩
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
def Seed : Prop := let n : ℕ := 262144; let K : ℝ := 10^24; let a := ∑ k ∈ Icc 2 n, |Λ k-1|; let g := ∑ k ∈ Icc 2 n, |Λ k-1|/k; let h := ∑ k ∈ Icc 2 n, |Λ k-1|/sqrt k; (12476649250079015569476094≤K*log 262144 ∧ K*log 262144≤12476649250079015569566651) ∧ K*a≤477888975817635016584541668106 ∧ (∀ m : ℕ, 1 ≤ m → m ≤ n → (∑ k ∈ Icc 2 m, |Λ k-1|) ≤ 2*((m:ℝ)-1)) ∧ (17449983839991197009902800≤K*g ∧ K*g≤17449983839991197010175300) ∧ (1830786393656811592391579253≤K*h ∧ K*h≤1830786393656811609844833993)
theorem seed_of_bounds (h : Seed) : Inv st95 := by
  have scale : (S : ℝ) = 10^24 := by norm_num [S]
  simp only [Seed, ← scale] at h
  exact ⟨by decide,by decide,by decide,by decide,h.1.1,h.1.2,h.2.1,h.2.2.1,
   h.2.2.2.1.1,h.2.2.2.1.2,h.2.2.2.2.1,h.2.2.2.2.2⟩
def Outcome : Prop := let n : ℕ := 524288; let K : ℝ := 10^24; let a := ∑ k ∈ Icc 2 n, |Λ k-1|; let g := ∑ k ∈ Icc 2 n, |Λ k-1|/k; let h := ∑ k ∈ Icc 2 n, |Λ k-1|/sqrt k; (13169796430638960878867931≤K*log 524288 ∧ K*log 524288≤13169796430638960879028149) ∧ K*a≤961614986159989578764567702523 ∧ (∀ m : ℕ, 1 ≤ m → m ≤ n → (∑ k ∈ Icc 2 m, |Λ k-1|) ≤ 2*((m:ℝ)-1)) ∧ (18728661294368596694796265≤K*g ∧ K*g≤18728661294368596695337469) ∧ (2613350871834481995899820271≤K*h ∧ K*h≤2613350871834482014636111812)
theorem bounds_of_seed (h : Inv st161) : Outcome := by
  have scale : (S : ℝ) = 10^24 := by norm_num [S]
  simp only [Outcome, ← scale]
  exact ⟨⟨h.llo,h.lhi⟩,h.ahi,h.hist,⟨h.glo,h.ghi⟩,h.hlo,h.hhi⟩
theorem inv96 (seed : Inv st95) : Inv st96 := inv_checkSeg (a:=st95) (b:=st96) (by decide +kernel) seed
theorem inv97 (seed : Inv st95) : Inv st97 := inv_checkSeg (a:=st96) (b:=st97) (by decide +kernel) (inv96 seed)
theorem inv98 (seed : Inv st95) : Inv st98 := inv_checkSeg (a:=st97) (b:=st98) (by decide +kernel) (inv97 seed)
theorem inv99 (seed : Inv st95) : Inv st99 := inv_checkSeg (a:=st98) (b:=st99) (by decide +kernel) (inv98 seed)
theorem inv100 (seed : Inv st95) : Inv st100 := inv_checkSeg (a:=st99) (b:=st100) (by decide +kernel) (inv99 seed)
theorem inv101 (seed : Inv st95) : Inv st101 := inv_checkSeg (a:=st100) (b:=st101) (by decide +kernel) (inv100 seed)
theorem inv102 (seed : Inv st95) : Inv st102 := inv_checkSeg (a:=st101) (b:=st102) (by decide +kernel) (inv101 seed)
theorem inv103 (seed : Inv st95) : Inv st103 := inv_checkSeg (a:=st102) (b:=st103) (by decide +kernel) (inv102 seed)
theorem inv104 (seed : Inv st95) : Inv st104 := inv_checkSeg (a:=st103) (b:=st104) (by decide +kernel) (inv103 seed)
theorem inv105 (seed : Inv st95) : Inv st105 := inv_checkSeg (a:=st104) (b:=st105) (by decide +kernel) (inv104 seed)
theorem inv106 (seed : Inv st95) : Inv st106 := inv_checkSeg (a:=st105) (b:=st106) (by decide +kernel) (inv105 seed)
theorem inv107 (seed : Inv st95) : Inv st107 := inv_checkSeg (a:=st106) (b:=st107) (by decide +kernel) (inv106 seed)
theorem inv108 (seed : Inv st95) : Inv st108 := inv_checkSeg (a:=st107) (b:=st108) (by decide +kernel) (inv107 seed)
theorem inv109 (seed : Inv st95) : Inv st109 := inv_checkSeg (a:=st108) (b:=st109) (by decide +kernel) (inv108 seed)
theorem inv110 (seed : Inv st95) : Inv st110 := inv_checkSeg (a:=st109) (b:=st110) (by decide +kernel) (inv109 seed)
theorem inv111 (seed : Inv st95) : Inv st111 := inv_checkSeg (a:=st110) (b:=st111) (by decide +kernel) (inv110 seed)
theorem inv112 (seed : Inv st95) : Inv st112 := inv_checkSeg (a:=st111) (b:=st112) (by decide +kernel) (inv111 seed)
theorem inv113 (seed : Inv st95) : Inv st113 := inv_checkSeg (a:=st112) (b:=st113) (by decide +kernel) (inv112 seed)
theorem inv114 (seed : Inv st95) : Inv st114 := inv_checkSeg (a:=st113) (b:=st114) (by decide +kernel) (inv113 seed)
theorem inv115 (seed : Inv st95) : Inv st115 := inv_checkSeg (a:=st114) (b:=st115) (by decide +kernel) (inv114 seed)
theorem inv116 (seed : Inv st95) : Inv st116 := inv_checkSeg (a:=st115) (b:=st116) (by decide +kernel) (inv115 seed)
theorem inv117 (seed : Inv st95) : Inv st117 := inv_checkSeg (a:=st116) (b:=st117) (by decide +kernel) (inv116 seed)
theorem inv118 (seed : Inv st95) : Inv st118 := inv_checkSeg (a:=st117) (b:=st118) (by decide +kernel) (inv117 seed)
theorem inv119 (seed : Inv st95) : Inv st119 := inv_checkSeg (a:=st118) (b:=st119) (by decide +kernel) (inv118 seed)
theorem inv120 (seed : Inv st95) : Inv st120 := inv_checkSeg (a:=st119) (b:=st120) (by decide +kernel) (inv119 seed)
theorem inv121 (seed : Inv st95) : Inv st121 := inv_checkSeg (a:=st120) (b:=st121) (by decide +kernel) (inv120 seed)
theorem inv122 (seed : Inv st95) : Inv st122 := inv_checkSeg (a:=st121) (b:=st122) (by decide +kernel) (inv121 seed)
theorem inv123 (seed : Inv st95) : Inv st123 := inv_checkSeg (a:=st122) (b:=st123) (by decide +kernel) (inv122 seed)
theorem inv124 (seed : Inv st95) : Inv st124 := inv_checkSeg (a:=st123) (b:=st124) (by decide +kernel) (inv123 seed)
theorem inv125 (seed : Inv st95) : Inv st125 := inv_checkSeg (a:=st124) (b:=st125) (by decide +kernel) (inv124 seed)
theorem inv126 (seed : Inv st95) : Inv st126 := inv_checkSeg (a:=st125) (b:=st126) (by decide +kernel) (inv125 seed)
theorem inv127 (seed : Inv st95) : Inv st127 := inv_checkSeg (a:=st126) (b:=st127) (by decide +kernel) (inv126 seed)
theorem inv128 (seed : Inv st95) : Inv st128 := inv_checkSeg (a:=st127) (b:=st128) (by decide +kernel) (inv127 seed)
theorem inv129 (seed : Inv st95) : Inv st129 := inv_checkSeg (a:=st128) (b:=st129) (by decide +kernel) (inv128 seed)
theorem inv130 (seed : Inv st95) : Inv st130 := inv_checkSeg (a:=st129) (b:=st130) (by decide +kernel) (inv129 seed)
theorem inv131 (seed : Inv st95) : Inv st131 := inv_checkSeg (a:=st130) (b:=st131) (by decide +kernel) (inv130 seed)
theorem inv132 (seed : Inv st95) : Inv st132 := inv_checkSeg (a:=st131) (b:=st132) (by decide +kernel) (inv131 seed)
theorem inv133 (seed : Inv st95) : Inv st133 := inv_checkSeg (a:=st132) (b:=st133) (by decide +kernel) (inv132 seed)
theorem inv134 (seed : Inv st95) : Inv st134 := inv_checkSeg (a:=st133) (b:=st134) (by decide +kernel) (inv133 seed)
theorem inv135 (seed : Inv st95) : Inv st135 := inv_checkSeg (a:=st134) (b:=st135) (by decide +kernel) (inv134 seed)
theorem inv136 (seed : Inv st95) : Inv st136 := inv_checkSeg (a:=st135) (b:=st136) (by decide +kernel) (inv135 seed)
theorem inv137 (seed : Inv st95) : Inv st137 := inv_checkSeg (a:=st136) (b:=st137) (by decide +kernel) (inv136 seed)
theorem inv138 (seed : Inv st95) : Inv st138 := inv_checkSeg (a:=st137) (b:=st138) (by decide +kernel) (inv137 seed)
theorem inv139 (seed : Inv st95) : Inv st139 := inv_checkSeg (a:=st138) (b:=st139) (by decide +kernel) (inv138 seed)
theorem inv140 (seed : Inv st95) : Inv st140 := inv_checkSeg (a:=st139) (b:=st140) (by decide +kernel) (inv139 seed)
theorem inv141 (seed : Inv st95) : Inv st141 := inv_checkSeg (a:=st140) (b:=st141) (by decide +kernel) (inv140 seed)
theorem inv142 (seed : Inv st95) : Inv st142 := inv_checkSeg (a:=st141) (b:=st142) (by decide +kernel) (inv141 seed)
theorem inv143 (seed : Inv st95) : Inv st143 := inv_checkSeg (a:=st142) (b:=st143) (by decide +kernel) (inv142 seed)
theorem inv144 (seed : Inv st95) : Inv st144 := inv_checkSeg (a:=st143) (b:=st144) (by decide +kernel) (inv143 seed)
theorem inv145 (seed : Inv st95) : Inv st145 := inv_checkSeg (a:=st144) (b:=st145) (by decide +kernel) (inv144 seed)
theorem inv146 (seed : Inv st95) : Inv st146 := inv_checkSeg (a:=st145) (b:=st146) (by decide +kernel) (inv145 seed)
theorem inv147 (seed : Inv st95) : Inv st147 := inv_checkSeg (a:=st146) (b:=st147) (by decide +kernel) (inv146 seed)
theorem inv148 (seed : Inv st95) : Inv st148 := inv_checkSeg (a:=st147) (b:=st148) (by decide +kernel) (inv147 seed)
theorem inv149 (seed : Inv st95) : Inv st149 := inv_checkSeg (a:=st148) (b:=st149) (by decide +kernel) (inv148 seed)
theorem inv150 (seed : Inv st95) : Inv st150 := inv_checkSeg (a:=st149) (b:=st150) (by decide +kernel) (inv149 seed)
theorem inv151 (seed : Inv st95) : Inv st151 := inv_checkSeg (a:=st150) (b:=st151) (by decide +kernel) (inv150 seed)
theorem inv152 (seed : Inv st95) : Inv st152 := inv_checkSeg (a:=st151) (b:=st152) (by decide +kernel) (inv151 seed)
theorem inv153 (seed : Inv st95) : Inv st153 := inv_checkSeg (a:=st152) (b:=st153) (by decide +kernel) (inv152 seed)
theorem inv154 (seed : Inv st95) : Inv st154 := inv_checkSeg (a:=st153) (b:=st154) (by decide +kernel) (inv153 seed)
theorem inv155 (seed : Inv st95) : Inv st155 := inv_checkSeg (a:=st154) (b:=st155) (by decide +kernel) (inv154 seed)
theorem inv156 (seed : Inv st95) : Inv st156 := inv_checkSeg (a:=st155) (b:=st156) (by decide +kernel) (inv155 seed)
theorem inv157 (seed : Inv st95) : Inv st157 := inv_checkSeg (a:=st156) (b:=st157) (by decide +kernel) (inv156 seed)
theorem inv158 (seed : Inv st95) : Inv st158 := inv_checkSeg (a:=st157) (b:=st158) (by decide +kernel) (inv157 seed)
theorem inv159 (seed : Inv st95) : Inv st159 := inv_checkSeg (a:=st158) (b:=st159) (by decide +kernel) (inv158 seed)
theorem inv160 (seed : Inv st95) : Inv st160 := inv_checkSeg (a:=st159) (b:=st160) (by decide +kernel) (inv159 seed)
theorem inv161 (seed : Inv st95) : Inv st161 := inv_checkSeg (a:=st160) (b:=st161) (by decide +kernel) (inv160 seed)
def word (i : ℕ) : ℕ := 16797971747589021507576208030904328487961015696355599579270764957061955 / 2^(78*i)
def row (i : ℕ) : GHRow :=
  let n := word i % 2^21
  let g := word i / 2^21 % 2^25
  let h := word i / 2^46 % 2^32
  ⟨n,g,g+3,h,h+3⟩
def Enclosed (r : GHRow) : Prop :=
  (r.gLo:ℝ)/10^6≤G r.N ∧ G r.N≤(r.gHi:ℝ)/10^6 ∧
  (r.hLo:ℝ)/10^6≤H r.N ∧ H r.N≤(r.hHi:ℝ)/10^6
set_option maxRecDepth 20000 in
theorem enclosed (seed : Inv st95) (i : Fin 3) : Enclosed (row i) := by
  fin_cases i
  · exact row_of_inv (inv109 seed) _ rfl (by decide +kernel)
  · exact row_of_inv (inv135 seed) _ rfl (by decide +kernel)
  · exact row_of_inv (inv161 seed) _ rfl (by decide +kernel)
theorem checkedPoints (seed : Inv st95) : ∀ i : ℕ, i<3 → ∀ b : Bool, let r : ℕ := 16797971747589021507576208030904328487961015696355599579270764957061955/2^(78*i); let n : ℕ := r%2^21; let q : ℕ := if b then r/2^46%2^32 else r/2^21%2^25; let x : ℝ := ∑ k ∈ Icc 2 n, |Λ k-1|/(if b then sqrt k else (k:ℝ)); (q:ℝ)/10^6≤x ∧ x≤(q+3:ℕ)/10^6 := by
  intro i inside b
  have v := enclosed seed ⟨i,inside⟩
  cases b
  · exact ⟨v.1,v.2.1⟩
  · exact ⟨v.2.2.1,v.2.2.2⟩
end TernaryGoldbach.RSBounds.LambdaInputs.Cert
open TernaryGoldbach.RSBounds.LambdaInputs.Cert
theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro bound
  have seed := seed_of_bounds bound
  refine ⟨?_,checkedPoints seed⟩
  exact bounds_of_seed (inv161 seed)
