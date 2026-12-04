import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H2_R2_H1_R1

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H2_R2_H1_R1_H4_R1
open Finset ArithmeticFunction

def H1 : Prop :=
  (∑ k ∈ Icc 1 536870911, moebius k) = 6222 →
  1073741824 * (∑ t ∈ Ico 1 536870912, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 19285165457490 →
    (∑ k ∈ Icc 1 805306367, moebius k) = 408 ∧
    1073741824 * (∑ t ∈ Ico 1 805306368, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 24402449378489 ∧
    ∀ n : ℕ, 600000 < n → 536870912 ≤ n → n < 805306368 →
      (|(∑ k ∈ Icc 1 n, (moebius k : ℝ))| + (∑ t ∈ Ico 1 n, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) + Real.log n) * Real.log ((n:ℝ)+1) ≤ 0.03*n

def H2 : Prop :=
  (∑ k ∈ Icc 1 805306367, moebius k) = 408 →
  1073741824 * (∑ t ∈ Ico 1 805306368, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 24402449378489 →
    (∑ k ∈ Icc 1 939524095, moebius k) = 7474 ∧
    1073741824 * (∑ t ∈ Ico 1 939524096, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 26274260082594 ∧
    ∀ n : ℕ, 600000 < n → 805306368 ≤ n → n < 939524096 →
      (|(∑ k ∈ Icc 1 n, (moebius k : ℝ))| + (∑ t ∈ Ico 1 n, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) + Real.log n) * Real.log ((n:ℝ)+1) ≤ 0.03*n

def H3 : Prop :=
  (∑ k ∈ Icc 1 939524095, moebius k) = 7474 →
  1073741824 * (∑ t ∈ Ico 1 939524096, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 26274260082594 →
    (∑ k ∈ Icc 1 999817215, moebius k) = (-194 : ℤ) ∧
    1073741824 * (∑ t ∈ Ico 1 999817216, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 27082117514276 ∧
    ∀ n : ℕ, 600000 < n → 939524096 ≤ n → n < 999817216 →
      (|(∑ k ∈ Icc 1 n, (moebius k : ℝ))| + (∑ t ∈ Ico 1 n, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) + Real.log n) * Real.log ((n:ℝ)+1) ≤ 0.03*n

def H4 : Prop :=
  (∑ k ∈ Icc 1 999817215, moebius k) = (-194 : ℤ) →
  1073741824 * (∑ t ∈ Ico 1 999817216, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 27082117514276 →
    (∑ k ∈ Icc 1 999999999, moebius k) = (-222 : ℤ) ∧
    1073741824 * (∑ t ∈ Ico 1 1000000000, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 27083751337942 ∧
    ∀ n : ℕ, 600000 < n → 999817216 ≤ n → n < 1000000000 →
      (|(∑ k ∈ Icc 1 n, (moebius k : ℝ))| + (∑ t ∈ Ico 1 n, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) + Real.log n) * Real.log ((n:ℝ)+1) ≤ 0.03*n

theorem main : H1 → H2 → H3 → H4 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H2_R2_H1_R1.H4 := by
  intro c1 c2 c3 c4 initial budget
  obtain ⟨m1,w1,h1⟩ := c1 initial budget
  obtain ⟨m2,w2,h2⟩ := c2 m1 w1
  obtain ⟨m3,w3,h3⟩ := c3 m2 w2
  obtain ⟨m4,w4,h4⟩ := c4 m3 w3
  refine ⟨m4,w4,?_⟩
  intro n domain lo hi
  by_cases cut1 : n < 805306368
  · exact h1 n domain (by omega) cut1
  by_cases cut2 : n < 939524096
  · exact h2 n domain (by omega) cut2
  by_cases cut3 : n < 999817216
  · exact h3 n domain (by omega) cut3
  exact h4 n domain (by omega) hi
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H2_R2_H1_R1_H4_R1
