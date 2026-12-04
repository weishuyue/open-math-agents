import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H2_R2

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H2_R2_H1_R1
open Finset ArithmeticFunction

def H1 : Prop :=
  (∑ k ∈ Icc 1 0, moebius k) = 0 →
  1073741824 * (∑ t ∈ Ico 1 1, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 0 →
    (∑ k ∈ Icc 1 1048575, moebius k) = 257 ∧
    1073741824 * (∑ t ∈ Ico 1 1048576, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 896190338997 ∧
    ∀ n : ℕ, 600000 < n → 1 ≤ n → n < 1048576 → (|(∑ k ∈ Icc 1 n, (moebius k : ℝ))| + (∑ t ∈ Ico 1 n, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) + Real.log n) * Real.log ((n:ℝ)+1) ≤ 0.03*n

def H2 : Prop :=
  (∑ k ∈ Icc 1 1048575, moebius k) = 257 →
  1073741824 * (∑ t ∈ Ico 1 1048576, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 896190338997 →
    (∑ k ∈ Icc 1 268435455, moebius k) = (-1703 : ℤ) ∧
    1073741824 * (∑ t ∈ Ico 1 268435456, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 14239179209960 ∧
    ∀ n : ℕ, 600000 < n → 1048576 ≤ n → n < 268435456 → (|(∑ k ∈ Icc 1 n, (moebius k : ℝ))| + (∑ t ∈ Ico 1 n, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) + Real.log n) * Real.log ((n:ℝ)+1) ≤ 0.03*n

def H3 : Prop :=
  (∑ k ∈ Icc 1 268435455, moebius k) = (-1703 : ℤ) →
  1073741824 * (∑ t ∈ Ico 1 268435456, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 14239179209960 →
    (∑ k ∈ Icc 1 536870911, moebius k) = 6222 ∧
    1073741824 * (∑ t ∈ Ico 1 536870912, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 19285165457490 ∧
    ∀ n : ℕ, 600000 < n → 268435456 ≤ n → n < 536870912 → (|(∑ k ∈ Icc 1 n, (moebius k : ℝ))| + (∑ t ∈ Ico 1 n, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) + Real.log n) * Real.log ((n:ℝ)+1) ≤ 0.03*n

def H4 : Prop :=
  (∑ k ∈ Icc 1 536870911, moebius k) = 6222 →
  1073741824 * (∑ t ∈ Ico 1 536870912, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 19285165457490 →
    (∑ k ∈ Icc 1 999999999, moebius k) = (-222 : ℤ) ∧
    1073741824 * (∑ t ∈ Ico 1 1000000000, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 27083751337942 ∧
    ∀ n : ℕ, 600000 < n → 536870912 ≤ n → n < 1000000000 → (|(∑ k ∈ Icc 1 n, (moebius k : ℝ))| + (∑ t ∈ Ico 1 n, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) + Real.log n) * Real.log ((n:ℝ)+1) ≤ 0.03*n

theorem main : H1 → H2 → H3 → H4 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H2_R2.H1 := by
  intro c1 c2 c3 c4 n small hi
  obtain ⟨m1,w1,h1⟩ := c1 (by simp) (by simp)
  by_cases a : n < 1048576
  · exact h1 n small (by omega) a
  obtain ⟨m2,w2,h2⟩ := c2 m1 w1
  by_cases b : n < 268435456
  · exact h2 n small (by omega) b
  obtain ⟨m3,w3,h3⟩ := c3 m2 w2
  by_cases c : n < 536870912
  · exact h3 n small (by omega) c
  exact (c4 m3 w3).2.2 n small (by omega) (by norm_num at hi; omega)
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H2_R2_H1_R1
