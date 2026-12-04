import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H2_R2_H1_R1

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H2_R2_H1_R1_H2_R1
open Finset ArithmeticFunction

def H1 : Prop :=
  (∑ k ∈ Icc 1 1048575, moebius k) = 257 →
  1073741824 * (∑ t ∈ Ico 1 1048576, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 896190338997 →
    (∑ k ∈ Icc 1 134742015, moebius k) = 470 ∧
    1073741824 * (∑ t ∈ Ico 1 134742016, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 9640236835298 ∧
    ∀ n : ℕ, 600000 < n → 1048576 ≤ n → n < 134742016 →
      (|(∑ k ∈ Icc 1 n, (moebius k : ℝ))| + (∑ t ∈ Ico 1 n, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) + Real.log n) * Real.log ((n:ℝ)+1) ≤ 0.03*n

def H2 : Prop :=
  (∑ k ∈ Icc 1 134742015, moebius k) = 470 →
  1073741824 * (∑ t ∈ Ico 1 134742016, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 9640236835298 →
    (∑ k ∈ Icc 1 268435455, moebius k) = (-1703 : ℤ) ∧
    1073741824 * (∑ t ∈ Ico 1 268435456, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 14239179209960 ∧
    ∀ n : ℕ, 600000 < n → 134742016 ≤ n → n < 268435456 →
      (|(∑ k ∈ Icc 1 n, (moebius k : ℝ))| + (∑ t ∈ Ico 1 n, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) + Real.log n) * Real.log ((n:ℝ)+1) ≤ 0.03*n

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H2_R2_H1_R1.H2 := by
  intro c1 c2 initial budget
  obtain ⟨m1,w1,h1⟩ := c1 initial budget
  obtain ⟨m2,w2,h2⟩ := c2 m1 w1
  refine ⟨m2,w2,?_⟩
  intro n domain lo hi
  by_cases cut1 : n < 134742016
  · exact h1 n domain (by omega) cut1
  exact h2 n domain (by omega) hi
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H2_R2_H1_R1_H2_R1
