import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H2_R2_H1_R1_H2_R1

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1
open Finset ArithmeticFunction

def H1 : Prop :=
  (∑ k ∈ Icc 1 1048575, moebius k) = 257 →
  1073741824 * (∑ t ∈ Ico 1 1048576, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 896190338997 →
    (∑ k ∈ Icc 1 34340863, moebius k) = 115 ∧
    1073741824 * (∑ t ∈ Ico 1 34340864, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 4861416610806 ∧
    ∀ n : ℕ, 600000 < n → 1048576 ≤ n → n < 34340864 →
      (|(∑ k ∈ Icc 1 n, (moebius k : ℝ))| + (∑ t ∈ Ico 1 n, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) + Real.log n) * Real.log ((n:ℝ)+1) ≤ 0.03*n

def H2 : Prop :=
  (∑ k ∈ Icc 1 34340863, moebius k) = 115 →
  1073741824 * (∑ t ∈ Ico 1 34340864, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 4861416610806 →
    (∑ k ∈ Icc 1 67895295, moebius k) = (-65 : ℤ) ∧
    1073741824 * (∑ t ∈ Ico 1 67895296, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 7082596902123 ∧
    ∀ n : ℕ, 600000 < n → 34340864 ≤ n → n < 67895296 →
      (|(∑ k ∈ Icc 1 n, (moebius k : ℝ))| + (∑ t ∈ Ico 1 n, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) + Real.log n) * Real.log ((n:ℝ)+1) ≤ 0.03*n

def H3 : Prop :=
  (∑ k ∈ Icc 1 67895295, moebius k) = (-65 : ℤ) →
  1073741824 * (∑ t ∈ Ico 1 67895296, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 7082596902123 →
    (∑ k ∈ Icc 1 101187583, moebius k) = 2095 ∧
    1073741824 * (∑ t ∈ Ico 1 101187584, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 8548351456024 ∧
    ∀ n : ℕ, 600000 < n → 67895296 ≤ n → n < 101187584 →
      (|(∑ k ∈ Icc 1 n, (moebius k : ℝ))| + (∑ t ∈ Ico 1 n, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) + Real.log n) * Real.log ((n:ℝ)+1) ≤ 0.03*n

def H4 : Prop :=
  (∑ k ∈ Icc 1 101187583, moebius k) = 2095 →
  1073741824 * (∑ t ∈ Ico 1 101187584, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 8548351456024 →
    (∑ k ∈ Icc 1 134742015, moebius k) = 470 ∧
    1073741824 * (∑ t ∈ Ico 1 134742016, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 9640236835298 ∧
    ∀ n : ℕ, 600000 < n → 101187584 ≤ n → n < 134742016 →
      (|(∑ k ∈ Icc 1 n, (moebius k : ℝ))| + (∑ t ∈ Ico 1 n, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) + Real.log n) * Real.log ((n:ℝ)+1) ≤ 0.03*n

theorem main : H1 → H2 → H3 → H4 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro c1 c2 c3 c4 initial budget
  obtain ⟨m1,w1,h1⟩ := c1 initial budget
  obtain ⟨m2,w2,h2⟩ := c2 m1 w1
  obtain ⟨m3,w3,h3⟩ := c3 m2 w2
  obtain ⟨m4,w4,h4⟩ := c4 m3 w3
  refine ⟨m4,w4,?_⟩
  intro n domain lo hi
  by_cases cut1 : n < 34340864
  · exact h1 n domain (by omega) cut1
  by_cases cut2 : n < 67895296
  · exact h2 n domain (by omega) cut2
  by_cases cut3 : n < 101187584
  · exact h3 n domain (by omega) cut3
  exact h4 n domain (by omega) hi
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H2_R2_H1_R1_H2_R1_H1_R1
