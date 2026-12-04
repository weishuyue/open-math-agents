import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H2_R2_H1_R1_H4_R1

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H2_R2_H1_R1_H4_R1_H1_R1
open Finset ArithmeticFunction

def H1 : Prop :=
  (∑ k ∈ Icc 1 536870911, moebius k) = 6222 →
  1073741824 * (∑ t ∈ Ico 1 536870912, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 19285165457490 →
    (∑ k ∈ Icc 1 671088639, moebius k) = (-4225 : ℤ) ∧
    1073741824 * (∑ t ∈ Ico 1 671088640, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 22077096467218 ∧
    ∀ n : ℕ, 600000 < n → 536870912 ≤ n → n < 671088640 →
      (|(∑ k ∈ Icc 1 n, (moebius k : ℝ))| + (∑ t ∈ Ico 1 n, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) + Real.log n) * Real.log ((n:ℝ)+1) ≤ 0.03*n

def H2 : Prop :=
  (∑ k ∈ Icc 1 671088639, moebius k) = (-4225 : ℤ) →
  1073741824 * (∑ t ∈ Ico 1 671088640, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 22077096467218 →
    (∑ k ∈ Icc 1 805306367, moebius k) = 408 ∧
    1073741824 * (∑ t ∈ Ico 1 805306368, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 24402449378489 ∧
    ∀ n : ℕ, 600000 < n → 671088640 ≤ n → n < 805306368 →
      (|(∑ k ∈ Icc 1 n, (moebius k : ℝ))| + (∑ t ∈ Ico 1 n, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) + Real.log n) * Real.log ((n:ℝ)+1) ≤ 0.03*n

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H2_R2_H1_R1_H4_R1.H1 := by
  intro c1 c2 initial budget
  obtain ⟨m1,w1,h1⟩ := c1 initial budget
  obtain ⟨m2,w2,h2⟩ := c2 m1 w1
  refine ⟨m2,w2,?_⟩
  intro n domain lo hi
  by_cases cut1 : n < 671088640
  · exact h1 n domain (by omega) cut1
  exact h2 n domain (by omega) hi
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H2_R2_H1_R1_H4_R1_H1_R1
