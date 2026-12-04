import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H2_R1
open Finset ArithmeticFunction

def H1 : Prop := |(∑ k ∈ Icc 1 2718279999, moebius k) - (-9225 : ℤ)| ≤ 20000

def H2 : Prop := |(∑ k ∈ Icc 1 2718279999, moebius k) - (-9225 : ℤ)| ≤ 20000 →
  |(∑ k ∈ Icc 1 2720377151, moebius k) - (-9864 : ℤ)| ≤ 20000 ∧ ∀ n : ℕ, 2718280000 ≤ n → n < 2720377152 → (1000000 : ℤ) * |(∑ k ∈ Icc 1 n, moebius k)| ≤ (641:ℤ)*n

def H3 : Prop := |(∑ k ∈ Icc 1 2720377151, moebius k) - (-9864 : ℤ)| ≤ 20000 →
  ∀ n : ℕ, 2720377152 ≤ n → n < 4481690000 → (1000000 : ℤ) * |(∑ k ∈ Icc 1 n, moebius k)| ≤ (641:ℤ)*n

theorem main : H1 → H2 → H3 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1.H2 := by
  intro anchor first rest n lo hi
  obtain ⟨next,front⟩ := first anchor
  have h : (1000000:ℤ) * |(∑ k ∈ Icc 1 n, moebius k)| ≤ (641:ℤ)*n := by
    by_cases cut : n < 2720377152
    · exact front n lo cut
    · exact rest next n (by omega) hi
  have r : (1000000:ℝ) * |((∑ k ∈ Icc 1 n, moebius k) : ℝ)| ≤ (641:ℝ)*n := by exact_mod_cast h
  push_cast at r
  linarith
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H2_R1
