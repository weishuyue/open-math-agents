import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H1_R2
open Finset ArithmeticFunction

def H1 : Prop := |(∑ k ∈ Icc 1 999999999, moebius k) - (-222 : ℤ)| ≤ 20000

def H2 : Prop := |(∑ k ∈ Icc 1 999999999, moebius k) - (-222 : ℤ)| ≤ 20000 →
  |(∑ k ∈ Icc 1 1002097151, moebius k) - (846 : ℤ)| ≤ 20000 ∧ ∀ n : ℕ, 1000000000 ≤ n → n < 1002097152 → (1000000 : ℤ) * |(∑ k ∈ Icc 1 n, moebius k)| ≤ (820:ℤ)*n

def H3 : Prop := |(∑ k ∈ Icc 1 1002097151, moebius k) - (846 : ℤ)| ≤ 20000 →
  ∀ n : ℕ, 1002097152 ≤ n → n < 2718280000 → (1000000 : ℤ) * |(∑ k ∈ Icc 1 n, moebius k)| ≤ (820:ℤ)*n

theorem main : H1 → H2 → H3 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1.H1 := by
  intro anchor first rest n lo hi
  obtain ⟨next,front⟩ := first anchor
  have h : (1000000:ℤ) * |(∑ k ∈ Icc 1 n, moebius k)| ≤ (820:ℤ)*n := by
    by_cases cut : n < 1002097152
    · exact front n (by norm_num at lo; omega) cut
    · exact rest next n (by omega) hi
  have r : (1000000:ℝ) * |((∑ k ∈ Icc 1 n, moebius k) : ℝ)| ≤ (820:ℝ)*n := by exact_mod_cast h
  push_cast at r
  linarith
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H1_R2
