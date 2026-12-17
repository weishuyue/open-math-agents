import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3

/-! Standalone local Goldbach H1 proof material. -/

section
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1
open Finset ArithmeticFunction
def H1 : Prop :=
  ∀ n : ℕ, 11815 ≤ n → n ≤ 600000 →
    |∑ d ∈ Icc 1 n, (moebius d : ℝ) / d| * Real.log ((n : ℝ) + 1) ≤ 0.03
def H2 : Prop :=
  ∀ n : ℕ, 600000 < n → n < 10^9 →
    |∑ d ∈ Icc 1 n, (moebius d : ℝ) / d| * Real.log ((n : ℝ) + 1) ≤ 0.03
def H3 : Prop :=
  ∀ n : ℕ, 10^9 ≤ n → n < 306985 * 10^64 →
    |∑ d ∈ Icc 1 n, (moebius d : ℝ) / d| * Real.log ((n : ℝ) + 1) ≤ 0.03
def H4 : Prop :=
  ∀ n : ℕ, 306985 * 10^64 ≤ n →
    |∑ d ∈ Icc 1 n, (moebius d : ℝ) / d| * Real.log ((n : ℝ) + 1) ≤ 0.03
theorem main : H1 → H2 → H3 → H4 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3.H2 := by
  intro a b c d x hx
  have lower : 11815 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have cell : |∑ k ∈ Icc 1 ⌊x⌋₊, (moebius k : ℝ) / k| *
      Real.log ((⌊x⌋₊ : ℝ) + 1) ≤ 0.03 := by
    by_cases small : ⌊x⌋₊ ≤ 600000
    · exact a _ lower small
    by_cases medium : ⌊x⌋₊ < 10^9
    · exact b _ (lt_of_not_ge small) medium
    by_cases large : ⌊x⌋₊ < 306985 * 10^64
    · exact c _ (le_of_not_gt medium) large
    · exact d _ (le_of_not_gt large)
  have logs := Real.log_le_log (by linarith : 0 < x) (Nat.lt_floor_add_one x).le
  exact (le_div_iff₀ (Real.log_pos (by linarith : 1 < x))).mpr
    ((mul_le_mul_of_nonneg_left logs (abs_nonneg _)).trans cell)
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1
end
