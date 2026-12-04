import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H2_R2
open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, 600000 < n → n < 10^9 →
    (|(∑ k ∈ Icc 1 n, (moebius k : ℝ))| + (∑ t ∈ Ico 1 n, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1/(t:ℝ))) + Real.log n) * Real.log ((n:ℝ)+1) ≤ 0.03*n

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → |(∑ k ∈ Icc 1 n, (moebius k : ℝ)/k)| *(n:ℝ) ≤ |(∑ k ∈ Icc 1 n, (moebius k : ℝ))| + (∑ t ∈ Ico 1 n, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1/(t:ℝ))) + Real.log n

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1.H2 := by
  intro prices transfer n hn hn'
  have nr : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have lg : 0 ≤ Real.log ((n:ℝ)+1) := Real.log_nonneg (by linarith)
  apply (mul_le_mul_iff_left₀ nr).mp
  calc
    _ = (|(∑ k ∈ Icc 1 n, (moebius k : ℝ)/k)| *(n:ℝ))*Real.log ((n:ℝ)+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (transfer n (by omega)) lg
    _ ≤ _ := prices n hn hn'

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H2_R2
