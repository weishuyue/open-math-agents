import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1

/-! Corollary 11 of Helfgott's Möbius estimate. Two explicit bounds on the logarithmically
weighted sum N(t) and a finite initial sum control every integer in the infinite tail. -/
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1
open Finset ArithmeticFunction

def H1 : Prop :=
  (∑ t ∈ Ico 1 (10^9), |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1/(t:ℝ))) ≤ 36113 ∧
  (∀ t : ℕ, 10^9 ≤ t → t < 942467*10^53 → |(∑ k ∈ Icc 1 t, (moebius k : ℝ) * Real.log k)| ≤ 0.017*t)

def H2 : Prop :=
  ∀ t : ℕ, 942467*10^53 ≤ t → |(∑ k ∈ Icc 1 t, (moebius k : ℝ) * Real.log k)| ≤ 0.014*t

def H3 : Prop :=
  ∀ n : ℕ, 306985*10^64 ≤ n → (∑ t ∈ Ico 1 (10^9), |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1/(t:ℝ))) ≤ 36113 →
    (∀ t : ℕ, 10^9 ≤ t → t < 942467*10^53 → |(∑ k ∈ Icc 1 t, (moebius k : ℝ) * Real.log k)| ≤ 0.017*t) → (∀ t : ℕ, 942467*10^53 ≤ t → |(∑ k ∈ Icc 1 t, (moebius k : ℝ) * Real.log k)| ≤ 0.014*t) →
    |(∑ k ∈ Icc 1 n, (moebius k : ℝ)/k)| * Real.log ((n:ℝ)+1) ≤ 0.03

theorem main : H1 → H2 → H3 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1.H4 := by
  intro initial tail transfer n hn
  exact transfer n hn initial.1 initial.2 tail

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1
