import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1

/-! Proposition 10 of Helfgott's Möbius estimate gives the induction beyond the 208 finite
cells from the initial estimates for N, the prime-power weights, and the effective ψ bound. -/
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1
open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ x : ℝ, Real.exp 22 ≤ x → |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x

def H2 : Prop :=
  ∀ x : ℝ, 1500 ≤ x → x ≤ 10^10 → |Chebyshev.psi x - x| ≤ (4/5) * Real.sqrt x

def H3 : Prop :=
  (∑ t ∈ Ico 1 (10^9), |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1/(t:ℝ))) ≤ 36113 ∧
  (∀ t : ℕ, 10^9 ≤ t → t < 306985*10^64 → |(∑ k ∈ Icc 1 t, (moebius k : ℝ) * Real.log k)| ≤ 0.017*t) ∧
  (∀ t : ℕ, 942467*10^53 ≤ t → t < 306985*10^64 → |(∑ k ∈ Icc 1 t, (moebius k : ℝ) * Real.log k)| ≤ 0.014*t)

def H4 : Prop :=
  ∀ t : ℕ, 306985*10^64 ≤ t → (∀ x : ℝ, Real.exp 22 ≤ x → |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x) →
    (∀ x : ℝ, 1500 ≤ x → x ≤ 10^10 → |Chebyshev.psi x - x| ≤ (4/5) * Real.sqrt x) →
    ((∑ t ∈ Ico 1 (10^9), |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1/(t:ℝ))) ≤ 36113 ∧ (∀ t : ℕ, 10^9 ≤ t → t < 306985*10^64 → |(∑ k ∈ Icc 1 t, (moebius k : ℝ) * Real.log k)| ≤ 0.017*t) ∧ (∀ t : ℕ, 942467*10^53 ≤ t → t < 306985*10^64 → |(∑ k ∈ Icc 1 t, (moebius k : ℝ) * Real.log k)| ≤ 0.014*t)) →
    |(∑ k ∈ Icc 1 t, (moebius k : ℝ) * Real.log k)| ≤ 0.014*t

theorem main : H1 → H2 → H3 → H4 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1.H2 := by
  intro psi cert initial induct t ht
  by_cases inside : t < 306985*10^64
  · exact initial.2.2 t ht inside
  · exact induct t (le_of_not_gt inside) psi cert initial

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1
