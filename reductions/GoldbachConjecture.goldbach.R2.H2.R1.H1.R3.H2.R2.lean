import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R2

def H1 : Prop := (∀ x : ℝ, Real.exp 22 ≤ x → |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x) ∧ (∀ x : ℝ, 1500 ≤ x → x ≤ 10^10 → |Chebyshev.psi x - x| ≤ (4/5) * Real.sqrt x)

def H2 : Prop := ∀ n : ℕ, 33 ≤ n → n ≤ 10^9 → 10^6 * (∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k)^2 ≤ 326041*(n : ℤ)

def H3 : Prop := ∀ n : ℕ, 11815 ≤ n → n ≤ 600000 → |∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) / k| * Real.log ((n : ℝ) + 1) ≤ 0.03

def H4 : Prop := ∀ x : ℝ, 11815 ≤ x → (∀ x : ℝ, Real.exp 22 ≤ x → |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x) → (∀ x : ℝ, 1500 ≤ x → x ≤ 10^10 → |Chebyshev.psi x - x| ≤ (4/5) * Real.sqrt x) → (∀ n : ℕ, 33 ≤ n → n ≤ 10^9 → 10^6 * (∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k)^2 ≤ 326041*(n : ℤ)) → (∀ n : ℕ, 11815 ≤ n → n ≤ 600000 → |∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) / k| * Real.log ((n : ℝ) + 1) ≤ 0.03) → |∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius k : ℝ) / k| ≤ 0.03 / Real.log x

theorem main : H1 → H2 → H3 → H4 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3.H2 := by
  intro psi mertens small transfer x hx
  exact transfer x hx psi.1 psi.2 mertens small

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R2
