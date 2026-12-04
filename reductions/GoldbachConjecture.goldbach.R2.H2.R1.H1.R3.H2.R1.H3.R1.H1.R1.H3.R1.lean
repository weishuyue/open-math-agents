import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1

def H1 : Prop := ∀ x : ℝ, Real.exp 22 ≤ x → |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x

def H2 : Prop := ∀ x : ℝ, 1500 ≤ x → x ≤ 10^10 → |Chebyshev.psi x - x| ≤ (4/5) * Real.sqrt x

def H3 : Prop := ∀ n : ℕ, 33 ≤ n → n ≤ 10^9 → 10^6 * (∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k)^2 ≤ 326041*(n : ℤ)

def H4 : Prop := ∀ n : ℕ, 4481690000 ≤ n → n < 306985 * 10^64 → (∀ x : ℝ, Real.exp 22 ≤ x → |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x) → (∀ x : ℝ, 1500 ≤ x → x ≤ 10^10 → |Chebyshev.psi x - x| ≤ (4/5) * Real.sqrt x) → (∀ n : ℕ, 33 ≤ n → n ≤ 10^9 → 10^6 * (∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k)^2 ≤ 326041*(n : ℤ)) → |(∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ))| * Real.log n ≤ 0.014*n

theorem main : H1 → H2 → H3 → H4 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1.H3 := by
  intro s p m transfer n lo hi
  exact transfer n lo hi s p m

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1
