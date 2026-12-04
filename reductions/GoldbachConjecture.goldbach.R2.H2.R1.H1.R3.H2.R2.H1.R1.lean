import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R2

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R2_H1_R1

def H1 : Prop := ∀ x : ℝ, Real.exp 22 ≤ x → |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x

def H2 : Prop := ∀ x : ℝ, 1500 ≤ x → x ≤ 10^10 → |Chebyshev.psi x - x| ≤ (4/5) * Real.sqrt x

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R2.H1 := by
  intro large finite
  exact ⟨large,finite⟩

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R2_H1_R1
