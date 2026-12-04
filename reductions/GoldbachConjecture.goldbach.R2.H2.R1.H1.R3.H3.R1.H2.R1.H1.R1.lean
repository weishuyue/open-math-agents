import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1_H2_R1

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1_H2_R1_H1_R1
open Finset ArithmeticFunction
def H1 : Prop :=
  ∀ n : ℕ,
    let ps := (Icc 3 1024).filter Nat.Prime
    let u : ℝ := (100/131) * ∏ p ∈ ps,
      ((if p ∣ n then ((p:ℚ)-2)/((p:ℚ)-1) else 1 : ℚ) : ℝ)
    let a (p : ℕ) : ℝ := (1+1/(((p:ℝ)-1)*(Real.sqrt p-1)))/(1-1/((p:ℝ)-1)^2)
    let b (r : ℝ) (p : ℕ) : ℝ := (1+1/Real.sqrt p)/(p:ℝ)^r
    let v (r : ℝ) := (15/14)*b r 2*∏ p ∈ ps, (if p ∣ n then b r p else a p)
    v (1/38) ≤ 49/2 ∧ v (1/38)*u ≤ 83/10 ∧
      v (1/38)*u^2 ≤ 87/20
def H2 : Prop :=
  ∀ n : ℕ,
    let ps := (Icc 3 1024).filter Nat.Prime
    let u : ℝ := (100/131) * ∏ p ∈ ps,
      ((if p ∣ n then ((p:ℚ)-2)/((p:ℚ)-1) else 1 : ℚ) : ℝ)
    let a (p : ℕ) : ℝ := (1+1/(((p:ℝ)-1)*(Real.sqrt p-1)))/(1-1/((p:ℝ)-1)^2)
    let b (r : ℝ) (p : ℕ) : ℝ := (1+1/Real.sqrt p)/(p:ℝ)^r
    let v (r : ℝ) := (15/14)*b r 2*∏ p ∈ ps, (if p ∣ n then b r p else a p)
    v (1/50)*u^3 ≤ 67/20
theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1_H2_R1.H1 := by
  intro first last n
  exact ⟨(first n).1, (first n).2.1, (first n).2.2, last n⟩
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1_H2_R1_H1_R1
