import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3

/-! Standalone local Goldbach H1 proof material. -/

section
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H1_R1
open Finset ArithmeticFunction
def H1 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    D < 15000 →
      1 < -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
        (moebius d : ℝ) * Real.log d / (Nat.totient d : ℝ))
def H2 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    15000 ≤ D → D ≤ 16383 →
      1 < -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
        (moebius d : ℝ) * Real.log d / (Nat.totient d : ℝ))
def H3 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    16383 < D → D < 1048576 →
      1 < -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
        (moebius d : ℝ) * Real.log d / (Nat.totient d : ℝ))
theorem main : H1 → H2 → H3 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3.H1 := by
  intro a b c n hn he
  dsimp only
  intro upper
  by_cases small : Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) < 15000
  · exact a n hn he small
  by_cases middle : Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) ≤ 16383
  · exact b n hn he (le_of_not_gt small) middle
  · exact c n hn he (lt_of_not_ge middle) upper
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H1_R1
end
