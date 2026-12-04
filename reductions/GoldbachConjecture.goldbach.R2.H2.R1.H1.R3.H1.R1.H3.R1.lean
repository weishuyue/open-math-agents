import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H1_R1

/-! Standalone local Goldbach H1 proof material. -/

section
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H1_R1_H3_R1
open Finset ArithmeticFunction
def H1 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    16383 < D → D ≤ 65535 →
    1 < -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
      (moebius d : ℝ) * Real.log d / (Nat.totient d : ℝ))
def H2 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    65535 < D → D ≤ 252199 →
    1 < -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
      (moebius d : ℝ) * Real.log d / (Nat.totient d : ℝ))
def H3 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    252199 < D → D ≤ 524287 →
    1 < -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
      (moebius d : ℝ) * Real.log d / (Nat.totient d : ℝ))
def H4 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    524287 < D → D ≤ 1048575 →
    1 < -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
      (moebius d : ℝ) * Real.log d / (Nat.totient d : ℝ))
theorem main : H1 → H2 → H3 → H4 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H1_R1.H3 := by
  intro a b c d n hn he
  dsimp only
  intro lo hi
  by_cases h1 : Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) ≤ 65535
  · exact a n hn he lo h1
  by_cases h2 : Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) ≤ 252199
  · exact b n hn he (lt_of_not_ge h1) h2
  by_cases h3 : Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) ≤ 524287
  · exact c n hn he (lt_of_not_ge h2) h3
  exact d n hn he (lt_of_not_ge h3) (by omega)
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H1_R1_H3_R1
end
