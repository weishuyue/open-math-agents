import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H1_R1

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H1_R1_H1_R1
open Finset ArithmeticFunction
def H1 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    0 ≤ D → D ≤ 78 →
      1 < -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
        (moebius d : ℝ) * Real.log d / (Nat.totient d : ℝ))
def H2 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    79 ≤ D → D ≤ 1588 →
      1 < -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
        (moebius d : ℝ) * Real.log d / (Nat.totient d : ℝ))
def H3 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    1588 ≤ D → D ≤ 5446 →
      1 < -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
        (moebius d : ℝ) * Real.log d / (Nat.totient d : ℝ))
def H4 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    5446 ≤ D → D ≤ 14999 →
      1 < -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
        (moebius d : ℝ) * Real.log d / (Nat.totient d : ℝ))
theorem main : H1 → H2 → H3 → H4 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H1_R1.H1 := by
  intro a b c d n hn he
  dsimp only
  intro hi
  by_cases ha : Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) ≤ 78
  · exact a n hn he (by omega) ha
  by_cases hb : Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) ≤ 1588
  · exact b n hn he (by omega) hb
  by_cases hc : Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) ≤ 5446
  · exact c n hn he (by omega) hc
  exact d n hn he (by omega) (by omega)
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H1_R1_H1_R1
