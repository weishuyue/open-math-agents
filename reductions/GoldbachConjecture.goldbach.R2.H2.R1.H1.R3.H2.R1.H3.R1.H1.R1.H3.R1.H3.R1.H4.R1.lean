import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1
open Finset ArithmeticFunction
def H1 : Prop :=
  (∑ k ∈ Icc 1 666894335, moebius k) = (-5897) →
    (∀ j : ℕ, 666894336 ≤ j → j < 750256128 → 33 ≤ j →
      10^6 * (∑ k ∈ Icc 1 j, moebius k)^2 ≤ 326041*(j:ℤ)) ∧
    (∑ k ∈ Icc 1 750256127, moebius k) = 1930
def H2 : Prop :=
  (∑ k ∈ Icc 1 750256127, moebius k) = 1930 →
    (∀ j : ℕ, 750256128 ≤ j → j < 833617920 → 33 ≤ j →
      10^6 * (∑ k ∈ Icc 1 j, moebius k)^2 ≤ 326041*(j:ℤ)) ∧
    (∑ k ∈ Icc 1 833617919, moebius k) = 397
def H3 : Prop :=
  (∑ k ∈ Icc 1 833617919, moebius k) = 397 →
    (∀ j : ℕ, 833617920 ≤ j → j < 916979712 → 33 ≤ j →
      10^6 * (∑ k ∈ Icc 1 j, moebius k)^2 ≤ 326041*(j:ℤ)) ∧
    (∑ k ∈ Icc 1 916979711, moebius k) = 4129
def H4 : Prop :=
  (∑ k ∈ Icc 1 916979711, moebius k) = 4129 →
    (∀ j : ℕ, 916979712 ≤ j → j < 1000013824 → 33 ≤ j →
      10^6 * (∑ k ∈ Icc 1 j, moebius k)^2 ≤ 326041*(j:ℤ)) ∧
    (∑ k ∈ Icc 1 1000013823, moebius k) = (-146)
theorem main : H1 → H2 → H3 → H4 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro a b c d w
  obtain ⟨h1,e1⟩ := a w
  obtain ⟨h2,e2⟩ := b e1
  obtain ⟨h3,e3⟩ := c e2
  obtain ⟨h4,e4⟩ := d e3
  refine ⟨?_,e4⟩
  intro n lo hi rel
  by_cases cut : n < 750256128
  · exact h1 n (by omega) cut rel
  by_cases cut : n < 833617920
  · exact h2 n (by omega) cut rel
  by_cases cut : n < 916979712
  · exact h3 n (by omega) cut rel
  exact h4 n (by omega) hi rel
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1
