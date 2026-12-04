import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
open Finset ArithmeticFunction
def H1 : Prop :=
  (∑ k ∈ Icc 1 333447167, moebius k) = 2997 →
    (∀ j : ℕ, 333447168 ≤ j → j < 416808960 → 33 ≤ j →
      10^6 * (∑ k ∈ Icc 1 j, moebius k)^2 ≤ 326041*(j:ℤ)) ∧
    (∑ k ∈ Icc 1 416808959, moebius k) = (-2286)
def H2 : Prop :=
  (∑ k ∈ Icc 1 416808959, moebius k) = (-2286) →
    (∀ j : ℕ, 416808960 ≤ j → j < 500170752 → 33 ≤ j →
      10^6 * (∑ k ∈ Icc 1 j, moebius k)^2 ≤ 326041*(j:ℤ)) ∧
    (∑ k ∈ Icc 1 500170751, moebius k) = (-1666)
def H3 : Prop :=
  (∑ k ∈ Icc 1 500170751, moebius k) = (-1666) →
    (∀ j : ℕ, 500170752 ≤ j → j < 583532544 → 33 ≤ j →
      10^6 * (∑ k ∈ Icc 1 j, moebius k)^2 ≤ 326041*(j:ℤ)) ∧
    (∑ k ∈ Icc 1 583532543, moebius k) = 1672
def H4 : Prop :=
  (∑ k ∈ Icc 1 583532543, moebius k) = 1672 →
    (∀ j : ℕ, 583532544 ≤ j → j < 666894336 → 33 ≤ j →
      10^6 * (∑ k ∈ Icc 1 j, moebius k)^2 ≤ 326041*(j:ℤ)) ∧
    (∑ k ∈ Icc 1 666894335, moebius k) = (-5897)
theorem main : H1 → H2 → H3 → H4 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro a b c d w
  obtain ⟨h1,e1⟩ := a w
  obtain ⟨h2,e2⟩ := b e1
  obtain ⟨h3,e3⟩ := c e2
  obtain ⟨h4,e4⟩ := d e3
  refine ⟨?_,e4⟩
  intro n lo hi rel
  by_cases cut : n < 416808960
  · exact h1 n (by omega) cut rel
  by_cases cut : n < 500170752
  · exact h2 n (by omega) cut rel
  by_cases cut : n < 583532544
  · exact h3 n (by omega) cut rel
  exact h4 n (by omega) hi rel
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1
