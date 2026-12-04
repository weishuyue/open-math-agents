import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
open Finset ArithmeticFunction
def H1 : Prop :=
  (∑ k ∈ Icc 1 262143, moebius k) = 24 →
    (∀ j : ℕ, 262144 ≤ j → j < 83361792 → 33 ≤ j →
      10^6 * (∑ k ∈ Icc 1 j, moebius k)^2 ≤ 326041*(j:ℤ)) ∧
    (∑ k ∈ Icc 1 83361791, moebius k) = (-212)
def H2 : Prop :=
  (∑ k ∈ Icc 1 83361791, moebius k) = (-212) →
    (∀ j : ℕ, 83361792 ≤ j → j < 166723584 → 33 ≤ j →
      10^6 * (∑ k ∈ Icc 1 j, moebius k)^2 ≤ 326041*(j:ℤ)) ∧
    (∑ k ∈ Icc 1 166723583, moebius k) = 690
def H3 : Prop :=
  (∑ k ∈ Icc 1 166723583, moebius k) = 690 →
    (∀ j : ℕ, 166723584 ≤ j → j < 250085376 → 33 ≤ j →
      10^6 * (∑ k ∈ Icc 1 j, moebius k)^2 ≤ 326041*(j:ℤ)) ∧
    (∑ k ∈ Icc 1 250085375, moebius k) = (-1435)
def H4 : Prop :=
  (∑ k ∈ Icc 1 250085375, moebius k) = (-1435) →
    (∀ j : ℕ, 250085376 ≤ j → j < 333447168 → 33 ≤ j →
      10^6 * (∑ k ∈ Icc 1 j, moebius k)^2 ≤ 326041*(j:ℤ)) ∧
    (∑ k ∈ Icc 1 333447167, moebius k) = 2997
theorem main : H1 → H2 → H3 → H4 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro a b c d w
  obtain ⟨h1,e1⟩ := a w
  obtain ⟨h2,e2⟩ := b e1
  obtain ⟨h3,e3⟩ := c e2
  obtain ⟨h4,e4⟩ := d e3
  refine ⟨?_,e4⟩
  intro n lo hi rel
  by_cases cut : n < 83361792
  · exact h1 n (by omega) cut rel
  by_cases cut : n < 166723584
  · exact h2 n (by omega) cut rel
  by_cases cut : n < 250085376
  · exact h3 n (by omega) cut rel
  exact h4 n (by omega) hi rel
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
