import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1

/-! Standalone local Goldbach H1 proof material. -/

section
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
open Finset ArithmeticFunction
def H1 : Prop :=
  (∑ k ∈ Icc 1 0, moebius k) = 0 →
    (∀ j : ℕ, 1 ≤ j → j < 262144 → 33 ≤ j →
      10^6 * (∑ k ∈ Icc 1 j, moebius k)^2 ≤ 326041*(j:ℤ)) ∧
    (∑ k ∈ Icc 1 262143, moebius k) = 24
def H2 : Prop :=
  (∑ k ∈ Icc 1 262143, moebius k) = 24 →
    (∀ j : ℕ, 262144 ≤ j → j < 333447168 → 33 ≤ j →
      10^6 * (∑ k ∈ Icc 1 j, moebius k)^2 ≤ 326041*(j:ℤ)) ∧
    (∑ k ∈ Icc 1 333447167, moebius k) = 2997
def H3 : Prop :=
  (∑ k ∈ Icc 1 333447167, moebius k) = 2997 →
    (∀ j : ℕ, 333447168 ≤ j → j < 666894336 → 33 ≤ j →
      10^6 * (∑ k ∈ Icc 1 j, moebius k)^2 ≤ 326041*(j:ℤ)) ∧
    (∑ k ∈ Icc 1 666894335, moebius k) = (-5897)
def H4 : Prop :=
  (∑ k ∈ Icc 1 666894335, moebius k) = (-5897) →
    (∀ j : ℕ, 666894336 ≤ j → j < 1000013824 → 33 ≤ j →
      10^6 * (∑ k ∈ Icc 1 j, moebius k)^2 ≤ 326041*(j:ℤ)) ∧
    (∑ k ∈ Icc 1 1000013823, moebius k) = (-146)
theorem main : H1 → H2 → H3 → H4 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro a b c d j low high
  obtain ⟨ha, ea⟩ := a (by simp)
  obtain ⟨hb, eb⟩ := b ea
  obtain ⟨hc, ec⟩ := c eb
  have hd := (d ec).1
  by_cases cut262144 : j < 262144
  · exact ha j (by omega) cut262144 low
  by_cases cut333447168 : j < 333447168
  · exact hb j (by omega) cut333447168 low
  by_cases cut666894336 : j < 666894336
  · exact hc j (by omega) cut666894336 low
  exact hd j (by omega) (by omega) low
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
end
