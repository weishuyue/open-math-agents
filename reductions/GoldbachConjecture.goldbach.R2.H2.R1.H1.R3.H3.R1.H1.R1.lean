import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1_H1_R1
open Finset ArithmeticFunction

def H1 : Prop :=
  let A (y : ℝ) := ∑ j ∈ Ioc 0 ⌊y⌋₊, (moebius j : ℝ)/(j : ℝ)
  let B (y : ℝ) := ∑ j ∈ Ioc 0 ⌊y⌋₊, (moebius j : ℝ)/(j : ℝ)*Real.log (y/(j : ℝ))
  let S : ℝ := ((1000000000000000000 : ℤ) : ℝ)
  (((1875046563566783 : ℤ) : ℝ) ≤ S*A (12288 : ℕ) ∧ S*A (12288 : ℕ) ≤ ((1875046564314174 : ℤ) : ℝ) ∧ ((999996523739328705 : ℤ) : ℝ) ≤ S*B (12288 : ℕ) ∧ S*B (12288 : ℕ) ≤ ((999996790909812629 : ℤ) : ℝ)) ∧
  ∀ y : ℝ, 0 < y → y < (12288 : ℕ) →
    (Real.sqrt y * |A y| ≤ Real.sqrt 2 ∧ Real.sqrt y * |B y - 1| ≤ 1) ∧
    (4 ≤ y → Real.sqrt y * |A y| ≤ 0.56)

def H2 : Prop :=
  let A (y : ℝ) := ∑ j ∈ Ioc 0 ⌊y⌋₊, (moebius j : ℝ)/(j : ℝ)
  let B (y : ℝ) := ∑ j ∈ Ioc 0 ⌊y⌋₊, (moebius j : ℝ)/(j : ℝ)*Real.log (y/(j : ℝ))
  let S : ℝ := ((1000000000000000000 : ℤ) : ℝ)
  (((1875046563566783 : ℤ) : ℝ) ≤ S*A (12288 : ℕ) ∧ S*A (12288 : ℕ) ≤ ((1875046564314174 : ℤ) : ℝ) ∧ ((999996523739328705 : ℤ) : ℝ) ≤ S*B (12288 : ℕ) ∧ S*B (12288 : ℕ) ≤ ((999996790909812629 : ℤ) : ℝ)) →
  (((-2101123802910437 : ℤ) : ℝ) ≤ S*A (24576 : ℕ) ∧ S*A (24576 : ℕ) ≤ ((-2101123802155576 : ℤ) : ℝ) ∧ ((999980155789882153 : ℤ) : ℝ) ≤ S*B (24576 : ℕ) ∧ S*B (24576 : ℕ) ≤ ((999980422963405445 : ℤ) : ℝ)) ∧
  ∀ y : ℝ, (12288 : ℕ) ≤ y → y < (24576 : ℕ) →
    (Real.sqrt y * |A y| ≤ Real.sqrt 2 ∧ Real.sqrt y * |B y - 1| ≤ 1) ∧
    (4 ≤ y → Real.sqrt y * |A y| ≤ 0.56)

def H3 : Prop :=
  let A (y : ℝ) := ∑ j ∈ Ioc 0 ⌊y⌋₊, (moebius j : ℝ)/(j : ℝ)
  let B (y : ℝ) := ∑ j ∈ Ioc 0 ⌊y⌋₊, (moebius j : ℝ)/(j : ℝ)*Real.log (y/(j : ℝ))
  let S : ℝ := ((1000000000000000000 : ℤ) : ℝ)
  (((-2101123802910437 : ℤ) : ℝ) ≤ S*A (24576 : ℕ) ∧ S*A (24576 : ℕ) ≤ ((-2101123802155576 : ℤ) : ℝ) ∧ ((999980155789882153 : ℤ) : ℝ) ≤ S*B (24576 : ℕ) ∧ S*B (24576 : ℕ) ≤ ((999980422963405445 : ℤ) : ℝ)) →
  (((-102920156552305 : ℤ) : ℝ) ≤ S*A (36864 : ℕ) ∧ S*A (36864 : ℕ) ≤ ((-102920155789972 : ℤ) : ℝ) ∧ ((1000035241851669933 : ℤ) : ℝ) ≤ S*B (36864 : ℕ) ∧ S*B (36864 : ℕ) ≤ ((1000035509025793197 : ℤ) : ℝ)) ∧
  ∀ y : ℝ, (24576 : ℕ) ≤ y → y < (36864 : ℕ) →
    (Real.sqrt y * |A y| ≤ Real.sqrt 2 ∧ Real.sqrt y * |B y - 1| ≤ 1) ∧
    (4 ≤ y → Real.sqrt y * |A y| ≤ 0.56)

def H4 : Prop :=
  let A (y : ℝ) := ∑ j ∈ Ioc 0 ⌊y⌋₊, (moebius j : ℝ)/(j : ℝ)
  let B (y : ℝ) := ∑ j ∈ Ioc 0 ⌊y⌋₊, (moebius j : ℝ)/(j : ℝ)*Real.log (y/(j : ℝ))
  let S : ℝ := ((1000000000000000000 : ℤ) : ℝ)
  (((-102920156552305 : ℤ) : ℝ) ≤ S*A (36864 : ℕ) ∧ S*A (36864 : ℕ) ≤ ((-102920155789972 : ℤ) : ℝ) ∧ ((1000035241851669933 : ℤ) : ℝ) ≤ S*B (36864 : ℕ) ∧ S*B (36864 : ℕ) ≤ ((1000035509025793197 : ℤ) : ℝ)) →
  (((1621681368400388 : ℤ) : ℝ) ≤ S*A (49153 : ℕ) ∧ S*A (49153 : ℕ) ≤ ((1621681369170197 : ℤ) : ℝ) ∧ ((1000009562063001589 : ℤ) : ℝ) ≤ S*B (49153 : ℕ) ∧ S*B (49153 : ℕ) ≤ ((1000009829237466652 : ℤ) : ℝ)) ∧
  ∀ y : ℝ, (36864 : ℕ) ≤ y → y < (49153 : ℕ) →
    (Real.sqrt y * |A y| ≤ Real.sqrt 2 ∧ Real.sqrt y * |B y - 1| ≤ 1) ∧
    (4 ≤ y → Real.sqrt y * |A y| ≤ 0.56)

theorem main : H1 → H2 → H3 → H4 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1.H1 := by
  intro h₁ h₂ h₃ h₄
  obtain ⟨s₁,b₁⟩ := h₁
  obtain ⟨s₂,b₂⟩ := h₂ s₁
  obtain ⟨s₃,b₃⟩ := h₃ s₂
  obtain ⟨_,b₄⟩ := h₄ s₃
  intro y hy hmax
  by_cases e₁ : y < (12288 : ℕ)
  · exact b₁ y hy e₁
  by_cases e₂ : y < (24576 : ℕ)
  · exact b₂ y (le_of_not_gt e₁) e₂
  by_cases e₃ : y < (36864 : ℕ)
  · exact b₃ y (le_of_not_gt e₂) e₃
  exact b₄ y (le_of_not_gt e₃) (lt_of_le_of_lt hmax (by norm_num))
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1_H1_R1
