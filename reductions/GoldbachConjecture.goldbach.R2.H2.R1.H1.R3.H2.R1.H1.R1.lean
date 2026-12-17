import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H1_R1
open Finset ArithmeticFunction
def H1 : Prop :=
  (((0 : ℤ) : ℚ) ≤ (100000000000000000000 : ℕ) * (∑ j ∈ Icc 1 (1 - 1), (moebius j : ℚ) / j) ∧ (100000000000000000000 : ℕ) * (∑ j ∈ Icc 1 (1 - 1), (moebius j : ℚ) / j) ≤ ((0 : ℤ) : ℚ)) →
  (∀ n : ℕ, 1 ≤ n → n < 151552 → 11815 ≤ n → |∑ k ∈ Icc 1 n, (moebius k : ℝ) / k| * Real.log ((n : ℝ) + 1) ≤ 0.03) ∧
  ((((-24188968934102240) : ℤ) : ℚ) ≤ (100000000000000000000 : ℕ) * (∑ j ∈ Icc 1 (151552 - 1), (moebius j : ℚ) / j) ∧ (100000000000000000000 : ℕ) * (∑ j ∈ Icc 1 (151552 - 1), (moebius j : ℚ) / j) ≤ (((-24188968934010105) : ℤ) : ℚ))

def H2 : Prop :=
  ((((-24188968934102240) : ℤ) : ℚ) ≤ (100000000000000000000 : ℕ) * (∑ j ∈ Icc 1 (151552 - 1), (moebius j : ℚ) / j) ∧ (100000000000000000000 : ℕ) * (∑ j ∈ Icc 1 (151552 - 1), (moebius j : ℚ) / j) ≤ (((-24188968934010105) : ℤ) : ℚ)) →
  (∀ n : ℕ, 151552 ≤ n → n < 303104 → 11815 ≤ n → |∑ k ∈ Icc 1 n, (moebius k : ℝ) / k| * Real.log ((n : ℝ) + 1) ≤ 0.03) ∧
  (((55365868127574971 : ℤ) : ℚ) ≤ (100000000000000000000 : ℕ) * (∑ j ∈ Icc 1 (303104 - 1), (moebius j : ℚ) / j) ∧ (100000000000000000000 : ℕ) * (∑ j ∈ Icc 1 (303104 - 1), (moebius j : ℚ) / j) ≤ ((55365868127759239 : ℤ) : ℚ))

def H3 : Prop :=
  (((55365868127574971 : ℤ) : ℚ) ≤ (100000000000000000000 : ℕ) * (∑ j ∈ Icc 1 (303104 - 1), (moebius j : ℚ) / j) ∧ (100000000000000000000 : ℕ) * (∑ j ∈ Icc 1 (303104 - 1), (moebius j : ℚ) / j) ≤ ((55365868127759239 : ℤ) : ℚ)) →
  (∀ n : ℕ, 303104 ≤ n → n < 454656 → 11815 ≤ n → |∑ k ∈ Icc 1 n, (moebius k : ℝ) / k| * Real.log ((n : ℝ) + 1) ≤ 0.03) ∧
  (((8847125870232337 : ℤ) : ℚ) ≤ (100000000000000000000 : ℕ) * (∑ j ∈ Icc 1 (454656 - 1), (moebius j : ℚ) / j) ∧ (100000000000000000000 : ℕ) * (∑ j ∈ Icc 1 (454656 - 1), (moebius j : ℚ) / j) ≤ ((8847125870508723 : ℤ) : ℚ))

def H4 : Prop :=
  (((8847125870232337 : ℤ) : ℚ) ≤ (100000000000000000000 : ℕ) * (∑ j ∈ Icc 1 (454656 - 1), (moebius j : ℚ) / j) ∧ (100000000000000000000 : ℕ) * (∑ j ∈ Icc 1 (454656 - 1), (moebius j : ℚ) / j) ≤ ((8847125870508723 : ℤ) : ℚ)) →
  (∀ n : ℕ, 454656 ≤ n → n < 602112 → 11815 ≤ n → |∑ k ∈ Icc 1 n, (moebius k : ℝ) / k| * Real.log ((n : ℝ) + 1) ≤ 0.03) ∧
  ((((-38794011791550065) : ℤ) : ℚ) ≤ (100000000000000000000 : ℕ) * (∑ j ∈ Icc 1 (602112 - 1), (moebius j : ℚ) / j) ∧ (100000000000000000000 : ℕ) * (∑ j ∈ Icc 1 (602112 - 1), (moebius j : ℚ) / j) ≤ (((-38794011791184032) : ℤ) : ℚ))

theorem main : H1 → H2 → H3 → H4 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1.H1 := by
  intro a b c d n lo hi
  obtain ⟨p, i⟩ := a (by norm_num)
  obtain ⟨q, j⟩ := b i
  obtain ⟨r, k⟩ := c j
  obtain ⟨s, _⟩ := d k
  by_cases hp : n < 151552
  · exact p n (by omega) hp lo
  by_cases hq : n < 303104
  · exact q n (by omega) hq lo
  by_cases hr : n < 454656
  · exact r n (by omega) hr lo
  exact s n (by omega) (by omega) lo
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H1_R1
