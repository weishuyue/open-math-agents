import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R2

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R2_H3_R1

def H1 : Prop := (∀ n : ℕ, 1 ≤ n → n < 151552 → 11815 ≤ n → |∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) / k| * Real.log ((n:ℝ)+1) ≤ 0.03) ∧
  (((-24188968934102240:ℤ):ℚ) ≤ (100000000000000000000:ℚ) * (∑ k ∈ Finset.Icc 1 (151552-1:ℕ), (ArithmeticFunction.moebius k : ℚ) / k) ∧ (100000000000000000000:ℚ) * (∑ k ∈ Finset.Icc 1 (151552-1:ℕ), (ArithmeticFunction.moebius k : ℚ) / k) ≤ ((-24188968934010105:ℤ):ℚ))

def H2 : Prop := (((-24188968934102240:ℤ):ℚ) ≤ (100000000000000000000:ℚ) * (∑ k ∈ Finset.Icc 1 (151552-1:ℕ), (ArithmeticFunction.moebius k : ℚ) / k) ∧ (100000000000000000000:ℚ) * (∑ k ∈ Finset.Icc 1 (151552-1:ℕ), (ArithmeticFunction.moebius k : ℚ) / k) ≤ ((-24188968934010105:ℤ):ℚ)) →
  (∀ n : ℕ, 151552 ≤ n → n < 303104 → 11815 ≤ n → |∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) / k| * Real.log ((n:ℝ)+1) ≤ 0.03) ∧
  (((55365868127574971:ℤ):ℚ) ≤ (100000000000000000000:ℚ) * (∑ k ∈ Finset.Icc 1 (303104-1:ℕ), (ArithmeticFunction.moebius k : ℚ) / k) ∧ (100000000000000000000:ℚ) * (∑ k ∈ Finset.Icc 1 (303104-1:ℕ), (ArithmeticFunction.moebius k : ℚ) / k) ≤ ((55365868127759239:ℤ):ℚ))

def H3 : Prop := (((55365868127574971:ℤ):ℚ) ≤ (100000000000000000000:ℚ) * (∑ k ∈ Finset.Icc 1 (303104-1:ℕ), (ArithmeticFunction.moebius k : ℚ) / k) ∧ (100000000000000000000:ℚ) * (∑ k ∈ Finset.Icc 1 (303104-1:ℕ), (ArithmeticFunction.moebius k : ℚ) / k) ≤ ((55365868127759239:ℤ):ℚ)) →
  (∀ n : ℕ, 303104 ≤ n → n < 454656 → 11815 ≤ n → |∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) / k| * Real.log ((n:ℝ)+1) ≤ 0.03) ∧
  (((8847125870232337:ℤ):ℚ) ≤ (100000000000000000000:ℚ) * (∑ k ∈ Finset.Icc 1 (454656-1:ℕ), (ArithmeticFunction.moebius k : ℚ) / k) ∧ (100000000000000000000:ℚ) * (∑ k ∈ Finset.Icc 1 (454656-1:ℕ), (ArithmeticFunction.moebius k : ℚ) / k) ≤ ((8847125870508723:ℤ):ℚ))

def H4 : Prop := (((8847125870232337:ℤ):ℚ) ≤ (100000000000000000000:ℚ) * (∑ k ∈ Finset.Icc 1 (454656-1:ℕ), (ArithmeticFunction.moebius k : ℚ) / k) ∧ (100000000000000000000:ℚ) * (∑ k ∈ Finset.Icc 1 (454656-1:ℕ), (ArithmeticFunction.moebius k : ℚ) / k) ≤ ((8847125870508723:ℤ):ℚ)) →
  (∀ n : ℕ, 454656 ≤ n → n < 602112 → 11815 ≤ n → |∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) / k| * Real.log ((n:ℝ)+1) ≤ 0.03)

theorem main : H1 → H2 → H3 → H4 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R2.H3 := by
  intro a b c d n lo hi
  obtain ⟨r1,e1⟩ := a
  obtain ⟨r2,e2⟩ := b e1
  obtain ⟨r3,e3⟩ := c e2
  by_cases k1 : n < 151552
  · exact r1 n (by omega) k1 lo
  by_cases k2 : n < 303104
  · exact r2 n (by omega) k2 lo
  by_cases k3 : n < 454656
  · exact r3 n (by omega) k3 lo
  exact d e3 n (by omega) (by omega) lo

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R2_H3_R1
