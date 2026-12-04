import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1

/-! The first ten thousand integers admit a direct logarithm walk. The remaining
certificate consists of post-jump upper and pre-jump lower bounds on gaps between
prime powers and the closed terminal bound. -/
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H2_R1

def H1 : Prop := ∀ x : ℝ, 1500 ≤ x → x < 10000 → |Chebyshev.psi x - x| ≤ (4/5)*Real.sqrt x

def H2 : Prop := (∀ n : ℕ, 10000 ≤ n → n < 10000000000 → ∃ a b : ℕ, 0 < a ∧ a ≤ n ∧ n < b ∧
    (∀ m : ℕ, a < m → m < b → ¬ IsPrimePow m) ∧
    Chebyshev.psi a - a ≤ (4/5)*Real.sqrt a ∧ (b:ℝ) - Chebyshev.psi a ≤ (4/5)*Real.sqrt b) ∧ |Chebyshev.psi (10000000000:ℕ) - (10000000000:ℕ)| ≤ (4/5)*Real.sqrt (10000000000:ℕ)

def H3 : Prop := ∀ L R : ℕ, ∀ k : ℝ, 0 < L →
    |Chebyshev.psi R - R| ≤ k*Real.sqrt R →
    (∀ n : ℕ, L ≤ n → n < R → ∃ a b : ℕ, 0 < a ∧ a ≤ n ∧ n < b ∧
      (∀ m : ℕ, a < m → m < b → ¬ IsPrimePow m) ∧
      Chebyshev.psi a-a ≤ k*Real.sqrt a ∧ (b:ℝ)-Chebyshev.psi a ≤ k*Real.sqrt b) →
    ∀ x : ℝ, (L:ℝ)≤x → x≤R → |Chebyshev.psi x-x|≤k*Real.sqrt x

theorem main : H1 → H2 → H3 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1.H2 := by
  intro small blocks interpolate x lo hi
  by_cases low : x < 10000
  · exact small x lo low
  · refine interpolate 10000 10000000000 (4/5) (by norm_num) blocks.2 blocks.1 x (by exact_mod_cast le_of_not_gt low) ?_
    norm_num at hi ⊢; exact hi

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H2_R1
