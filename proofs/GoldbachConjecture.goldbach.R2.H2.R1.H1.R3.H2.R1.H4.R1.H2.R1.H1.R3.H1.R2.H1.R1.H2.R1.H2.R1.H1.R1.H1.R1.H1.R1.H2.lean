import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Based on Levent Alpöge with Claude, with the grh-compact edition shortened
by Luke Sernau and colleagues, commit 72fead102f663d5c7a407964a13dc0cf9d977207.
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0. -/

open Filter Finset Real

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro A B z w α β f g nz arch finite direct inverse
  have weights (x y a b : ℝ) (x0 : 0 ≤ x) (y0 : 0 ≤ y) (hx : x ≤ exp a) (hy : y ≤ exp b) :
      x ^ 2 * y ≤ exp (2*a + b) := by
    rw [exp_add, two_mul, exp_add, ← sq]
    exact mul_le_mul (pow_le_pow_left₀ x0 hx 2) hy y0 (sq_nonneg _)
  refine ⟨z ^ 2 * w, 2*α+β, fun p => 2*f p + g p,
    mul_ne_zero (pow_ne_zero _ (left_ne_zero_of_mul nz)) (right_ne_zero_of_mul nz), ?_, ?_, ?_⟩
  · intro σ
    rw [map_mul, map_pow, norm_mul, norm_pow]
    exact weights _ _ _ _ (norm_nonneg _) (norm_nonneg _) (arch σ).1 (arch σ).2
  · intro p hp ι
    obtain ⟨v, h, huv, hwv⟩ := finite p ι
    have remove : (z*v)^2 * (w/v^2) = z^2*w := by field_simp [h]
    rw [← remove, map_mul, map_pow, norm_mul, norm_pow]
    exact weights _ _ _ _ (norm_nonneg _) (norm_nonneg _) huv hwv
  · filter_upwards [direct, inverse] with k hk hi
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith only [hk, hi]
