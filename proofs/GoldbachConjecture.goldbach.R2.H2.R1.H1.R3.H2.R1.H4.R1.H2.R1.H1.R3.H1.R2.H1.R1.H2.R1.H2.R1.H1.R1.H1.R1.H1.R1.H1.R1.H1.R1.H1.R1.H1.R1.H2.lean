import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Based on Levent Alpöge with Claude, with the grh-compact edition shortened
by Luke Sernau and colleagues, commit 72fead102f663d5c7a407964a13dc0cf9d977207.
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0. -/
open Filter Finset Real

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro m N G h a d ha hd
  obtain ⟨z, α, f, nz, az, fz, cz⟩ := ha
  obtain ⟨w, β, g, nw, aw, fw, cw⟩ := hd
  refine ⟨z*w^N, α+N*β, fun p => f p+N*g p, mul_ne_zero nz (pow_ne_zero _ nw), ?_, ?_, ?_⟩
  · intro σ
    rw [map_mul, map_pow, norm_mul, norm_pow, Real.exp_add, Real.exp_nat_mul]
    exact mul_le_mul (az σ) (pow_le_pow_left₀ (norm_nonneg _) (aw σ) _) (by positivity) (by positivity)
  · intro i
    have eq : (z*w^N)*((a i : ℂ)*(d i : ℂ)^N) = (z*(a i : ℂ))*(w*(d i : ℂ))^N := by ring
    simp only [Pi.mul_apply, Pi.pow_apply, Units.val_mul, Units.val_pow_eq_pow_val, eq,
      map_mul, map_pow, norm_mul, norm_pow, Real.exp_add, Real.exp_nat_mul]
    have az := fz i
    have aw := fw i
    simp only [map_mul, norm_mul] at az aw
    exact mul_le_mul az (pow_le_pow_left₀ (by positivity) aw _) (by positivity) (by positivity)
  · filter_upwards [cz, cw] with k hk hl
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have bound := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
    calc
      _ = (α+∑ l ∈ range k with l.Prime, f l) + N*(β+∑ l ∈ range k with l.Prime, g l) := by ring
      _ ≤ _ := add_le_add hk bound
      _ = _ := by ring
