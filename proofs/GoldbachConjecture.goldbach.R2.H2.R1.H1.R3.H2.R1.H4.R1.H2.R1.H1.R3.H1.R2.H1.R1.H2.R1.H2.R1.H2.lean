import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Based on Levent Alpöge with Claude, with the grh-compact edition shortened
by Luke Sernau and colleagues, commit 72fead102f663d5c7a407964a13dc0cf9d977207.
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0. -/
open Filter Real

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro C ε h
  have positive : 0 < ε := by linarith
  filter_upwards [mem_atTop (max 1 (C / ε))] with X above
  have one_le := (le_max_left 1 (C / ε)).trans above
  have threshold := (div_le_iff₀ positive).mp ((le_max_right 1 (C / ε)).trans above)
  have hx : 1 ≤ exp (5 * X) := Real.one_le_exp_iff.mpr (by linarith)
  obtain ⟨j, lower, upper⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 3)
  refine ⟨one_le, ?_, j, upper.le, ?_⟩
  · rw [← exp_mul, log_exp]
    exact threshold
  · rw [pow_succ]
    linarith
