import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Based on Levent Alpöge with Claude, with the grh-compact edition shortened
by Luke Sernau and colleagues, commit 72fead102f663d5c7a407964a13dc0cf9d977207.
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0. -/
open Set

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro d n l h H t z k hdim hrank hlo hindex hcomp
  have hd : 0 < (d : ℝ) := by exact_mod_cast hdim
  have hn : (n : ℝ) ≤ d := by exact_mod_cast hrank
  refine ⟨(n / d) * H, n / d, z / d, ⟨(le_div_iff₀ hd).2 hlo,
    (div_le_one hd).2 hn⟩, (div_le_iff₀ hd).2 hindex, le_rfl, ?_⟩
  calc
    h - 3 * t ≤ (n * H + 2 * z) / d := (le_div_iff₀ hd).2 (by simpa only [mul_comm (d : ℝ)] using hcomp)
    _ = n / d * H + 2 * (z / d) := by ring
