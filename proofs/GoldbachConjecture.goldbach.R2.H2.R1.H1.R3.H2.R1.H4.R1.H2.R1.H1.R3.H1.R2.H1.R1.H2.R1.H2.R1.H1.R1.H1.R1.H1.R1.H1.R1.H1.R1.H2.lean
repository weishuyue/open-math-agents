import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open Module

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro N b B G E L hb hB hG subset enough
  have low := Submodule.finrank_mono subset
  have high : finrank ℂ L ≤ N := by simpa only [finrank_fin_fun] using L.finrank_le
  have sum : finrank ℂ ((Fin N → ℂ) ⧸ L) + finrank ℂ L = N := by
    simpa only [finrank_fin_fun] using L.finrank_quotient_add_finrank
  refine ⟨low, high, ?_⟩
  have positive : 0 < b ^ 2 := sq_pos_of_pos hb
  have room : (finrank ℂ ((Fin N → ℂ) ⧸ L) : ℝ) ≤ 4 * N / b ^ 2 := by
    push_cast at *
    have dim : (finrank ℂ ((Fin N → ℂ) ⧸ L) : ℝ) + finrank ℂ L = N := by exact_mod_cast sum
    have ranked : (finrank ℂ E : ℝ) ≤ finrank ℂ L := by exact_mod_cast low
    rw [sub_mul, one_mul, div_mul_eq_mul_div] at enough
    linarith only [dim, ranked, enough]
  have cap := (le_div_iff₀ positive).1 room
  nlinarith only [mul_le_mul_of_nonneg_right cap (mul_nonneg hB hG)]
