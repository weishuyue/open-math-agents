import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Based on Levent Alpöge with Claude, with the grh-compact edition shortened
by Luke Sernau and colleagues, commit 72fead102f663d5c7a407964a13dc0cf9d977207.
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0. -/
open Filter Finset Real
open scoped Classical

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro m h hm windows ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (99 * (m : ℝ) / (ε / 6) ⊔ 8)
  have hNε : 99 * (m : ℝ) < N * (ε / 6) := (div_lt_iff₀ hε).mp (lt_of_le_of_lt le_sup_left hN)
  have N8 : 8 ≤ N := by exact_mod_cast (lt_of_le_of_lt le_sup_right hN).le
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have E := tendsto_exp_mul_div_rpow_atTop (0 : ℝ) (ε / 6) hε
  simp only [Real.rpow_zero, div_one] at E
  rw [← map_exp_atTop, eventually_map]
  filter_upwards [E (windows N), E (mem_atTop (2 * (h : ℝ) + 20)), mem_atTop 1] with X primes large hX
  intro s hs
  simp only [log_exp] at hs
  let W := exp (ε / 6 * X)
  change 2 * (h : ℝ) + 20 ≤ W at large
  have W0 : 0 < W := exp_pos _
  have W1 : 1 ≤ W := by linarith only [large, Nat.cast_nonneg (α := ℝ) h]
  have W12 : 12 ≤ W := by linarith only [large, Nat.cast_nonneg (α := ℝ) h]
  have B : (exp X) ^ ε = W ^ 6 := by rw [← exp_mul]; dsimp only [W]; rw [← exp_nat_mul]; congr 1; push_cast; ring
  dsimp only
  rw [B]
  let k := (s + 6) * 2
  have k1 : k > 1 := by dsimp [k]; omega
  have logk : (k : ℝ) ≤ 76 * X := by dsimp [k]; push_cast; linarith
  have m0 : 0 < (m : ℝ) := by positivity
  have modulus : ((m ^ k : ℕ) : ℝ) ≤ W ^ N := by
    push_cast
    apply Real.pow_le_of_le_log W0
    rw [Real.log_pow, show log W = ε / 6 * X from log_exp _]
    calc (k : ℝ) * log m ≤ k * m := mul_le_mul_of_nonneg_left (log_le_self m0.le) (by positivity)
         _ ≤ (76 * X) * m := mul_le_mul_of_nonneg_right logk m0.le
         _ ≤ (N : ℝ) * (ε / 6 * X) := by nlinarith [mul_le_mul_of_nonneg_right hNε.le (by linarith : 0 ≤ X), mul_nonneg (by linarith : 0 ≤ X) m0.le]
  have twoBound : (2 : ℝ) ^ s ≤ W ^ N := by
    refine le_trans ?_ modulus
    calc (2 : ℝ) ^ s ≤ (m : ℝ) ^ s := pow_le_pow_left₀ (by norm_num) hmR s
         _ ≤ (m : ℝ) ^ k := by apply pow_le_pow_right₀ (by linarith : 1 ≤ (m : ℝ)); dsimp [k]; omega
         _ = ↑(m ^ k) := by norm_cast
  have supply := primes k k1 (by simpa only [Nat.cast_pow] using modulus : (m : ℝ) ^ k ≤ W ^ N)
  have W2 : W ≤ W ^ 6 := by simpa only [pow_one] using pow_le_pow_right₀ W1 (show 1 ≤ 6 by decide)
  have Wsq : W ^ 2 ≤ W ^ 6 := pow_le_pow_right₀ W1 (by decide)
  have top : 11 * W ^ 6 ≤ W ^ N := by
    have t := mul_le_mul_of_nonneg_right (show 11 ≤ W by linarith) (pow_nonneg W0.le 6)
    calc 11 * W ^ 6 ≤ W ^ 7 := by nlinarith [t]
         _ ≤ W ^ N := pow_le_pow_right₀ W1 (by omega)
  have offsets (i : Fin (h+1)) : 0 ≤ (i : ℝ) ∧ (2 * (i : ℝ) + 1) * W ≤ W ^ 2 := by
    have hi : (i : ℝ) ≤ h := by exact_mod_cast i.is_le
    have hsize : 2 * (i : ℝ) + 1 ≤ W := by linarith only [large, hi]
    exact ⟨by positivity, by simpa [pow_two] using mul_le_mul_of_nonneg_right hsize W0.le⟩
  choose g hg congruent lower upper using fun i : Fin (h+1) => supply (10 * W ^ 6 + 2 * i * W)
    (show 10 * W ^ 6 + 2 * (i : ℝ) * W ∈ Set.Icc W (W ^ N) by
      constructor
      · nlinarith only [W2, W0, mul_nonneg (offsets i).1 W0.le]
      · refine le_trans ?_ top; nlinarith only [(offsets i).2, Wsq, W0])
  refine ⟨⟨g, (Fin.strictMono_iff_lt_succ.2 ?_).injective, fun i => ⟨hg i, congruent i, ?_⟩⟩, ?_⟩
  · intro i
    apply (Nat.cast_lt (α := ℝ)).1
    apply (log_lt_log_iff (by exact_mod_cast (hg _).pos) (by exact_mod_cast (hg _).pos)).1
    have l := lower i.succ
    have u := upper i.castSucc
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] at l u
    linarith
  · have lo : 10 * W ^ 6 ≤ log (g i) := by nlinarith only [lower i, mul_nonneg (offsets i).1 W0.le]
    have hi : log (g i) ≤ 11 * W ^ 6 := by nlinarith only [upper i, (offsets i).2, Wsq]
    constructor
    · rw [← exp_nat_mul, ← exp_log (by exact_mod_cast (hg i).pos : 0 < (g i : ℝ))]; exact exp_le_exp.mpr (by simpa using lo)
    · rw [← exp_nat_mul, ← exp_log (by exact_mod_cast (hg i).pos : 0 < (g i : ℝ))]; exact exp_le_exp.mpr (by simpa using hi)
  · intro U hU
    obtain ⟨p, pp, cp, lp, hp⟩ := supply U ⟨by nlinarith only [hU.1, W2, W0], le_trans hU.2 twoBound⟩
    refine ⟨p, pp, cp, lp, hp.trans ?_⟩
    change U + W ≤ U + √(W ^ 6)
    linarith only [Real.le_sqrt_of_sq_le Wsq]
