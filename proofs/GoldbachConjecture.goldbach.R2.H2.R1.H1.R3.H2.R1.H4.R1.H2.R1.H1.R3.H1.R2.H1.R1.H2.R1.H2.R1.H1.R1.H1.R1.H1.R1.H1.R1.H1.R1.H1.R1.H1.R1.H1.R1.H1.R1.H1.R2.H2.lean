import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2
import Mathlib

/-! Based on Levent Alpöge with Claude, with the grh-compact edition shortened
by Luke Sernau and colleagues, commit 72fead102f663d5c7a407964a13dc0cf9d977207.
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0. -/
/-! A deterministic multiple of the level in the Goldbach RH geometry.
The dyadic scale estimate is adapted from the compact GRH argument of
Alpöge and collaborators. The rounding argument uses only the real scales. -/
namespace GoldbachRoundedOrder
open Real

private lemma level {X : ℝ} (hX : 1 ≤ X) (e : ℕ)
    (hm : (2:ℝ)^(e+1) ≤ 2*√(exp X)) : ((e+1 : ℕ):ℝ)*22 ≤ 32*X := by
  cases e with
  | zero => norm_num; linarith
  | succ e =>
    have small : (2:ℝ)^(e+1) ≤ exp (X/2) := by
      rw [Real.exp_half]
      rw [pow_succ] at hm
      linarith
    have bound := Real.log_le_log (by positivity) small
    rw [Real.log_pow, Real.log_exp] at bound
    have base : (11/16:ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    push_cast at *
    nlinarith only [bound, mul_le_mul_of_nonneg_left base (by positivity : 0 ≤ (e:ℝ)+1),
      Nat.cast_nonneg (α := ℝ) e]

/-- The least level multiple at least x b lies in the required window, uniformly in the dyadic index. -/
theorem window (M : ℕ) (hM : 0 < M) :
    ∃ C : ℝ, ∀ X B : ℝ, 1 ≤ X → C ≤ log B → ∀ e : ℕ,
      (2:ℝ)^(e+1) ≤ 2 * √(exp X) → ∀ u : ℝ, 1e6*X ≤ u → 1e6*u ≤ B →
      let s := (e+1)*22
      let Q := M * 3^(Nat.log 3 s+5) * 2^s
      let a := Q * ⌈exp X * exp B / Q⌉₊
      exp B ≤ (a:ℝ) ∧ (a:ℝ) ≤ (exp B)^2 := by
  refine ⟨2*((M:ℝ)+20), ?_⟩
  intro X B hX threshold e dyadic u low high
  let s : ℕ := (e+1)*22
  let Q := M*3^(Nat.log 3 s+5)*2^s
  have Bs : 0 < B := by linarith only [hX, low, high]
  have sizeM := Real.log_le_sub_one_of_pos Bs
  have hs : (s:ℝ) ≤ 32*X := by simpa only [s, Nat.cast_mul, Nat.cast_ofNat] using level hX e dyadic
  have qpos : 0 < (Q:ℝ) := by dsimp [Q]; positivity
  have mpos : 0 < (M:ℝ) := by exact_mod_cast hM
  have expQ : (Q:ℝ) ≤ exp B := by
    apply (Real.log_le_iff_le_exp qpos).mp
    have qlog : log (Q:ℝ) = log (M:ℝ) + ((Nat.log 3 s:ℝ)+5)*log 3 + (s:ℝ)*log 2 := by
      simp [Q, Real.log_mul, mpos.ne', Real.log_pow]
    rw [qlog]
    have ls : (Nat.log 3 s:ℝ) ≤ s := by exact_mod_cast Nat.log_le_self 3 s
    have th := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3))
      (by positivity : 0 ≤ (Nat.log 3 s:ℝ)+5)
    have tw := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
      (Nat.cast_nonneg (α:=ℝ) s)
    linarith only [th, tw, Real.log_le_sub_one_of_pos mpos, ls, hs, threshold, sizeM, low, high, hX]
  have xone : 1 ≤ exp X := Real.one_le_exp_iff.mpr (by linarith only [hX])
  have room : exp X + 1 ≤ exp B := by
    calc
      exp X + 1 ≤ exp X * exp 1 := by
        nlinarith only [xone, mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1:ℝ)) (exp_pos X).le]
      _ = exp (X+1) := (Real.exp_add _ _).symm
      _ ≤ exp B := Real.exp_le_exp.mpr (by linarith only [hX, low, high])
  let y := exp X * exp B / (Q:ℝ)
  have y0 : 0 ≤ y := by dsimp [y]; positivity
  have down : exp X * exp B ≤ (Q:ℝ) * ⌈y⌉₊ := by
    simpa only [mul_comm (Q:ℝ)] using (div_le_iff₀ qpos).1 (Nat.le_ceil y)
  have up : (Q:ℝ) * ⌈y⌉₊ ≤ exp X * exp B + Q := by
    calc
      _ ≤ (Q:ℝ)*(y+1) := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one y0).le qpos.le
      _ = _ := by dsimp [y]; field_simp
  change exp B ≤ ((Q*⌈y⌉₊ : ℕ):ℝ) ∧ ((Q*⌈y⌉₊ : ℕ):ℝ) ≤ (exp B)^2
  push_cast
  constructor
  · exact (le_mul_of_one_le_left (exp_pos B).le xone).trans down
  · calc
      _ ≤ exp X * exp B + Q := up
      _ ≤ (exp X+1)*exp B := by linarith only [expQ]
      _ ≤ (exp B)^2 := by simpa [pow_two] using mul_le_mul_of_nonneg_right room (exp_pos B).le

end GoldbachRoundedOrder

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2.H2 := GoldbachRoundedOrder.window
