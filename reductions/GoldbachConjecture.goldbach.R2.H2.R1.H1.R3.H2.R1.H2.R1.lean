import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1

/-! Standalone local Goldbach H1 proof material. -/

section
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H2_R1
open Finset ArithmeticFunction
def H1 : Prop :=
  ∀ j : ℕ, 33 ≤ j → j ≤ 10^9 →
    10^6 * (∑ k ∈ Icc 1 j, moebius k)^2 ≤ 326041 * (j : ℤ)
def H2 : Prop :=
  ∀ n : ℕ, 600000 < n → n < 10^9 →
    (∀ j : ℕ, 33 ≤ j → j ≤ n →
      10^6 * (∑ k ∈ Icc 1 j, moebius k)^2 ≤ 326041 * (j : ℤ)) →
    |∑ k ∈ Icc 1 n, (moebius k : ℝ) / k| ≤ 1.713 / Real.sqrt n + Real.log n / n
lemma log_sqrt {x : ℝ} (hx : 600000 ≤ x) : Real.log (x+1) ≤ 0.0173 * Real.sqrt x := by
  have xp : 0 < x := by linarith
  have sq := Real.sq_sqrt xp.le
  have sn := Real.sqrt_nonneg x
  let t := Real.sqrt x / 774
  have t1 : 1 ≤ t := by dsimp [t]; nlinarith
  have tp : 0 < t := by linarith
  have bound : x+1 ≤ 600001*t^2 := by
    dsimp [t]
    nlinarith only [sq,hx]
  have lc : Real.log 600001 ≤ 13.36 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 600001)
      (by norm_num : (600001:ℝ) ≤ 2^19 * (23/20))
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at h
    have r := Real.log_le_sub_one_of_pos (show (0:ℝ) < 23/20 by norm_num)
    linarith only [h,r,Real.log_two_lt_d9]
  have h := Real.log_le_log (by linarith : 0 < x+1) bound
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
  have lt := Real.log_le_sub_one_of_pos tp
  change 1 ≤ Real.sqrt x / 774 at t1
  dsimp [t] at h lt
  linarith
theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1.H2 := by
  intro mertens transfer n lo hi
  have bound := transfer n lo hi (fun j hj hn => mertens j hj (hn.trans hi.le))
  have lower : 600000 ≤ (n:ℝ) := by exact_mod_cast lo.le
  have np : (0:ℝ) < n := by linarith
  have sp := Real.sqrt_pos.mpr np
  have sq := Real.sq_sqrt np.le
  have logs := log_sqrt lower
  have logn := Real.log_le_log np (show (n:ℝ) ≤ n+1 by linarith)
  have sqrt_bound : Real.log n / n ≤ 0.0173 / Real.sqrt n := by
    apply (div_le_div_iff₀ np sp).mpr
    nlinarith only [sq, mul_le_mul_of_nonneg_right (logn.trans logs) sp.le]
  have weight : |∑ k ∈ Icc 1 n, (moebius k : ℝ) / k| ≤ 1.7303 / Real.sqrt n := by
    calc
      _ ≤ _ := bound
      _ ≤ 1.713 / Real.sqrt n + 0.0173 / Real.sqrt n := by linarith only [sqrt_bound]
      _ = _ := by ring
  have nonneg := Real.log_nonneg (show (1:ℝ) ≤ n+1 by linarith)
  calc
    _ ≤ (1.7303 / Real.sqrt n) * (0.0173 * Real.sqrt n) :=
      mul_le_mul weight logs nonneg (by positivity)
    _ ≤ 0.03 := by field_simp; linarith
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H2_R1
end
