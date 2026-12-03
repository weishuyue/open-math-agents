import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3
import Mathlib

/-! Standalone local Goldbach H1 proof material. -/

section
namespace GoldbachAlternatingHarmonic
open Finset MeasureTheory intervalIntegral
noncomputable def S (u : ℝ) : ℝ :=
  ∑ k ∈ range ⌊u⌋₊, (-1:ℝ)^k / ((k:ℝ)+1)
namespace GoldbachBundlePrivate1
private noncomputable def remainder (n : ℕ) :=
  ∫ t : ℝ in 0..1, (-t)^n/(1+t)
end GoldbachBundlePrivate1
open GoldbachBundlePrivate1
namespace GoldbachBundlePrivate1
private theorem integrable_term (n : ℕ) :
    IntervalIntegrable (fun t : ℝ => (-t)^n/(1+t)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro x hx
  rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hx
  linarith [hx.1]
end GoldbachBundlePrivate1
namespace GoldbachBundlePrivate1
private theorem remainder_zero : remainder 0 = Real.log 2 := by
  unfold remainder
  simp only [pow_zero,one_div]
  have changeVar := intervalIntegral.integral_comp_add_left (a := (0:ℝ)) (b := 1)
    (f := fun t : ℝ => t⁻¹) 1
  rw [changeVar,integral_inv_of_pos (by norm_num) (by norm_num)]
  norm_num
end GoldbachBundlePrivate1
namespace GoldbachBundlePrivate1
private theorem step (k : ℕ) :
    remainder k - remainder (k+1) = (-1:ℝ)^k/((k:ℝ)+1) := by
  rw [remainder,remainder, ←intervalIntegral.integral_sub (integrable_term _) (integrable_term _)]
  calc
    _ = ∫ t : ℝ in 0..1, (-1:ℝ)^k*t^k := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ)≤1)] at ht
      have d : 1+t ≠ 0 := by linarith [ht.1]
      change (-t)^k/(1+t) - (-t)^(k+1)/(1+t) = (-1:ℝ)^k*t^k
      rw [pow_succ, ←mul_pow]
      field_simp
      ring
    _ = _ := by rw [intervalIntegral.integral_const_mul,integral_pow]; simp; ring
end GoldbachBundlePrivate1
namespace GoldbachBundlePrivate1
private theorem sum_remainder (n : ℕ) :
    Real.log 2 - ∑ k ∈ range n, (-1:ℝ)^k/((k:ℝ)+1) = remainder n := by
  induction n with
  | zero => simp [remainder_zero]
  | succ n ih => rw [sum_range_succ]; linarith only [step n,ih]
end GoldbachBundlePrivate1
theorem log_two_sub_S {u : ℝ} (hu : 0 < u) : |Real.log 2-S u| ≤ 1/u := by
  let n := ⌊u⌋₊
  change |Real.log 2-∑ k ∈ range n, (-1:ℝ)^k/((k:ℝ)+1)| ≤ _
  rw [sum_remainder]
  have a : |remainder n| ≤ ∫ t : ℝ in 0..1, t^n := by
    unfold remainder
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num) _ ((continuous_id.pow _).intervalIntegrable ..)
    filter_upwards with t
    intro ht
    have ht0 : (0:ℝ) ≤ t := le_of_lt ht.1
    simp only [Real.norm_eq_abs,abs_div,abs_pow,abs_neg,abs_of_nonneg ht0,
      abs_of_nonneg (by linarith : (0:ℝ) ≤ 1+t)]
    exact div_le_self (pow_nonneg ht0 _) (by linarith)
  refine a.trans ?_
  rw [integral_pow]
  simp only [one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]
  exact one_div_le_one_div_of_le hu (Nat.lt_floor_add_one u).le
theorem log_two_sub_S_sharp {u : ℝ} (hu : 1 ≤ u) : |Real.log 2-S u| ≤ (2/3)/u := by
  let n := ⌊u⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by simpa using hu)
  have up : 0 < u := by linarith
  change |Real.log 2-∑ k ∈ range n, (-1:ℝ)^k/((k:ℝ)+1)| ≤ _
  rw [sum_remainder]
  have ip (k : ℕ) : IntervalIntegrable (fun t : ℝ => t^k) volume 0 1 :=
    (continuous_id.pow k).intervalIntegrable ..
  have maj : |remainder n| ≤ ∫ t : ℝ in 0..1,t^n-(1/2)*t^(n+1) := by
    unfold remainder
    rw [←Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le (by norm_num) _
      ((ip n).sub ((ip (n+1)).const_mul _))
    filter_upwards with t
    intro ht
    have h0 : 0 ≤ t := ht.1.le
    simp only [Real.norm_eq_abs,abs_div,abs_pow,abs_neg,abs_of_nonneg h0,
      abs_of_nonneg (show 0≤1+t by linarith)]
    apply (div_le_iff₀ (show 0<1+t by linarith)).mpr
    have h := mul_nonneg (pow_nonneg h0 n) (mul_nonneg h0 (sub_nonneg.mpr ht.2))
    rw [pow_succ]; nlinarith only [h]
  rw [intervalIntegral.integral_sub (ip n) ((ip (n+1)).const_mul _),
    intervalIntegral.integral_const_mul,integral_pow,integral_pow] at maj
  simp only [one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.cast_succ] at maj
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  apply maj.trans
  apply le_trans _ (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2/3) up (Nat.lt_floor_add_one u).le)
  dsimp [n] at nn ⊢
  field_simp
  nlinarith
end GoldbachAlternatingHarmonic
end

section
namespace GoldbachLargeError
theorem large_losses {D H J : ℝ} (hd : 10^12 ≤ D) (hh : 1 < H)
    (hj : J ≤ (H-1)*38*(D+1)^(4/57:ℝ)) :
    J*((8+(3/2)*Real.log D)/Real.sqrt D) ≤ (H-1)/5 ∧
    J*(Real.log D/(2500*D^(1/4:ℝ))) ≤ (H-1)/50 := by
  have d1 : 1 ≤ D := by linarith
  have dpos : 0 < D := by linarith
  let t := D^(1/12:ℝ)
  have tp : 0 < t := Real.rpow_pos_of_pos dpos _
  have t10 : 10 ≤ t := by
    have h := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ 10^12) hd (by norm_num : (0:ℝ) ≤ 1/12)
    have e : ((10:ℝ)^12)^(1/12:ℝ) = 10 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 10)]
      norm_num
    exact e ▸ h
  have ht6 : t^6 = Real.sqrt D := by
    rw [Real.sqrt_eq_rpow]
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul dpos.le]
    norm_num
  have ht3 : t^3 = D^(1/4:ℝ) := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul dpos.le]
    norm_num
  have hlog : Real.log D ≤ 6*t := by
    have k := Real.log_le_sub_one_of_pos (show 0 < t/2 by positivity)
    rw [Real.log_div tp.ne' (by norm_num)] at k
    dsimp [t] at k
    rw [Real.log_rpow dpos] at k
    change Real.log D ≤ 6*D^(1/12:ℝ)
    linarith only [k,Real.log_two_lt_d9]
  have powbound : (D+1)^(4/57:ℝ) ≤ 2*t := calc
    _ ≤ (2*D)^(4/57:ℝ) := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    _ = (2:ℝ)^(4/57:ℝ) * D^(4/57:ℝ) := Real.mul_rpow (by norm_num) dpos.le
    _ ≤ 2*t := by
      have h2 : (2:ℝ)^(4/57:ℝ) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (4/57:ℝ) ≤ 1)
      exact mul_le_mul h2 (Real.rpow_le_rpow_of_exponent_le d1 (by norm_num)) (by positivity) (by norm_num)
  have hs := mul_le_mul_of_nonneg_left powbound (show 0 ≤ (H-1)*38 by linarith)
  have jcap : J ≤ (H-1)*(76*t) := by linarith
  have logpos := Real.log_nonneg d1
  have loss1 : J*((8+(3/2)*Real.log D)/Real.sqrt D) ≤ (H-1)/5 := by
    rw [← ht6, ← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    have loss := mul_le_mul jcap (show 8+3/2*Real.log D ≤ 19*t by linarith) (by linarith) (by positivity)
    have power : (10000:ℝ) ≤ t^4 := by
      have bound := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) t10 4
      norm_num at bound
      exact bound
    have hmul := mul_le_mul_of_nonneg_left power (show 0 ≤ (H-1)*t^2 by positivity)
    linarith only [loss,hmul,mul_nonneg (sub_nonneg.mpr hh.le) (sq_nonneg t)]
  have loss2 : J*(Real.log D/(2500*D^(1/4:ℝ))) ≤ (H-1)/50 := by
    rw [← ht3, ← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    have loss := mul_le_mul jcap hlog logpos (by positivity)
    have hmul := mul_le_mul_of_nonneg_left t10 (show 0 ≤ (H-1)*t^2 by positivity)
    linarith only [loss,hmul,mul_nonneg (sub_nonneg.mpr hh.le) (sq_nonneg t)]
  exact ⟨loss1,loss2⟩
theorem large_cutoff {D M H J W : ℝ} (hd : 10^12 ≤ D) (hh : 1 < H)
    (hj : J ≤ (H-1)*38*(D+1)^(4/57:ℝ))
    (hw : W ≤ 17*(H-1))
    (herr : |M-H| ≤ J*((8+(3/2)*Real.log D)/Real.sqrt D) +
      (22/1000)*W + J*(Real.log D/(2500*D^(1/4:ℝ)))) : 1 < M := by
  obtain ⟨loss1,loss2⟩ := large_losses hd hh hj
  have ww := mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 22/1000)
  linarith [neg_le_abs (M-H)]
theorem large_cutoff_weak {D M H J W : ℝ} (hd : 10^12 ≤ D) (hh : 1 < H)
    (hj : J ≤ (H-1)*38*(D+1)^(4/57:ℝ)) (hw : W ≤ 10*(H-1))
    (herr : |M-H| ≤ J*((8+(3/2)*Real.log D)/Real.sqrt D) +
      (64/1000)*W + J*(Real.log D/(900*D^(1/4:ℝ)))) : 1 < M := by
  obtain ⟨h1,h2⟩ := large_losses hd hh hj
  have he : J*(Real.log D/(900*D^(1/4:ℝ))) = (25/9)*(J*(Real.log D/(2500*D^(1/4:ℝ)))) := by
    ring
  rw [he] at herr
  linarith [neg_le_abs (M-H)]
noncomputable def indicator (y : ℝ) := if 10^12 ≤ y then (Real.log y)⁻¹ else 0
namespace GoldbachBundlePrivate2
private theorem logThreshold {y : ℝ} (h : 10^12 ≤ y) : 27 ≤ Real.log y := by
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<2^39)
    (le_trans (by norm_num : (2:ℝ)^39 ≤ 10^12) h)
  rw [Real.log_pow] at hl
  norm_num at hl
  linarith only [hl,Real.log_two_gt_d9]
end GoldbachBundlePrivate2
open GoldbachBundlePrivate2
theorem indicator_nonneg (y : ℝ) : 0 ≤ indicator y := by
  unfold indicator
  split_ifs with h
  · exact inv_nonneg.mpr (le_trans (by norm_num) (logThreshold h))
  · rfl
theorem indicator_le (y : ℝ) : indicator y ≤ 1/27 := by
  unfold indicator
  split_ifs with h
  · simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<27) (logThreshold h)
  · norm_num
theorem split_indicator {D r : ℝ} (hd : 1 ≤ D) (hr : 0 < r) :
    Real.log D * indicator (D/r) ≤ 2 + (Real.log D/27)*Real.sqrt r/D^(1/4:ℝ) := by
  have dp : 0 < D := lt_of_lt_of_le zero_lt_one hd
  have ld := Real.log_nonneg hd
  have rp : 0 < D^(1/4:ℝ) := Real.rpow_pos_of_pos dp _
  have extra : 0 ≤ (Real.log D/27)*Real.sqrt r/D^(1/4:ℝ) := by positivity
  by_cases h : D ≤ (D/r)^2
  · apply le_trans _ (le_add_of_nonneg_right extra)
    unfold indicator
    split_ifs with hy
    · have hp := logThreshold hy
      have hl := Real.log_le_log dp h
      rw [Real.log_pow] at hl
      rw [← div_eq_mul_inv]
      exact (div_le_iff₀ (by linarith)).mpr (by linarith)
    · simp
  · have dr : D ≤ r^2 := by
      have z : (D/r)^2 < D := lt_of_not_ge h
      rw [div_pow] at z
      have z' := (div_lt_iff₀ (sq_pos_of_pos hr)).mp z
      by_contra! hz
      nlinarith only [z',mul_le_mul_of_nonneg_left hz.le dp.le]
    have hg : D^(1/4:ℝ) ≤ Real.sqrt r := calc
      _ ≤ (r^2)^(1/4:ℝ) := Real.rpow_le_rpow dp.le dr (by norm_num)
      _ = _ := by rw [← Real.rpow_natCast,← Real.rpow_mul hr.le,Real.sqrt_eq_rpow]; norm_num
    have hx := mul_le_mul_of_nonneg_left (indicator_le (D/r)) ld
    have hh := mul_le_mul_of_nonneg_left hg (show 0 ≤ Real.log D/27 by positivity)
    have hq := (le_div_iff₀ rp).mpr hh
    linarith only [hx,hq]
namespace GoldbachBundlePrivate2
private theorem cell_raw {D r a b P Q : ℝ} (hD : 1 ≤ D) (hr : 0 < r)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (ha : |a| ≤ (3/2)/Real.sqrt (D/r) + P*indicator (D/r))
    (hb : |b-1| ≤ 8/Real.sqrt (D/r) + Q*indicator (D/r)) :
    |(b-1)-Real.log D*a| ≤ Real.sqrt r * ((8+(3/2)*Real.log D)/Real.sqrt D) +
      (Q/27+2*P) + (P/27)*(Real.log D*Real.sqrt r/D^(1/4:ℝ)) := by
  have dp : 0 < D := by linarith
  have ld := Real.log_nonneg hD
  have sd := Real.sqrt_pos.mpr dp
  have sr := Real.sqrt_pos.mpr hr
  have power : 0 < D^(1/4:ℝ) := Real.rpow_pos_of_pos dp _
  have h := mul_le_mul_of_nonneg_left ha ld
  have hi := mul_le_mul_of_nonneg_left (indicator_le (D/r)) hQ
  have hl := mul_le_mul_of_nonneg_left (split_indicator hD hr) hP
  rw [Real.sqrt_div dp.le] at h hb
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv] at h hb
  calc
    _ ≤ |b-1|+Real.log D*|a| := by simpa only [abs_mul,abs_of_nonneg ld] using abs_sub (b-1) (Real.log D*a)
    _ ≤ _ := by
      simp only [div_eq_mul_inv] at hl hi ⊢
      linarith only [h,hb,hi,hl]
end GoldbachBundlePrivate2
theorem cell_majorant {D r a b : ℝ} (hD : 1 ≤ D) (hr : 0 < r)
    (ha : |a| ≤ (3/2)/Real.sqrt (D/r) + 0.010032*indicator (D/r))
    (hb : |b-1| ≤ 8/Real.sqrt (D/r) + 0.0336*indicator (D/r)) :
    |(b-1)-Real.log D*a| ≤ Real.sqrt r *
      ((8+(3/2)*Real.log D)/Real.sqrt D + Real.log D/(2500*D^(1/4:ℝ))) + 22/1000 := by
  have raw := cell_raw hD hr (by norm_num : (0:ℝ) ≤ 0.010032) (by norm_num : (0:ℝ) ≤ 0.0336) ha hb
  have ld := Real.log_nonneg hD
  have pos : 0 ≤ Real.log D * Real.sqrt r / D^(1/4:ℝ) := by positivity
  simp only [div_eq_mul_inv,mul_inv_rev] at raw pos ⊢
  linarith only [raw,pos]
theorem cell_majorant_weak {D r a b : ℝ} (hD : 1 ≤ D) (hr : 0 < r)
    (ha : |a| ≤ (3/2)/Real.sqrt (D/r) + 0.03*indicator (D/r))
    (hb : |b-1| ≤ 8/Real.sqrt (D/r) + 0.09*indicator (D/r)) :
    |(b-1)-Real.log D*a| ≤ Real.sqrt r *
      ((8+(3/2)*Real.log D)/Real.sqrt D + Real.log D/(900*D^(1/4:ℝ))) + 64/1000 := by
  have raw := cell_raw hD hr (by norm_num : (0:ℝ) ≤ 0.03) (by norm_num : (0:ℝ) ≤ 0.09) ha hb
  have ld := Real.log_nonneg hD
  have pos : 0 ≤ Real.log D * Real.sqrt r / D^(1/4:ℝ) := by positivity
  simp only [div_eq_mul_inv,mul_inv_rev] at raw pos ⊢
  linarith only [raw,pos]
theorem convolution_of_majorant {D L C : ℝ} (A B : ℝ → ℝ) (h : ℕ → ℝ)
    (hbnd : ∀ k : ℕ, |(B (D/((k:ℝ)+1))-1)-Real.log D*A (D/((k:ℝ)+1))| ≤
      Real.sqrt ((k:ℝ)+1)*L+C)
    (hs : Summable (fun k : ℕ => |h k| *Real.sqrt ((k:ℝ)+1))) :
    |(∑' k : ℕ, h k*(B (D/((k:ℝ)+1))-Real.log D*A (D/((k:ℝ)+1)))) - ∑' k, h k| ≤
      (∑' k : ℕ, |h k| * Real.sqrt ((k:ℝ)+1))*L + (∑' k, |h k|)*C := by
  let y (k : ℕ) := D/((k:ℝ)+1)
  let m (k : ℕ) := |h k| * Real.sqrt ((k:ℝ)+1)
  let err (k : ℕ) := h k*((B (y k)-1)-Real.log D*A (y k))
  have hW : Summable (fun k => |h k|) := by
    apply Summable.of_nonneg_of_le (fun k => abs_nonneg _) _ hs
    intro k
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_sqrt.mpr (le_add_of_nonneg_left (Nat.cast_nonneg k)))
  have hsumh : Summable h := hW.of_abs
  have hsum : Summable (fun k => m k*L + |h k| *C) :=
    (hs.mul_right L).add (hW.mul_right _)
  have goal (k : ℕ) : |err k| ≤ m k*L+|h k| *C := by
    have h0 := hbnd k
    have h1 := mul_le_mul_of_nonneg_left h0 (abs_nonneg (h k))
    dsimp [err,m,y]
    rw [abs_mul]
    linarith only [h1]
  have se : Summable err := Summable.of_norm_bounded hsum (by simpa only [Real.norm_eq_abs] using goal)
  have eqf : (fun k => h k*(B (y k)-Real.log D*A (y k))) = fun k => err k + h k := by
    funext; dsimp [err]; ring
  change |(∑' k, h k*(B (y k)-Real.log D*A (y k)))-∑' k, h k| ≤ _
  rw [eqf,se.tsum_add hsumh,add_sub_cancel_right]
  calc
    _ ≤ ∑' k, |err k| := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm se.norm
    _ ≤ _ := le_trans ((by simpa only [Real.norm_eq_abs] using se.norm : Summable (fun k => |err k|)).tsum_mono hsum goal) (by
      rw [(hs.mul_right L).tsum_add (hW.mul_right C),tsum_mul_right,tsum_mul_right])
theorem convolution_large {D : ℝ} (hD : 1 ≤ D) (A B : ℝ → ℝ) (h : ℕ → ℝ)
    (hA : ∀ y, 0 < y → y ≤ D → |A y| ≤ (3/2)/Real.sqrt y + 0.010032*indicator y)
    (hB : ∀ y, 0 < y → y ≤ D → |B y-1| ≤ 8/Real.sqrt y + 0.0336*indicator y)
    (hs : Summable (fun k : ℕ => |h k| *Real.sqrt ((k:ℝ)+1))) :
    |(∑' k : ℕ, h k*(B (D/((k:ℝ)+1))-Real.log D*A (D/((k:ℝ)+1)))) - ∑' k, h k| ≤
      (∑' k : ℕ, |h k| * Real.sqrt ((k:ℝ)+1))*((8+(3/2)*Real.log D)/Real.sqrt D) +
      22/1000*(∑' k, |h k|) + (∑' k : ℕ, |h k| * Real.sqrt ((k:ℝ)+1))*(Real.log D/(2500*D^(1/4:ℝ))) := by
  have major (k : ℕ) := cell_majorant hD (r := (k:ℝ)+1) (by positivity)
    (hA _ (div_pos (by linarith) (by positivity))
      (div_le_self (by linarith) (le_add_of_nonneg_left (Nat.cast_nonneg k))))
    (hB _ (div_pos (by linarith) (by positivity))
      (div_le_self (by linarith) (le_add_of_nonneg_left (Nat.cast_nonneg k))))
  apply (convolution_of_majorant A B h major hs).trans_eq
  ring
theorem convolution_large_weak {D : ℝ} (hD : 1 ≤ D) (A B : ℝ → ℝ) (h : ℕ → ℝ)
    (hA : ∀ y, 0 < y → y ≤ D → |A y| ≤ (3/2)/Real.sqrt y + 0.03*indicator y)
    (hB : ∀ y, 0 < y → y ≤ D → |B y-1| ≤ 8/Real.sqrt y + 0.09*indicator y)
    (hs : Summable (fun k : ℕ => |h k| *Real.sqrt ((k:ℝ)+1))) :
    |(∑' k : ℕ, h k*(B (D/((k:ℝ)+1))-Real.log D*A (D/((k:ℝ)+1)))) - ∑' k, h k| ≤
      (∑' k : ℕ, |h k| * Real.sqrt ((k:ℝ)+1))*((8+(3/2)*Real.log D)/Real.sqrt D) +
      64/1000*(∑' k, |h k|) + (∑' k : ℕ, |h k| * Real.sqrt ((k:ℝ)+1))*(Real.log D/(900*D^(1/4:ℝ))) := by
  have major (k : ℕ) := cell_majorant_weak hD (r := (k:ℝ)+1) (by positivity)
    (hA _ (div_pos (by linarith) (by positivity))
      (div_le_self (by linarith) (le_add_of_nonneg_left (Nat.cast_nonneg k))))
    (hB _ (div_pos (by linarith) (by positivity))
      (div_le_self (by linarith) (le_add_of_nonneg_left (Nat.cast_nonneg k))))
  apply (convolution_of_majorant A B h major hs).trans_eq
  ring
end GoldbachLargeError
end

section
namespace GoldbachEulerKernel
open ArithmeticFunction Finset
open scoped ArithmeticFunction
noncomputable def twist (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun d => f d / d, by simp⟩
theorem twist_mul (f g : ArithmeticFunction ℝ) : twist (f*g) = twist f * twist g := by
  ext d
  change (f*g) d / (d:ℝ) = _
  rw [mul_apply, Finset.sum_div, mul_apply]
  apply sum_congr rfl
  intro ab hab
  obtain ⟨hd,_⟩ := Nat.mem_divisorsAntidiagonal.mp hab
  change f ab.1 * g ab.2 / d = (f ab.1 / ab.1) * (g ab.2 / ab.2)
  rw [← hd, Nat.cast_mul]
  ring
theorem twist_one : twist (1 : ArithmeticFunction ℝ) = 1 := by
  ext n
  change (1 : ArithmeticFunction ℝ) n / n = _
  by_cases hn : n = 1 <;> simp [hn]
noncomputable def target (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => if d.Coprime n then (moebius d : ℝ)/Nat.totient d else 0, by simp⟩
noncomputable def mobiusOverId := twist (moebius : ArithmeticFunction ℝ)
namespace GoldbachBundlePrivate3
private noncomputable def scaledTarget (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => (d:ℝ) * target n d, by simp⟩
end GoldbachBundlePrivate3
open GoldbachBundlePrivate3
namespace GoldbachBundlePrivate3
private theorem unscale (n : ℕ) : twist (scaledTarget n) = target n := by
  ext d
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  change (d:ℝ)*target n d/d = target n d
  field_simp
end GoldbachBundlePrivate3
noncomputable def kernel (n : ℕ) :=
  twist ((zeta : ArithmeticFunction ℝ) * scaledTarget n)
theorem factorization (n : ℕ) : mobiusOverId * kernel n = target n := by
  rw [mobiusOverId, kernel, ← twist_mul, ← mul_assoc, coe_moebius_mul_coe_zeta, one_mul, unscale]
@[simp] theorem mobiusOverId_apply (d : ℕ) : mobiusOverId d = (moebius d : ℝ)/d := rfl
@[simp] theorem target_apply (n d : ℕ) :
    target n d = if d.Coprime n then (moebius d : ℝ)/Nat.totient d else 0 := rfl
theorem target_multiplicative (n : ℕ) : (target n).IsMultiplicative := by
  constructor
  · simp
  intro a b hab
  simp only [target_apply, Nat.coprime_mul_iff_left, Nat.totient_mul hab,
    isMultiplicative_moebius.map_mul_of_coprime hab, Int.cast_mul, Nat.cast_mul]
  split_ifs <;> first | tauto | ring
namespace GoldbachBundlePrivate3
private theorem scaledTarget_multiplicative (n : ℕ) : (scaledTarget n).IsMultiplicative := by
  constructor
  · change ((1:ℕ):ℝ) * target n 1 = 1
    simp [(target_multiplicative n).map_one]
  intro a b hab
  change ((a*b:ℕ):ℝ) * target n (a*b) = _
  rw [Nat.cast_mul, (target_multiplicative n).map_mul_of_coprime hab]
  change _ = ((a:ℝ)*target n a) * ((b:ℝ)*target n b)
  ring
end GoldbachBundlePrivate3
theorem twist_multiplicative {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative) :
    (twist f).IsMultiplicative := by
  constructor
  · change f 1 / ((1:ℕ):ℝ) = 1
    simp [hf.map_one]
  intro a b hab
  change f (a*b) / ((a*b:ℕ):ℝ) = (f a / a)*(f b / b)
  rw [Nat.cast_mul,hf.map_mul_of_coprime hab]
  ring
theorem kernel_multiplicative (n : ℕ) : (kernel n).IsMultiplicative :=
  twist_multiplicative (isMultiplicative_zeta.natCast.mul (scaledTarget_multiplicative n))
namespace GoldbachBundlePrivate3
private theorem scaledTarget_prime_pow (n p k : ℕ) (hp : p.Prime) :
    scaledTarget n (p^(k+2)) = 0 := by
  change ((p^(k+2):ℕ):ℝ) * target n _ = 0
  simp [moebius_apply_prime_pow hp (show k+2 ≠ 0 by omega),
    show k+2 ≠ 1 by omega]
end GoldbachBundlePrivate3
theorem kernel_prime_pow (n p k : ℕ) (hp : p.Prime) :
    kernel n (p^(k+1)) =
      if p ∣ n then 1/(p:ℝ)^(k+1) else -1/((p:ℝ)^(k+1)*(p-1:ℝ)) := by
  change ((zeta : ArithmeticFunction ℝ) * scaledTarget n) (p^(k+1)) / _ = _
  rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [pow_zero, pow_one, scaledTarget_prime_pow n p _ hp,
    Finset.sum_const_zero, zero_add, Nat.cast_pow]
  have hone := (scaledTarget_multiplicative n).map_one
  rw [hone]
  have he : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hh : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have ht : (p.totient : ℝ) = p-1 := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  change ((p:ℝ) * target n p + 1)/_ = _
  rw [target_apply, moebius_apply_prime hp, ht]
  by_cases hd : p ∣ n
  · simp [hp.coprime_iff_not_dvd,hd]
  · simp only [hp.coprime_iff_not_dvd,hd,not_false_eq_true,if_true,if_false,
      Int.cast_neg,Int.cast_one]
    field_simp [sub_ne_zero.mpr hh.ne', he]
    ring
end GoldbachEulerKernel
end

section
namespace GoldbachMomentBridge
theorem propagate {c T C D : ℝ} (hc : 0 ≤ c) (hT : 0 < T) (hD : T ≤ D)
    (hC : 0 ≤ C) (hbase : 4 ≤ Real.log T)
    (hcheck : c*(T+1)^(4/57 : ℝ)*(C+Real.sqrt 2*Real.log T) < Real.sqrt T) :
    c*(D+1)^(4/57 : ℝ)*(C+Real.sqrt 2*Real.log D) < Real.sqrt D := by
  let t := D/T
  have ht : 1 ≤ t := (one_le_div hT).2 hD
  have ht0 : 0 < t := by linarith
  have hDt : D = T*t := by dsimp [t]; field_simp
  have hDpos : 0 < D := lt_of_lt_of_le hT hD
  have hpow : (D+1)^(4/57 : ℝ) ≤ (T+1)^(4/57 : ℝ)*t^(4/57 : ℝ) := by
    rw [← Real.mul_rpow (by linarith : 0 ≤ T+1) ht0.le]
    apply Real.rpow_le_rpow (by linarith) _ (by norm_num)
    nlinarith
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 (1/4 : ℝ))
  rw [Real.log_rpow ht0] at hlog
  have hQ : 1 ≤ t^(1/4 : ℝ) := Real.one_le_rpow ht (by norm_num)
  have hB : 4 * Real.sqrt 2 ≤ C+Real.sqrt 2*Real.log T := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg 2) (show 0 ≤ Real.log T - 4 by linarith)]
  have hscale : C+Real.sqrt 2*Real.log D ≤ (C+Real.sqrt 2*Real.log T)*t^(1/4 : ℝ) := by
    rw [hDt,Real.log_mul hT.ne' ht0.ne']
    nlinarith [mul_nonneg (show 0 ≤ t^(1/4 : ℝ)-1 by linarith)
        (show 0 ≤ C+Real.sqrt 2*Real.log T-4*Real.sqrt 2 by linarith),
      mul_nonneg (Real.sqrt_nonneg 2) (show 0 ≤ 4*(t^(1/4 : ℝ)-1)-Real.log t by linarith)]
  have hcombo : t^(4/57 : ℝ)*t^(1/4 : ℝ) ≤ Real.sqrt t := by
    rw [← Real.rpow_add ht0, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  have hBnonneg : 0 ≤ C+Real.sqrt 2*Real.log T := by positivity [show 0 ≤ Real.log T by linarith]
  have hscaleNonneg : 0 ≤ (C+Real.sqrt 2*Real.log T)*t^(1/4 : ℝ) := by positivity
  calc
    _ ≤ c*((T+1)^(4/57 : ℝ)*t^(4/57 : ℝ))*((C+Real.sqrt 2*Real.log T)*t^(1/4 : ℝ)) := by
      apply le_trans (mul_le_mul_of_nonneg_left hscale (show 0 ≤ c*(D+1)^(4/57 : ℝ) by positivity))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hc) hscaleNonneg
    _ = (c*(T+1)^(4/57 : ℝ)*(C+Real.sqrt 2*Real.log T))*(t^(4/57 : ℝ)*t^(1/4 : ℝ)) := by ring
    _ ≤ _ * Real.sqrt t := mul_le_mul_of_nonneg_left hcombo (by positivity)
    _ < Real.sqrt T * Real.sqrt t := mul_lt_mul_of_pos_right hcheck (Real.sqrt_pos.2 ht0)
    _ = Real.sqrt D := by rw [hDt,Real.sqrt_mul hT.le]
theorem fractionPower {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a^4 ≤ b^57) : a^(4/57 : ℝ) ≤ b := by
  have hh := Real.rpow_le_rpow (show 0 ≤ a^4 by positivity) h (by norm_num : (0:ℝ) ≤ 1/57)
  rw [← Real.rpow_natCast_mul ha, ← Real.rpow_natCast_mul hb] at hh
  norm_num at hh ⊢
  convert hh using 1
theorem logLower (T : ℝ) (h : (2:ℝ)^8 ≤ T) : 4 ≤ Real.log T := by
  have hh := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at hh
  norm_num at hh
  linarith only [hh,Real.log_two_gt_d9]
namespace GoldbachBundlePrivate4
private theorem sqrtTwoUpper : Real.sqrt 2 ≤ (142:ℝ)/100 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
end GoldbachBundlePrivate4
open GoldbachBundlePrivate4
namespace GoldbachBundlePrivate4
private theorem baseSmall :
    38*((10000000:ℝ)+1)^(4/57:ℝ)*(1+Real.sqrt 2*Real.log 10000000)<Real.sqrt 10000000 := by
  have hp : ((10000000:ℝ)+1)^(4/57:ℝ) ≤ 13/4 := fractionPower (by norm_num) (by norm_num) (by norm_num)
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<10000000) (by norm_num : (10000000:ℝ) ≤ 2^24)
  rw [Real.log_pow] at hl
  norm_num at hl
  have h17 : Real.log 10000000 ≤ 17 := by linarith only [hl, Real.log_two_lt_d9]
  have hs : (3160:ℝ) ≤ Real.sqrt 10000000 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  calc
    _ ≤ 38*(13/4 : ℝ)*(1+142/100*17) := by
      gcongr
      exact sqrtTwoUpper
    _ < 3160 := by norm_num
    _ ≤ _ := hs
end GoldbachBundlePrivate4
namespace GoldbachBundlePrivate4
private theorem baseLarge :
    38*((20000000:ℝ)+1)^(4/57:ℝ)*(779/100+Real.sqrt 2*Real.log 20000000)<Real.sqrt 20000000 := by
  have hp : ((20000000:ℝ)+1)^(4/57:ℝ) ≤ 10/3 := fractionPower (by norm_num) (by norm_num) (by norm_num)
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<20000000) (by norm_num : (20000000:ℝ) ≤ 2^25)
  rw [Real.log_pow] at hl
  norm_num at hl
  have h18 : Real.log 20000000 ≤ 18 := by linarith only [hl, Real.log_two_lt_d9]
  have hs : (4470:ℝ) ≤ Real.sqrt 20000000 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  calc
    _ ≤ 38*(10/3 : ℝ)*(779/100+142/100*18) := by
      gcongr
      exact sqrtTwoUpper
    _ < 4470 := by norm_num
    _ ≤ _ := hs
end GoldbachBundlePrivate4
theorem scalarSmall {D : ℝ} (hD : 10000000 ≤ D) :
    38*(D+1)^(4/57:ℝ)*(1+Real.sqrt 2*Real.log D)<Real.sqrt D :=
  propagate (by norm_num) (by norm_num) hD (by norm_num) (logLower _ (by norm_num)) baseSmall
theorem scalarSmallReserve {D : ℝ} (hD : 10000000 ≤ D) :
    38*(D+1)^(4/57:ℝ)*(1+Real.sqrt 2*Real.log D) < (9/10)*Real.sqrt D := by
  have base : (169/4:ℝ)*((10000000:ℝ)+1)^(4/57:ℝ)*(1+Real.sqrt 2*Real.log 10000000)
      < Real.sqrt 10000000 := by
    have hp : ((10000000:ℝ)+1)^(4/57:ℝ) ≤ 31/10 :=
      fractionPower (by norm_num) (by norm_num) (by norm_num)
    have hl := Real.log_le_log (by norm_num : (0:ℝ)<10000000^3)
      (by norm_num : (10000000:ℝ)^3 ≤ 2^70)
    rw [Real.log_pow,Real.log_pow] at hl
    norm_num at hl
    have hlog : Real.log 10000000 ≤ 81/5 := by linarith only [hl,Real.log_two_lt_d9]
    have hs : (3160:ℝ) ≤ Real.sqrt 10000000 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    calc
      _ ≤ (169/4:ℝ)*(31/10)*(1+(142/100)*(81/5)) := by gcongr; exact sqrtTwoUpper
      _ < 3160 := by norm_num
      _ ≤ _ := hs
  have h := propagate (by norm_num : 0 ≤ (169/4:ℝ)) (by norm_num) hD
    (by norm_num) (logLower _ (by norm_num)) base
  have hr := Real.sqrt_pos.mpr (show 0 < D by linarith)
  linarith only [h,hr]
theorem scalarThree {D : ℝ} (hD : 10000000 ≤ D) :
    38*(D+1)^(4/57:ℝ)*(3+Real.sqrt 2*Real.log D) < Real.sqrt D := by
  have h := scalarSmallReserve hD
  have l := Real.log_le_log (by positivity : (0:ℝ)<2^20)
    (show (2:ℝ)^20 ≤ D by norm_num; linarith)
  rw [Real.log_pow] at l
  norm_num at l
  have hl : (13:ℝ) ≤ Real.log D := by linarith only [l,Real.log_two_gt_d9]
  have hs : (4/3:ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have mul := mul_le_mul hs hl (by norm_num : (0:ℝ) ≤ 13) (Real.sqrt_nonneg 2)
  have ratio : 9*(3+Real.sqrt 2*Real.log D) ≤ 10*(1+Real.sqrt 2*Real.log D) := by linarith
  have w : 0 ≤ 38*(D+1)^(4/57:ℝ) := by positivity [show 0 ≤ D by linarith]
  have bound := mul_le_mul_of_nonneg_left ratio w
  linarith only [bound,h]
theorem scalarLarge {D : ℝ} (hD : 20000000 ≤ D) :
    38*(D+1)^(4/57:ℝ)*(779/100+Real.sqrt 2*Real.log D)<Real.sqrt D :=
  propagate (by norm_num) (by norm_num) hD (by norm_num) (logLower _ (by norm_num)) baseLarge
theorem mainTerm_of_bounds {D C M H J : ℝ} (hD : 0 < D) (hH : 1 < H)
    (hC : 0 ≤ C+Real.sqrt 2*Real.log D)
    (hscalar : 38*(D+1)^(4/57:ℝ)*(C+Real.sqrt 2*Real.log D)<Real.sqrt D)
    (hmoment : J ≤ (H-1)*38*(D+1)^(4/57:ℝ))
    (herror : |M-H| ≤ J*(C+Real.sqrt 2*Real.log D)/Real.sqrt D) : 1 < M := by
  have hroot := Real.sqrt_pos.2 hD
  have hh := mul_lt_mul_of_pos_left hscalar (sub_pos.mpr hH)
  have hj := mul_le_mul_of_nonneg_right hmoment hC
  have hb : J*(C+Real.sqrt 2*Real.log D)/Real.sqrt D < H-1 := by
    apply (div_lt_iff₀ hroot).2
    linarith only [hh,hj]
  have hab := abs_lt.mp (lt_of_le_of_lt herror hb)
  linarith only [hab.1]
theorem convolutionError {D C : ℝ} (hD : 1 ≤ D) (A B : ℝ → ℝ) (h : ℕ → ℝ)
    (hA : ∀ y, 0 < y → y ≤ D → Real.sqrt y*|A y| ≤ Real.sqrt 2)
    (hB : ∀ y, 0 < y → y ≤ D → Real.sqrt y*|B y-1| ≤ C)
    (hs : Summable (fun k : ℕ => |h k| *Real.sqrt ((k:ℝ)+1))) :
    |(∑' k : ℕ, h k*(B (D/((k:ℝ)+1))-Real.log D*A (D/((k:ℝ)+1)))) - ∑' k, h k| ≤
      (∑' k : ℕ, |h k| *Real.sqrt ((k:ℝ)+1))*(C+Real.sqrt 2*Real.log D)/Real.sqrt D := by
  have hDpos : 0 < D := by linarith
  have hlog : 0 ≤ Real.log D := Real.log_nonneg hD
  let Y : ℕ → ℝ := fun k => D/((k:ℝ)+1)
  let mass : ℕ → ℝ := fun k => |h k| *Real.sqrt ((k:ℝ)+1)
  let err : ℕ → ℝ := fun k => h k*(B (Y k)-Real.log D*A (Y k))-h k
  let K := (C+Real.sqrt 2*Real.log D)/Real.sqrt D
  have hbound (k : ℕ) : |err k| ≤ mass k*K := by
    have hkp : (0:ℝ) < (k:ℝ)+1 := by positivity
    have hy : 0 < Y k := div_pos hDpos hkp
    have hyl : Y k ≤ D := by
      dsimp [Y]
      exact div_le_self hDpos.le (le_add_of_nonneg_left (Nat.cast_nonneg k))
    have ha := hA _ hy hyl
    have hb := hB _ hy hyl
    have hyroot : 0 < Real.sqrt (Y k) := Real.sqrt_pos.2 hy
    have he : |(B (Y k)-1)-Real.log D*A (Y k)| ≤ (C+Real.sqrt 2*Real.log D)/Real.sqrt (Y k) := by
      apply le_trans (abs_sub _ _)
      rw [abs_mul, abs_of_nonneg hlog, le_div_iff₀ hyroot]
      nlinarith [mul_le_mul_of_nonneg_right ha hlog]
    have hfactor : err k = h k*((B (Y k)-1)-Real.log D*A (Y k)) := by dsimp [err]; ring
    rw [hfactor, abs_mul]
    apply (mul_le_mul_of_nonneg_left he (abs_nonneg (h k))).trans_eq
    dsimp [mass,K,Y]
    rw [Real.sqrt_div hDpos.le]
    field_simp [(Real.sqrt_pos.2 hDpos).ne', (Real.sqrt_pos.2 hkp).ne']
  have hmajor : Summable (fun k => mass k*K) := hs.mul_right K
  have hsumerr : Summable err := Summable.of_norm_bounded hmajor (by simpa [Real.norm_eq_abs] using hbound)
  have hsumh : Summable h := by
    apply Summable.of_norm_bounded hs
    intro k
    rw [Real.norm_eq_abs]
    apply le_mul_of_one_le_right (abs_nonneg _)
    exact Real.one_le_sqrt.mpr (le_add_of_nonneg_left (Nat.cast_nonneg k))
  have hterm : (fun k => h k*(B (Y k)-Real.log D*A (Y k))) = fun k => err k+h k := by
    funext k
    dsimp [err]; ring
  change |(∑' k, h k*(B (Y k)-Real.log D*A (Y k)))-∑' k, h k| ≤ _
  rw [hterm, hsumerr.tsum_add hsumh, add_sub_cancel_right]
  calc
    _ ≤ ∑' k, |err k| := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsumerr.norm
    _ ≤ ∑' k, mass k*K := (by simpa only [Real.norm_eq_abs] using hsumerr.norm : Summable (fun k => |err k|)).tsum_mono hmajor hbound
    _ = _ := by rw [tsum_mul_right]; dsimp [K,mass]; ring
theorem mainTerm_of_convolution {D C M H : ℝ} (hD : 1 ≤ D) (hH : 1 < H)
    (A B : ℝ → ℝ) (h : ℕ → ℝ)
    (hA : ∀ y, 0 < y → y ≤ D → Real.sqrt y * |A y| ≤ Real.sqrt 2)
    (hB : ∀ y, 0 < y → y ≤ D → Real.sqrt y * |B y-1| ≤ C)
    (hs : Summable (fun k : ℕ => |h k| * Real.sqrt ((k:ℝ)+1)))
    (heuler : H = ∑' k, h k)
    (hconv : M = ∑' k : ℕ, h k*(B (D/((k:ℝ)+1))-Real.log D*A (D/((k:ℝ)+1))))
    (hmoment : (∑' k : ℕ, |h k| * Real.sqrt ((k:ℝ)+1)) ≤ (H-1)*38*(D+1)^(4/57:ℝ))
    (hscalar : 38*(D+1)^(4/57:ℝ)*(C+Real.sqrt 2*Real.log D)<Real.sqrt D) : 1 < M := by
  have hC : 0 ≤ C := (mul_nonneg (Real.sqrt_nonneg 1) (abs_nonneg _)).trans (hB 1 zero_lt_one hD)
  apply mainTerm_of_bounds (by linarith : 0 < D) hH
    (add_nonneg hC (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hD))) hscalar hmoment
  rw [heuler,hconv]
  exact convolutionError hD A B h hA hB hs
end GoldbachMomentBridge
end

section
namespace GoldbachCutoff
def cutoff (n : ℕ) := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
theorem cube_lt (n : ℕ) (hn : 0 < n) : n ^ 3 < (cutoff n + 1) ^ 8 := by
  let q := Nat.sqrt (Nat.sqrt n)
  have hq : 0 < q := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr hn)
  have qfour : q ^ 4 ≤ n := calc
    q ^ 4 = (q ^ 2) ^ 2 := by ring
    _ ≤ (Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left (Nat.sqrt_le' _) _
    _ ≤ n := Nat.sqrt_le' _
  have bound : n < (cutoff n + 1)^2 * q := by
    apply (Nat.div_lt_iff_lt_mul hq).mp
    exact Nat.lt_succ_sqrt' _
  have h : n^3 * n < (cutoff n + 1)^8 * n := calc
    n^3 * n = n^4 := by ring
    _ < ((cutoff n + 1)^2 * q)^4 := Nat.pow_lt_pow_left bound (by decide)
    _ = (cutoff n + 1)^8 * q^4 := by ring
    _ ≤ (cutoff n + 1)^8 * n := Nat.mul_le_mul_left _ qfour
  exact Nat.lt_of_mul_lt_mul_right h
theorem min_cutoff {n : ℕ} (hn : 50000 < n) : 57 ≤ cutoff n := by
  by_contra! h
  have h1 := cube_lt n (by omega)
  have h2 := Nat.pow_le_pow_left (show cutoff n + 1 ≤ 57 by omega) 8
  have h3 := Nat.pow_le_pow_left (show 50001 ≤ n by omega) 3
  omega
theorem middle_cutoff {n : ℕ} (hn : n ≤ 10^25) : cutoff n < 10^12 := by
  unfold cutoff
  apply Nat.sqrt_lt'.mpr
  by_cases hs : n < 10^24
  · exact lt_of_le_of_lt (Nat.div_le_self _ _) (by norm_num at hs ⊢; omega)
  · have lo : 10^24 ≤ n := by omega
    have hq := Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt lo)
    have hcalc : Nat.sqrt (Nat.sqrt (10^24)) = 10^6 := by decide +kernel
    rw [hcalc] at hq
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    have hh := Nat.mul_le_mul_left ((10^12)^2) hq
    omega
end GoldbachCutoff
end

section
namespace GoldbachMixedBudget
open Set
theorem from_endpoints {c w lo hi x : ℝ} {m : ℕ} (hc : 0 ≤ c) (hw : w ≤ 1)
    (low : 0 ≤ lo) (xlo : lo ≤ x) (xhi : x ≤ hi)
    (left : c*lo^m+w*lo < lo-1) (right : c*hi^m+w*hi < hi-1) :
    c*x^m+w*x < x-1 := by
  let f := fun y : ℝ => c*y^m-(1-w)*y
  have hf : ConvexOn ℝ (Ici 0) f :=
    (ConvexOn.smul hc (convexOn_pow m)).sub
      (ConcaveOn.smul (sub_nonneg.mpr hw) (concaveOn_id (convex_Ici _)))
  have hseg := (hf.convex_lt (-1)).segment_subset (x:=lo) (y:=hi)
    ⟨low,show f lo < -1 by dsimp [f]; linarith only [left]⟩
    ⟨low.trans (xlo.trans xhi),show f hi < -1 by dsimp [f]; linarith only [right]⟩
  rw [segment_eq_Icc (xlo.trans xhi)] at hseg
  have h := (hseg ⟨xlo,xhi⟩).2
  dsimp [f] at h
  linarith only [h]
theorem positive {h j : ℝ} (low : 1.31 ≤ h)
    (fourth : j ≤ 0.0183*3.35*h^4) (third : j ≤ 0.0229*4.35*h^3)
    (second : j ≤ 0.0229*8.3*h^2) (first : j ≤ 0.0229*24.5*h) :
    j+0.0965*h < h-1 := by
  by_cases a : h ≤ 1.65
  · have e := from_endpoints (c:=0.0183*3.35) (w:=0.0965) (m:=4)
      (by norm_num) (by norm_num) (by norm_num) low a (by norm_num) (by norm_num)
    linarith only [e,fourth]
  by_cases b : h ≤ 1.91
  · have e := from_endpoints (c:=0.0229*4.35) (w:=0.0965) (m:=3)
      (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge a) b (by norm_num) (by norm_num)
    linarith only [e,third]
  by_cases d : h ≤ 2.95
  · have e := from_endpoints (c:=0.0229*8.3) (w:=0.0965) (m:=2)
      (by norm_num) (by norm_num) (by norm_num) (le_of_not_ge b) d (by norm_num) (by norm_num)
    linarith only [e,second]
  linarith only [first,le_of_not_ge d]
end GoldbachMixedBudget
end

section
namespace GoldbachMomentShape
namespace GoldbachBundlePrivate7
private theorem fourthRootBound {x p : ℝ} {m : ℕ} (xh : 0 ≤ x) (ph : 0 ≤ p) (m0 : 0 < m)
    (bound : x^4 ≤ p^m) : x^(4/(m:ℝ)) ≤ p := by
  have mr : (0:ℝ) < m := by exact_mod_cast m0
  have hh := Real.rpow_le_rpow (pow_nonneg xh 4) bound (one_div_nonneg.mpr mr.le)
  rw [← Real.rpow_natCast_mul xh, ← Real.rpow_natCast_mul ph] at hh
  simpa [div_eq_mul_inv, mr.ne'] using hh
end GoldbachBundlePrivate7
open GoldbachBundlePrivate7
namespace GoldbachBundlePrivate7
private theorem slab {D hi L p r s : ℝ} {k : ℕ}
    (lo : 1 ≤ D) (upper : D ≤ hi) (hlog : hi^32 ≤ (2:ℝ)^k)
    (hL : k*0.69315/32 ≤ L) (bigL : L ≤ 14.5)
    (pp : 0 ≤ p) (rp : 0 ≤ r) (lower : s^2 ≤ D)
    (pb : (hi+1)^4 ≤ p^57) (rb : (hi+1)^4 ≤ r^75)
    (pu : p*(1+0.56*L) ≤ 0.0229*s) (ru : r*(1+0.56*L) ≤ 0.0183*s) :
    Real.log D ≤ 14.5 ∧
    (D+1)^(4/57:ℝ)*((1+0.56*Real.log D)/Real.sqrt D) ≤ 0.0229 ∧
    (D+1)^(4/75:ℝ)*((1+0.56*Real.log D)/Real.sqrt D) ≤ 0.0183 := by
  have pos : 0 < D := by linarith
  have lh := Real.log_le_log (pow_pos pos 32) ((pow_le_pow_left₀ pos.le upper 32).trans hlog)
  rw [Real.log_pow,Real.log_pow] at lh
  push_cast at lh
  have kh := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 0.69315 by linarith only [Real.log_two_lt_d9])
    (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  have dl : Real.log D ≤ L := by linarith only [lh,kh,hL]
  have up := pow_le_pow_left₀ (by linarith : 0 ≤ D+1) (add_le_add_left upper 1) 4
  have q0 := fourthRootBound (by linarith : 0 ≤ D+1) pp (by decide : 0<57) (up.trans pb)
  have q1 := fourthRootBound (by linarith : 0 ≤ D+1) rp (by decide : 0<75) (up.trans rb)
  have rt := Real.le_sqrt_of_sq_le lower
  have sr := Real.sqrt_pos.mpr pos
  have g0 : 0 ≤ 1+0.56*Real.log D := by positivity [Real.log_nonneg lo]
  have gc : 1+0.56*Real.log D ≤ 1+0.56*L := by linarith only [dl]
  refine ⟨dl.trans bigL,?_,?_⟩
  · rw [← mul_div_assoc]
    apply (div_le_iff₀ sr).mpr
    have z := (mul_le_mul q0 gc g0 pp).trans pu
    linarith only [z,rt]
  · rw [← mul_div_assoc]
    apply (div_le_iff₀ sr).mpr
    have z := (mul_le_mul q1 gc g0 rp).trans ru
    linarith only [z,rt]
end GoldbachBundlePrivate7
theorem bounds {D : ℝ} (lo : 1048576 ≤ D) (hi : D ≤ 1900000) :
    Real.log D ≤ 14.5 ∧
    (D+1)^(4/57:ℝ)*((1+0.56*Real.log D)/Real.sqrt D) ≤ 0.0229 ∧
    (D+1)^(4/75:ℝ)*((1+0.56*Real.log D)/Real.sqrt D) ≤ 0.0183 := by
  have d1 : 1 ≤ D := by linarith
  by_cases b0 : D ≤ 1080000
  · apply slab (L:=13.907) (p:=2.651) (r:=2.098) (s:=1024) (k:=642) d1 b0
      (by exact_mod_cast (by decide +kernel : (1080000:ℕ)^32 ≤ 2^642)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((by norm_num : (1024:ℝ)^2 ≤ 1048576).trans (lo)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases b1 : D ≤ 1200000
  · apply slab (L:=14.015) (p:=2.671) (r:=2.11) (s:=1039) (k:=647) d1 b1
      (by exact_mod_cast (by decide +kernel : (1200000:ℕ)^32 ≤ 2^647)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((by norm_num : (1039:ℝ)^2 ≤ 1080000).trans (le_of_not_ge b0)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases b2 : D ≤ 1430000
  · apply slab (L:=14.188) (p:=2.704) (r:=2.13) (s:=1095) (k:=655) d1 b2
      (by exact_mod_cast (by decide +kernel : (1430000:ℕ)^32 ≤ 2^655)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((by norm_num : (1095:ℝ)^2 ≤ 1200000).trans (le_of_not_ge b1)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases b3 : D ≤ 1750000
  · apply slab (L:=14.383) (p:=2.743) (r:=2.153) (s:=1195) (k:=664) d1 b3
      (by exact_mod_cast (by decide +kernel : (1750000:ℕ)^32 ≤ 2^664)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ((by norm_num : (1195:ℝ)^2 ≤ 1430000).trans (le_of_not_ge b2)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply slab (L:=14.47) (p:=2.759) (r:=2.163) (s:=1322) (k:=668) d1 hi
    (by exact_mod_cast (by decide +kernel : (1900000:ℕ)^32 ≤ 2^668)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ((by norm_num : (1322:ℝ)^2 ≤ 1750000).trans (le_of_not_ge b3)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
end GoldbachMomentShape
end

section
namespace GoldbachPrimeTail
open Finset
noncomputable def absent (x : ℝ) :=
  (1+1/((x-1)*(Real.sqrt x-1)))/(1-1/(x-1)^2)
noncomputable def present (x : ℝ) :=
  (1+1/Real.sqrt x)/x^(1/38:ℝ)
namespace GoldbachBundlePrivate8
private theorem absent_le {x : ℝ} (hx : 1024 ≤ x) :
    absent x ≤ 1+2/(x*Real.sqrt x) := by
  set s := Real.sqrt x
  have hs : 32 ≤ s := Real.le_sqrt_of_sq_le (by nlinarith)
  have hsq : s^2 = x := Real.sq_sqrt (by linarith)
  have sx : 0 < x-1 := by linarith
  have tx : 0 < x-2 := by linarith
  have ss : 0 < s-1 := by linarith
  have xp : 0 < x := by linarith
  have sp : 0 < s := by linarith
  have zn : 1 - 1/(x-1)^2 ≠ 0 := by
    apply ne_of_gt
    have : 1/(x-1)^2 < 1 := (div_lt_one (by positivity)).2 (by nlinarith)
    linarith
  change (1+1/((x-1)*(s-1)))/(1-1/(x-1)^2) ≤ _
  have eq : (1+1/((x-1)*(s-1)))/(1-1/(x-1)^2) =
      1+(x+s-2)/((s-1)*x*(x-2)) := by
    apply (div_eq_iff zn).mpr
    field_simp [sx.ne',ss.ne',xp.ne',tx.ne']
    ring
  rw [eq]
  apply add_le_add_right
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hpoly : (x+s-2)*s ≤ 2*(s-1)*(x-2) := by
    rw [← hsq]
    nlinarith [mul_nonneg ss.le (show 0 ≤ s^2-2*s-4 by nlinarith [sq_nonneg (s-2)])]
  nlinarith only [mul_le_mul_of_nonneg_left hpoly xp.le]
end GoldbachBundlePrivate8
open GoldbachBundlePrivate8
namespace GoldbachBundlePrivate8
private theorem present_le {x : ℝ} (hx : 1024 ≤ x) : present x ≤ 1 := by
  have xp : 0 < x := by linarith
  have hs : 32 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by nlinarith)
  have hs' : 0 < Real.sqrt x := by linarith
  have hr : 33/32 ≤ x^((38:ℝ)⁻¹) := by
    apply (Real.le_rpow_inv_iff_of_pos (by norm_num) xp.le (by norm_num)).mpr
    exact le_trans (by norm_num : (33/32:ℝ)^(38:ℝ) ≤ 1024) hx
  apply (div_le_one (Real.rpow_pos_of_pos xp _)).mpr
  rw [one_div (38:ℝ)]
  apply le_trans _ hr
  have := (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<32) hs)
  linarith
end GoldbachBundlePrivate8
namespace GoldbachBundlePrivate8
private noncomputable def balance (x : ℝ) := 1 - 2/Real.sqrt x
end GoldbachBundlePrivate8
namespace GoldbachBundlePrivate8
private theorem balance_bounds {x : ℝ} (hx : 1023 ≤ x) :
    14/15 ≤ balance x ∧ balance x ≤ 1 := by
  have hs : 30 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by nlinarith)
  have sp : 0 < Real.sqrt x := by linarith
  unfold balance
  constructor
  · have h : 2/Real.sqrt x ≤ 1/15 := by
      apply (div_le_iff₀ sp).mpr
      linarith
    linarith
  · exact sub_le_self _ (by positivity)
end GoldbachBundlePrivate8
namespace GoldbachBundlePrivate8
private theorem balance_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    balance x ≤ balance y := by
  unfold balance
  gcongr
end GoldbachBundlePrivate8
namespace GoldbachBundlePrivate8
private theorem factor_step {x : ℝ} (hx : 1025 ≤ x) :
    max (absent x) (present x) * balance (x-2) ≤ balance x := by
  have h0 : 1023 ≤ x-2 := by linarith
  set s := Real.sqrt x
  set t := Real.sqrt (x-2)
  have sp : 0 < s := Real.sqrt_pos.2 (by linarith)
  have tp : 0 < t := Real.sqrt_pos.2 (by linarith)
  have hs : s^2 = x := Real.sq_sqrt (by linarith)
  have ht : t^2 = x-2 := Real.sq_sqrt (by linarith)
  have le : t ≤ s := Real.sqrt_le_sqrt (by linarith)
  have z : s*(s-t) ≥ 1 := by nlinarith [sq_nonneg (s-t)]
  have diff : 1/(x*s) ≤ 1/t-1/s := by
    rw [← hs]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right z sp.le, le]
  have xp : 0 < x := by linarith
  have hm : max (absent x) (present x) ≤ 1 + 2/(x*s) :=
    max_le (absent_le (by linarith)) ((present_le (by linarith)).trans (by
      have : 0 ≤ 2/(x*s) := by positivity
      linarith))
  obtain ⟨hB,hB1⟩ := balance_bounds h0
  have hB0 : 0 ≤ balance (x-2) := by linarith
  have err := mul_le_mul_of_nonneg_left hB1 (show 0 ≤ 2/(x*s) by
    positivity)
  calc
    _ ≤ (1+2/(x*s))*balance (x-2) := mul_le_mul_of_nonneg_right hm hB0
    _ ≤ balance (x-2)+2/(x*s) := by linarith only [err]
    _ ≤ balance x := by
      change 1-2/t+2/(x*s) ≤ 1-2/s
      simp only [div_eq_mul_inv] at diff ⊢
      linarith only [diff]
end GoldbachBundlePrivate8
namespace GoldbachBundlePrivate8
private theorem partial_bound {S : Finset ℕ} (hS : ∀ p ∈ S, 1024 < p ∧ Odd p)
    (N : ℕ) (hN : 1023 ≤ N) (hmax : ∀ p ∈ S, p ≤ N) :
    ∏ p ∈ S, max (absent p) (present p) ≤ (15/14)*balance N := by
  induction S using Finset.induction_on_max generalizing N with
  | empty =>
    simp only [prod_empty]
    have := (balance_bounds (show (1023:ℝ) ≤ N by exact_mod_cast hN)).1
    linarith
  | insert a S hlt ih =>
    have ha := hS a (mem_insert_self ..)
    have apos : 1025 ≤ a := ha.1
    have haN := hmax a (mem_insert_self ..)
    have bound := ih (fun p hp => hS p (mem_insert_of_mem hp)) (a-2) (by omega)
      (fun p hp => by obtain ⟨_,x,hx⟩ := hS p (mem_insert_of_mem hp)
                      obtain ⟨y,hy⟩ := ha.2
                      have := hlt p hp
                      omega)
    have step := factor_step (x := (a:ℝ)) (by exact_mod_cast apos)
    have eqn : ((a-2:ℕ):ℝ) = (a:ℝ)-2 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [eqn] at bound
    have pos : 0 ≤ max (absent a) (present a) := by
      apply le_trans _ (le_max_right ..)
      unfold present
      positivity
    rw [prod_insert (show a ∉ S by intro h; exact (hlt a h).false)]
    calc
      _ ≤ max (absent a) (present a) * (15/14 * balance ((a:ℝ)-2)) :=
        mul_le_mul_of_nonneg_left bound pos
      _ ≤ 15/14 * balance (a:ℝ) := by linarith only [step]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply balance_mono (by positivity)
        exact_mod_cast haN
end GoldbachBundlePrivate8
theorem product_le (S : Finset ℕ) (hS : ∀ p ∈ S, 1024 < p ∧ Odd p) :
    ∏ p ∈ S, max (absent p) (present p) ≤ 15/14 := by
  let N := max 1023 (S.sup id)
  have hN : 1023 ≤ N := le_max_left ..
  have b := partial_bound hS N hN (fun p hp => (Finset.le_sup (f:=id) hp).trans (le_max_right ..))
  have := (balance_bounds (show (1023:ℝ) ≤ N by exact_mod_cast hN)).2
  linarith
end GoldbachPrimeTail
end

section
namespace GoldbachLocalSieve
open ArithmeticFunction
structure Entry where
  remaining : ℕ
  sign : ℤ
deriving Inhabited, Repr
def strip (p : ℕ) (s : Entry) : Entry :=
  if s.remaining%p=0 then
    let q := s.remaining/p
    if q%p=0 then ⟨1,0⟩ else ⟨q,-s.sign⟩
  else s
namespace GoldbachBundlePrivate9
private structure Valid (n k : ℕ) (s : Entry) : Prop where
  pos : 0<s.remaining
  dvd : s.remaining ∣ n
  value : s.sign*moebius s.remaining = moebius n
  cleared : ∀ p, p.Prime → p≤k → ¬p ∣ s.remaining
end GoldbachBundlePrivate9
open GoldbachBundlePrivate9
namespace GoldbachBundlePrivate9
private theorem valid_strip {n k : ℕ} {s : Entry} (v : Valid n k s) (hp : (k+1).Prime) :
    Valid n (k+1) (strip (k+1) s) := by
  let p := k+1
  let q := s.remaining/p
  have hp' : p.Prime := hp
  by_cases h : p ∣ s.remaining
  · have eq : p*q = s.remaining := Nat.mul_div_cancel' h
    have qd : q ∣ s.remaining := ⟨p,by simpa [Nat.mul_comm] using eq.symm⟩
    have qp : 0<q := by
      apply Nat.pos_of_ne_zero
      intro h0
      rw [h0, Nat.mul_zero] at eq
      exact (Nat.ne_of_gt v.pos) eq.symm
    by_cases dup : p ∣ q
    · have H : strip p s = ⟨1,0⟩ := by simp [strip,Nat.dvd_iff_mod_eq_zero.mp h,q,Nat.dvd_iff_mod_eq_zero.mp dup]
      rw [show k+1=p from rfl,H]
      have zero : moebius s.remaining=0 := by
        apply moebius_eq_zero_of_not_squarefree
        intro sf
        apply Nat.squarefree_iff_prime_squarefree.mp sf p hp'
        rw [←eq]
        exact mul_dvd_mul_left p dup
      refine ⟨by decide,one_dvd _,?_,?_⟩
      · simpa [zero] using v.value
      · intro r hr _
        exact hr.not_dvd_one
    · have H : strip p s = ⟨q,-s.sign⟩ := by
        simp only [strip,Nat.dvd_iff_mod_eq_zero.mp h, if_true]
        exact if_neg (dup ∘ Nat.dvd_iff_mod_eq_zero.mpr)
      rw [show k+1=p from rfl,H]
      refine ⟨qp,qd.trans v.dvd,?_,?_⟩
      · have hm : moebius s.remaining = -moebius q := by
          rw [←eq,isMultiplicative_moebius.map_mul_of_coprime (hp'.coprime_iff_not_dvd.mpr dup),
            moebius_apply_prime hp',neg_one_mul]
        simpa [hm] using v.value
      · intro r hr hk
        by_cases hrp : r=p
        · simpa [hrp] using dup
        · exact fun hd => v.cleared r hr (by dsimp [p] at hk hrp; omega) (hd.trans qd)
  · have H : strip p s = s := by simp [strip, show s.remaining%p≠0 from h ∘ Nat.dvd_iff_mod_eq_zero.mpr]
    rw [show k+1=p from rfl,H]
    refine ⟨v.pos,v.dvd,v.value,?_⟩
    intro r hr hk
    by_cases hrp : r=p
    · simpa [hrp] using h
    · exact v.cleared r hr (by dsimp [p] at hk hrp; omega)
end GoldbachBundlePrivate9
def index (lo p j : ℕ) : ℕ := p*(lo/p+j+1)-(lo+1)
namespace GoldbachBundlePrivate9
private theorem index_add (lo p j : ℕ) (hp : 0<p) :
    lo+1+index lo p j = p*(lo/p+j+1) := by
  have b := Nat.lt_mul_div_succ lo hp
  have c := Nat.mul_le_mul_left p (show lo/p+1 ≤ lo/p+j+1 by omega)
  unfold index
  omega
end GoldbachBundlePrivate9
namespace GoldbachBundlePrivate9
private theorem index_inj {lo p i j : ℕ} (hp : 0<p) (h : index lo p i=index lo p j) : i=j := by
  have e := congrArg (lo+1+·) h
  rw [index_add _ _ _ hp,index_add _ _ _ hp] at e
  have := Nat.eq_of_mul_eq_mul_left hp e
  omega
end GoldbachBundlePrivate9
def read (a : Array Entry) (i : ℕ) := a[i]?.getD default
def stamp (lo p : ℕ) : ℕ → Array Entry → Array Entry
  | 0, a => a
  | k+1, a =>
      let i := index lo p k
      stamp lo p k (a.setIfInBounds i (strip p (read a i)))
namespace GoldbachBundlePrivate9
private theorem stamp_size (lo p k : ℕ) (a : Array Entry) : (stamp lo p k a).size=a.size := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp [stamp,ih]
end GoldbachBundlePrivate9
namespace GoldbachBundlePrivate9
private theorem stamp_miss (lo p k : ℕ) (a : Array Entry) (i : ℕ)
    (h : ∀ j<k, index lo p j≠i) : read (stamp lo p k a) i = read a i := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [stamp,ih _ (fun j hj => h j (by omega))]
    simp [read,Array.getElem?_setIfInBounds_ne (h k (by omega))]
end GoldbachBundlePrivate9
namespace GoldbachBundlePrivate9
private theorem stamp_hit (lo p k : ℕ) (a : Array Entry) (j : ℕ)
    (hp : 0<p) (hj : j<k) (ha : index lo p j < a.size) :
    read (stamp lo p k a) (index lo p j) = strip p (read a (index lo p j)) := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    by_cases h : j<k
    · rw [stamp,ih _ h (by simpa using ha)]
      have hd : index lo p k ≠ index lo p j := fun e => by have := index_inj hp e; omega
      simp [read,Array.getElem?_setIfInBounds_ne hd]
    · have eq : j=k := by omega
      subst k
      rw [stamp,stamp_miss _ _ _ _ _ (fun i h e => by have := index_inj hp e; omega)]
      simp [read,Array.getElem?_setIfInBounds_self_of_lt ha]
end GoldbachBundlePrivate9
def table (lo len : ℕ) : ℕ → Array Entry
  | 0 => (Array.range len).map fun i => ⟨lo+1+i,1⟩
  | k+1 =>
    let a := table lo len k
    if (k+1).Prime then stamp lo (k+1) ((lo+len)/(k+1)-lo/(k+1)) a else a
namespace GoldbachBundlePrivate9
private theorem table_size (lo len k : ℕ) : (table lo len k).size=len := by
  induction k with
  | zero => simp [table]
  | succ k ih => simp only [table]; split <;> simpa [stamp_size] using ih
end GoldbachBundlePrivate9
namespace GoldbachBundlePrivate9
private theorem table_valid (lo len k i : ℕ) (hi : i<len) :
    Valid (lo+1+i) k (read (table lo len k) i) := by
  induction k with
  | zero =>
    have e : read (table lo len 0) i = ⟨lo+1+i,1⟩ := by simp [table,read,hi]
    rw [e]
    exact ⟨by change 0<lo+1+i;omega,dvd_refl _,by simp,fun p hp h => by have := hp.two_le; omega⟩
  | succ k ih =>
    by_cases hp : (k+1).Prime
    · simp only [table,if_pos hp]
      let p := k+1
      by_cases hit : p ∣ lo+1+i
      · obtain ⟨j,hj⟩ := hit
        have hl : lo/p < j := (Nat.div_lt_iff_lt_mul (by dsimp [p]; omega)).mpr (by rw [Nat.mul_comm,←hj];omega)
        have hu : j ≤ (lo+len)/p := (Nat.le_div_iff_mul_le (by dsimp [p]; omega)).mpr (by rw [Nat.mul_comm,←hj];omega)
        let j' := j-(lo/p+1)
        have he : lo/p+j'+1=j := by dsimp [j'];omega
        have idx : index lo p j'=i := by simp [index,he,←hj]
        have s := stamp_hit lo p ((lo+len)/p-lo/p) (table lo len k) j' (by dsimp [p];omega)
          (by dsimp [j'];omega) (by simpa [idx,table_size] using hi)
        rw [idx] at s
        rw [s]
        exact valid_strip ih hp
      · have miss (j : ℕ) : index lo p j≠i := by
          intro e
          apply hit
          exact ⟨_,by simpa [e] using index_add lo p j (by dsimp [p];omega)⟩
        rw [stamp_miss _ _ _ _ _ (fun j _ => miss j)]
        have hq : ¬p ∣ (read (table lo len k) i).remaining := fun hd => hit (hd.trans ih.dvd)
        simpa [strip,show (read (table lo len k) i).remaining%p≠0 from hq ∘ Nat.dvd_iff_mod_eq_zero.mpr,
          p] using valid_strip ih hp
    · simp only [table,if_neg hp]
      refine ⟨ih.pos,ih.dvd,ih.value,?_⟩
      intro p hP h
      have ne : p≠k+1 := fun e => hp (e ▸ hP)
      exact ih.cleared p hP (by omega)
end GoldbachBundlePrivate9
def value (a : Array Entry) (lo n : ℕ) :=
  let e := read a (n-(lo+1))
  if e.remaining=1 then e.sign else -e.sign
theorem value_spec (lo len n : ℕ) (hl : lo<n) (hu : n≤lo+len) :
    value (table lo len (lo+len).sqrt) lo n = moebius n := by
  let i := n-(lo+1)
  let e := read (table lo len (lo+len).sqrt) i
  have eq : lo+1+i=n := by dsimp [i];omega
  have V := table_valid lo len (lo+len).sqrt i (by dsimp [i];omega)
  rw [eq] at V
  change (if e.remaining=1 then e.sign else -e.sign) = _
  by_cases h : e.remaining=1
  · simpa [h] using (show e.sign*moebius e.remaining = moebius n from V.value)
  · have prime : e.remaining.Prime := by
      by_contra hn
      have big : 2≤e.remaining := by have H : 0<e.remaining := V.pos;omega
      have small : e.remaining.minFac ≤ (lo+len).sqrt := Nat.le_sqrt.mpr (by
        have a := Nat.minFac_sq_le_self V.pos hn
        have b : e.remaining ≤ n := Nat.le_of_dvd (by omega) V.dvd
        simpa [pow_two] using a.trans (b.trans hu))
      exact V.cleared _ (Nat.minFac_prime (by omega : e.remaining≠1)) small (Nat.minFac_dvd _)
    simpa [h,moebius_apply_prime prime] using (show e.sign*moebius e.remaining = moebius n from V.value)
def primesAfter : ℕ → ℕ → List ℕ
  | 0, _ => []
  | len+1, k =>
    let rest := primesAfter len (k+1)
    if (k+1).Prime then (k+1) :: rest else rest
theorem primesAfter_append (len rest k : ℕ) :
    primesAfter (len+rest) k = primesAfter len k ++ primesAfter rest (k+len) := by
  induction len generalizing k with
  | zero => simp [primesAfter]
  | succ len ih =>
    rw [Nat.succ_add]
    simp only [primesAfter]
    split <;> simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (k+1)
def finish (s : Entry) : ℤ := if s.remaining=1 then s.sign else -s.sign
def trial : List ℕ → Entry → ℤ
  | [], s => finish s
  | p::ps, s => if s.remaining < p*p then finish s else trial ps (strip p s)
namespace GoldbachBundlePrivate9
private theorem finish_spec {n k : ℕ} {s : Entry} (v : Valid n k s)
    (h : s.remaining < (k+1)^2) : finish s = moebius n := by
  by_cases h1 : s.remaining=1
  · simpa [finish,h1] using v.value
  · have prime : s.remaining.Prime := by
      by_contra hn
      have m := Nat.minFac_sq_le_self v.pos hn
      have b : s.remaining.minFac ≤ k := by
        by_contra! hk
        have lower := Nat.pow_le_pow_left (by omega : k + 1 ≤ s.remaining.minFac) 2
        omega
      exact v.cleared _ (Nat.minFac_prime h1) b (Nat.minFac_dvd _)
    simpa [finish,h1,moebius_apply_prime prime] using v.value
end GoldbachBundlePrivate9
namespace GoldbachBundlePrivate9
private theorem trial_spec (len k n : ℕ) (s : Entry) (hn : 0<n) (v : Valid n k s)
    (h : n<(k+len+1)^2) : trial (primesAfter len k) s = moebius n := by
  induction len generalizing k s with
  | zero =>
    apply finish_spec v
    exact (Nat.le_of_dvd hn v.dvd).trans_lt (by simpa using h)
  | succ len ih =>
    have bound : n<(k+1+len+1)^2 := by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
    by_cases hp : (k+1).Prime
    · simp only [primesAfter,if_pos hp,trial]
      split <;> rename_i hh
      · exact finish_spec v (by simpa [pow_two] using hh)
      · exact ih _ _ (valid_strip v hp) bound
    · rw [primesAfter,if_neg hp]
      apply ih _ _ _ bound
      refine ⟨v.pos,v.dvd,v.value,?_⟩
      intro p hP hh
      have : p≠k+1 := fun e => hp (e ▸ hP)
      exact v.cleared p hP (by omega)
end GoldbachBundlePrivate9
def trialMoebius (bound n : ℕ) : ℤ := trial (primesAfter bound.sqrt 0) ⟨n,1⟩
theorem trialMoebius_spec (bound n : ℕ) (hn : 0<n) (hu : n≤bound) :
    trialMoebius bound n = moebius n := by
  apply trial_spec _ 0 n _ hn
  · exact ⟨hn,dvd_refl _,by simp,fun p hp hh => by have := hp.two_le;omega⟩
  · simpa using hu.trans_lt (Nat.lt_succ_sqrt' bound)
end GoldbachLocalSieve
end

section
namespace GoldbachSingularSeries
open Finset Filter
def factor (j : ℕ) : ℚ :=
  if Nat.Prime (2*(j+1)+1) then 1 - 1/(4*((j:ℚ)+1)^2) else 1
def partialProduct (N : ℕ) : ℚ := 2 * ∏ j ∈ range N, factor j
namespace GoldbachBundlePrivate10
private theorem factor_bounds (n : ℕ) :
    1 - 1/(4*((n:ℚ)+1)^2) ≤ factor n ∧ factor n ≤ 1 := by
  unfold factor
  split <;> constructor <;> first | rfl | exact sub_le_self _ (by positivity)
end GoldbachBundlePrivate10
open GoldbachBundlePrivate10
theorem partial_bounds (N : ℕ) (hN : 19 ≤ N) :
    131/100 + 67/(200*(N:ℚ)) ≤ partialProduct N ∧ partialProduct N ≤ 134/100 := by
  induction N, hN using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have hn' : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
    have hp : 0 ≤ partialProduct n := le_trans (by positivity) ih.1
    have hstep : partialProduct (n+1) = partialProduct n * factor n := by
      simp [partialProduct, prod_range_succ, mul_assoc]
    rw [hstep]
    obtain ⟨hlo,hhi⟩ := factor_bounds n
    constructor
    · have lower := mul_le_mul_of_nonneg_left hlo hp
      have loss := mul_le_mul_of_nonneg_right ih.2 (by positivity : 0 ≤ 1/(4*((n:ℚ)+1)^2))
      have budget : 67/(200*((n:ℚ)+1)) + (134/100)/(4*((n:ℚ)+1)^2) ≤ 67/(200*(n:ℚ)) := by
        field_simp
        nlinarith
      push_cast
      rw [mul_sub, mul_one] at lower
      rw [div_eq_mul_one_div (134 / 100 : ℚ) (4*((n:ℚ)+1)^2)] at budget
      linarith only [ih.1, lower, loss, budget]
    · simpa using (mul_le_mul_of_nonneg_left hhi hp).trans (by simpa using ih.2)
theorem limit_lower {H : ℝ}
    (h : Tendsto (fun N => (partialProduct N : ℝ)) atTop (nhds H)) :
    (131:ℝ)/100 ≤ H := by
  apply ge_of_tendsto h
  filter_upwards [eventually_ge_atTop 19] with N hN
  have a := (partial_bounds N hN).1
  have b : (131:ℚ)/100 ≤ partialProduct N := le_trans (le_add_of_nonneg_right (by positivity)) a
  have c := (Rat.cast_le (K := ℝ)).mpr b
  simpa using c
theorem exists_limit : ∃ H : ℝ, 131/100 ≤ H ∧
    Tendsto (fun N => (partialProduct N : ℝ)) atTop (nhds H) := by
  have hpos (N : ℕ) : (0:ℚ) ≤ partialProduct N := by
    by_cases hN : 19 ≤ N
    · exact le_trans (by positivity) (partial_bounds N hN).1
    · have hsmall : ∀ i : Fin 19, 0 ≤ partialProduct i.val := by decide +kernel
      exact hsmall ⟨N, by omega⟩
  have anti : Antitone (fun N => (partialProduct N : ℝ)) := by
    apply antitone_nat_of_succ_le
    intro N
    have h := mul_le_mul_of_nonneg_left (factor_bounds N).2 (hpos N)
    have hh : partialProduct (N+1) ≤ partialProduct N := by
      simpa [partialProduct, prod_range_succ, mul_assoc] using h
    exact_mod_cast hh
  have lower : BddBelow (Set.range fun N => (partialProduct N : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro x ⟨N,rfl⟩
    simpa using (Rat.cast_le (K := ℝ)).mpr (hpos N)
  have convergence := tendsto_atTop_ciInf anti lower
  exact ⟨_, limit_lower convergence, convergence⟩
end GoldbachSingularSeries
end

section
namespace GoldbachMomentProducts
open Finset
def scale : ℕ := 10^6
namespace GoldbachBundlePrivate11
private def bisect (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | k+1, lo, hi =>
    let m := (lo+hi)/2
    if m^38 ≤ p*scale^38 then bisect p k m hi else bisect p k lo m
end GoldbachBundlePrivate11
open GoldbachBundlePrivate11
def root38 (p : ℕ) : ℚ := (bisect p 22 scale (2*scale) : ℚ) / scale
def root2 (p : ℕ) : ℚ := (Nat.sqrt (p*scale^2) : ℚ) / scale
def absent (p : ℕ) : ℚ :=
  (1 + 1/(((p:ℚ)-1)*(root2 p-1))) / (1-1/((p:ℚ)-1)^2)
def present (p : ℕ) : ℚ := (1+1/root2 p)/root38 p
def ratio (p : ℕ) : ℚ := ((p:ℚ)-2)/((p:ℚ)-1)
def oddPrimes := (Icc 3 1024).filter Nat.Prime
def cap (p t : ℕ) : ℚ := (⌈max (absent p) (present p * ratio p ^ t) * scale⌉ : ℚ) / scale
def productCap (t : ℕ) : ℚ :=
  (15/14) * present 2 * (100/131)^t * ∏ p ∈ oddPrimes, cap p t
private def capChunk (t lo hi : ℕ) : ℚ :=
  ∏ p ∈ Ico lo hi, if p.Prime then cap p t else 1

private theorem capChunk_join (t : ℕ) {lo mid hi : ℕ} (a : lo ≤ mid) (b : mid ≤ hi) :
    capChunk t lo mid * capChunk t mid hi = capChunk t lo hi := prod_Ico_consecutive _ a b

private theorem product_eq_chunks (t : ℕ) :
    (∏ p ∈ oddPrimes, cap p t) = capChunk t 3 1025 := by
  unfold oddPrimes capChunk
  rw [prod_filter]
  congr

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem base_bound : 0 ≤ present 2 ∧ present 2 ≤ 16762507/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_0_0 : 0 ≤ capChunk 0 3 67 ∧ capChunk 0 3 67 ≤ 128290154/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_0_1 : 0 ≤ capChunk 0 67 131 ∧ capChunk 0 67 131 ≤ 10215854/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_0_2 : 0 ≤ capChunk 0 131 195 ∧ capChunk 0 131 195 ≤ 10076237/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_0_3 : 0 ≤ capChunk 0 195 259 ∧ capChunk 0 195 259 ≤ 10037163/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_0_4 : 0 ≤ capChunk 0 259 323 ∧ capChunk 0 259 323 ≤ 10025430/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_0_5 : 0 ≤ capChunk 0 323 387 ∧ capChunk 0 323 387 ≤ 10016563/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_0_6 : 0 ≤ capChunk 0 387 451 ∧ capChunk 0 387 451 ≤ 10014160/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_0_7 : 0 ≤ capChunk 0 451 515 ∧ capChunk 0 451 515 ≤ 10010445/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_0_8 : 0 ≤ capChunk 0 515 579 ∧ capChunk 0 515 579 ≤ 10007623/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_0_9 : 0 ≤ capChunk 0 579 643 ∧ capChunk 0 579 643 ≤ 10007253/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_0_10 : 0 ≤ capChunk 0 643 707 ∧ capChunk 0 643 707 ≤ 10006302/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_0_11 : 0 ≤ capChunk 0 707 771 ∧ capChunk 0 707 771 ≤ 10005402/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_0_12 : 0 ≤ capChunk 0 771 835 ∧ capChunk 0 771 835 ≤ 10004251/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_0_13 : 0 ≤ capChunk 0 835 899 ∧ capChunk 0 835 899 ≤ 10003821/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_0_14 : 0 ≤ capChunk 0 899 963 ∧ capChunk 0 899 963 ≤ 10003051/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_0_15 : 0 ≤ capChunk 0 963 1025 ∧ capChunk 0 963 1025 ≤ 10003451/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem product_bound_0 : productCap 0 ≤ 49/2 := by
  obtain ⟨bp, bu⟩ := base_bound
  obtain ⟨p0,u0⟩ := chunk_0_0
  obtain ⟨p1,u1⟩ := chunk_0_1
  obtain ⟨p2,u2⟩ := chunk_0_2
  obtain ⟨p3,u3⟩ := chunk_0_3
  obtain ⟨p4,u4⟩ := chunk_0_4
  obtain ⟨p5,u5⟩ := chunk_0_5
  obtain ⟨p6,u6⟩ := chunk_0_6
  obtain ⟨p7,u7⟩ := chunk_0_7
  obtain ⟨p8,u8⟩ := chunk_0_8
  obtain ⟨p9,u9⟩ := chunk_0_9
  obtain ⟨p10,u10⟩ := chunk_0_10
  obtain ⟨p11,u11⟩ := chunk_0_11
  obtain ⟨p12,u12⟩ := chunk_0_12
  obtain ⟨p13,u13⟩ := chunk_0_13
  obtain ⟨p14,u14⟩ := chunk_0_14
  obtain ⟨p15,u15⟩ := chunk_0_15
  unfold productCap
  rw [product_eq_chunks,
    ← capChunk_join 0 (by decide : 3 ≤ 963) (by decide : 963 ≤ 1025),
    ← capChunk_join 0 (by decide : 3 ≤ 899) (by decide : 899 ≤ 963),
    ← capChunk_join 0 (by decide : 3 ≤ 835) (by decide : 835 ≤ 899),
    ← capChunk_join 0 (by decide : 3 ≤ 771) (by decide : 771 ≤ 835),
    ← capChunk_join 0 (by decide : 3 ≤ 707) (by decide : 707 ≤ 771),
    ← capChunk_join 0 (by decide : 3 ≤ 643) (by decide : 643 ≤ 707),
    ← capChunk_join 0 (by decide : 3 ≤ 579) (by decide : 579 ≤ 643),
    ← capChunk_join 0 (by decide : 3 ≤ 515) (by decide : 515 ≤ 579),
    ← capChunk_join 0 (by decide : 3 ≤ 451) (by decide : 451 ≤ 515),
    ← capChunk_join 0 (by decide : 3 ≤ 387) (by decide : 387 ≤ 451),
    ← capChunk_join 0 (by decide : 3 ≤ 323) (by decide : 323 ≤ 387),
    ← capChunk_join 0 (by decide : 3 ≤ 259) (by decide : 259 ≤ 323),
    ← capChunk_join 0 (by decide : 3 ≤ 195) (by decide : 195 ≤ 259),
    ← capChunk_join 0 (by decide : 3 ≤ 131) (by decide : 131 ≤ 195),
    ← capChunk_join 0 (by decide : 3 ≤ 67) (by decide : 67 ≤ 131)]
  calc
    _ ≤ (15/14:ℚ)*(16762507/10000000)*(100/131)^0*((128290154/10000000)*(10215854/10000000)*(10076237/10000000)*(10037163/10000000)*(10025430/10000000)*(10016563/10000000)*(10014160/10000000)*(10010445/10000000)*(10007623/10000000)*(10007253/10000000)*(10006302/10000000)*(10005402/10000000)*(10004251/10000000)*(10003821/10000000)*(10003051/10000000)*(10003451/10000000)) := by gcongr
    _ ≤ _ := by norm_num

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_1_0 : 0 ≤ capChunk 1 3 67 ∧ capChunk 1 3 67 ≤ 57936960/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_1_1 : 0 ≤ capChunk 1 67 131 ∧ capChunk 1 67 131 ≤ 10192598/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_1_2 : 0 ≤ capChunk 1 131 195 ∧ capChunk 1 131 195 ≤ 10076237/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_1_3 : 0 ≤ capChunk 1 195 259 ∧ capChunk 1 195 259 ≤ 10037163/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_1_4 : 0 ≤ capChunk 1 259 323 ∧ capChunk 1 259 323 ≤ 10025430/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_1_5 : 0 ≤ capChunk 1 323 387 ∧ capChunk 1 323 387 ≤ 10016563/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_1_6 : 0 ≤ capChunk 1 387 451 ∧ capChunk 1 387 451 ≤ 10014160/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_1_7 : 0 ≤ capChunk 1 451 515 ∧ capChunk 1 451 515 ≤ 10010445/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_1_8 : 0 ≤ capChunk 1 515 579 ∧ capChunk 1 515 579 ≤ 10007623/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_1_9 : 0 ≤ capChunk 1 579 643 ∧ capChunk 1 579 643 ≤ 10007253/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_1_10 : 0 ≤ capChunk 1 643 707 ∧ capChunk 1 643 707 ≤ 10006302/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_1_11 : 0 ≤ capChunk 1 707 771 ∧ capChunk 1 707 771 ≤ 10005402/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_1_12 : 0 ≤ capChunk 1 771 835 ∧ capChunk 1 771 835 ≤ 10004251/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_1_13 : 0 ≤ capChunk 1 835 899 ∧ capChunk 1 835 899 ≤ 10003821/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_1_14 : 0 ≤ capChunk 1 899 963 ∧ capChunk 1 899 963 ≤ 10003051/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_1_15 : 0 ≤ capChunk 1 963 1025 ∧ capChunk 1 963 1025 ≤ 10003451/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem product_bound_1 : productCap 1 ≤ 83/10 := by
  obtain ⟨bp, bu⟩ := base_bound
  obtain ⟨p0,u0⟩ := chunk_1_0
  obtain ⟨p1,u1⟩ := chunk_1_1
  obtain ⟨p2,u2⟩ := chunk_1_2
  obtain ⟨p3,u3⟩ := chunk_1_3
  obtain ⟨p4,u4⟩ := chunk_1_4
  obtain ⟨p5,u5⟩ := chunk_1_5
  obtain ⟨p6,u6⟩ := chunk_1_6
  obtain ⟨p7,u7⟩ := chunk_1_7
  obtain ⟨p8,u8⟩ := chunk_1_8
  obtain ⟨p9,u9⟩ := chunk_1_9
  obtain ⟨p10,u10⟩ := chunk_1_10
  obtain ⟨p11,u11⟩ := chunk_1_11
  obtain ⟨p12,u12⟩ := chunk_1_12
  obtain ⟨p13,u13⟩ := chunk_1_13
  obtain ⟨p14,u14⟩ := chunk_1_14
  obtain ⟨p15,u15⟩ := chunk_1_15
  unfold productCap
  rw [product_eq_chunks,
    ← capChunk_join 1 (by decide : 3 ≤ 963) (by decide : 963 ≤ 1025),
    ← capChunk_join 1 (by decide : 3 ≤ 899) (by decide : 899 ≤ 963),
    ← capChunk_join 1 (by decide : 3 ≤ 835) (by decide : 835 ≤ 899),
    ← capChunk_join 1 (by decide : 3 ≤ 771) (by decide : 771 ≤ 835),
    ← capChunk_join 1 (by decide : 3 ≤ 707) (by decide : 707 ≤ 771),
    ← capChunk_join 1 (by decide : 3 ≤ 643) (by decide : 643 ≤ 707),
    ← capChunk_join 1 (by decide : 3 ≤ 579) (by decide : 579 ≤ 643),
    ← capChunk_join 1 (by decide : 3 ≤ 515) (by decide : 515 ≤ 579),
    ← capChunk_join 1 (by decide : 3 ≤ 451) (by decide : 451 ≤ 515),
    ← capChunk_join 1 (by decide : 3 ≤ 387) (by decide : 387 ≤ 451),
    ← capChunk_join 1 (by decide : 3 ≤ 323) (by decide : 323 ≤ 387),
    ← capChunk_join 1 (by decide : 3 ≤ 259) (by decide : 259 ≤ 323),
    ← capChunk_join 1 (by decide : 3 ≤ 195) (by decide : 195 ≤ 259),
    ← capChunk_join 1 (by decide : 3 ≤ 131) (by decide : 131 ≤ 195),
    ← capChunk_join 1 (by decide : 3 ≤ 67) (by decide : 67 ≤ 131)]
  calc
    _ ≤ (15/14:ℚ)*(16762507/10000000)*(100/131)^1*((57936960/10000000)*(10192598/10000000)*(10076237/10000000)*(10037163/10000000)*(10025430/10000000)*(10016563/10000000)*(10014160/10000000)*(10010445/10000000)*(10007623/10000000)*(10007253/10000000)*(10006302/10000000)*(10005402/10000000)*(10004251/10000000)*(10003821/10000000)*(10003051/10000000)*(10003451/10000000)) := by gcongr
    _ ≤ _ := by norm_num

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_2_0 : 0 ≤ capChunk 2 3 67 ∧ capChunk 2 3 67 ≤ 39625351/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_2_1 : 0 ≤ capChunk 2 67 131 ∧ capChunk 2 67 131 ≤ 10192598/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_2_2 : 0 ≤ capChunk 2 131 195 ∧ capChunk 2 131 195 ≤ 10076237/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_2_3 : 0 ≤ capChunk 2 195 259 ∧ capChunk 2 195 259 ≤ 10037163/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_2_4 : 0 ≤ capChunk 2 259 323 ∧ capChunk 2 259 323 ≤ 10025430/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_2_5 : 0 ≤ capChunk 2 323 387 ∧ capChunk 2 323 387 ≤ 10016563/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_2_6 : 0 ≤ capChunk 2 387 451 ∧ capChunk 2 387 451 ≤ 10014160/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_2_7 : 0 ≤ capChunk 2 451 515 ∧ capChunk 2 451 515 ≤ 10010445/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_2_8 : 0 ≤ capChunk 2 515 579 ∧ capChunk 2 515 579 ≤ 10007623/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_2_9 : 0 ≤ capChunk 2 579 643 ∧ capChunk 2 579 643 ≤ 10007253/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_2_10 : 0 ≤ capChunk 2 643 707 ∧ capChunk 2 643 707 ≤ 10006302/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_2_11 : 0 ≤ capChunk 2 707 771 ∧ capChunk 2 707 771 ≤ 10005402/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_2_12 : 0 ≤ capChunk 2 771 835 ∧ capChunk 2 771 835 ≤ 10004251/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_2_13 : 0 ≤ capChunk 2 835 899 ∧ capChunk 2 835 899 ≤ 10003821/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_2_14 : 0 ≤ capChunk 2 899 963 ∧ capChunk 2 899 963 ≤ 10003051/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem chunk_2_15 : 0 ≤ capChunk 2 963 1025 ∧ capChunk 2 963 1025 ≤ 10003451/10000000 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
private theorem product_bound_2 : productCap 2 ≤ 87/20 := by
  obtain ⟨bp, bu⟩ := base_bound
  obtain ⟨p0,u0⟩ := chunk_2_0
  obtain ⟨p1,u1⟩ := chunk_2_1
  obtain ⟨p2,u2⟩ := chunk_2_2
  obtain ⟨p3,u3⟩ := chunk_2_3
  obtain ⟨p4,u4⟩ := chunk_2_4
  obtain ⟨p5,u5⟩ := chunk_2_5
  obtain ⟨p6,u6⟩ := chunk_2_6
  obtain ⟨p7,u7⟩ := chunk_2_7
  obtain ⟨p8,u8⟩ := chunk_2_8
  obtain ⟨p9,u9⟩ := chunk_2_9
  obtain ⟨p10,u10⟩ := chunk_2_10
  obtain ⟨p11,u11⟩ := chunk_2_11
  obtain ⟨p12,u12⟩ := chunk_2_12
  obtain ⟨p13,u13⟩ := chunk_2_13
  obtain ⟨p14,u14⟩ := chunk_2_14
  obtain ⟨p15,u15⟩ := chunk_2_15
  unfold productCap
  rw [product_eq_chunks,
    ← capChunk_join 2 (by decide : 3 ≤ 963) (by decide : 963 ≤ 1025),
    ← capChunk_join 2 (by decide : 3 ≤ 899) (by decide : 899 ≤ 963),
    ← capChunk_join 2 (by decide : 3 ≤ 835) (by decide : 835 ≤ 899),
    ← capChunk_join 2 (by decide : 3 ≤ 771) (by decide : 771 ≤ 835),
    ← capChunk_join 2 (by decide : 3 ≤ 707) (by decide : 707 ≤ 771),
    ← capChunk_join 2 (by decide : 3 ≤ 643) (by decide : 643 ≤ 707),
    ← capChunk_join 2 (by decide : 3 ≤ 579) (by decide : 579 ≤ 643),
    ← capChunk_join 2 (by decide : 3 ≤ 515) (by decide : 515 ≤ 579),
    ← capChunk_join 2 (by decide : 3 ≤ 451) (by decide : 451 ≤ 515),
    ← capChunk_join 2 (by decide : 3 ≤ 387) (by decide : 387 ≤ 451),
    ← capChunk_join 2 (by decide : 3 ≤ 323) (by decide : 323 ≤ 387),
    ← capChunk_join 2 (by decide : 3 ≤ 259) (by decide : 259 ≤ 323),
    ← capChunk_join 2 (by decide : 3 ≤ 195) (by decide : 195 ≤ 259),
    ← capChunk_join 2 (by decide : 3 ≤ 131) (by decide : 131 ≤ 195),
    ← capChunk_join 2 (by decide : 3 ≤ 67) (by decide : 67 ≤ 131)]
  calc
    _ ≤ (15/14:ℚ)*(16762507/10000000)*(100/131)^2*((39625351/10000000)*(10192598/10000000)*(10076237/10000000)*(10037163/10000000)*(10025430/10000000)*(10016563/10000000)*(10014160/10000000)*(10010445/10000000)*(10007623/10000000)*(10007253/10000000)*(10006302/10000000)*(10005402/10000000)*(10004251/10000000)*(10003821/10000000)*(10003051/10000000)*(10003451/10000000)) := by gcongr
    _ ≤ _ := by norm_num

theorem caps_checked : productCap 0 ≤ 49/2 ∧ productCap 1 ≤ 83/10 ∧ productCap 2 ≤ 87/20 :=
  ⟨product_bound_0, product_bound_1, product_bound_2⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem roots_checked (p : ℕ) (hp : 2 ≤ p) (hm : p ≤ 1024) :
    1 < root2 p ∧ root2 p ^ 2 ≤ p ∧ 0 < root38 p ∧ root38 p ^ 38 ≤ p := by
  have table : ∀ j : Fin 1023,
      let k := j.val + 2
      1 < root2 k ∧ root2 k ^ 2 ≤ k ∧ 0 < root38 k ∧ root38 k ^ 38 ≤ k := by
    decide +kernel
  simpa [Nat.sub_add_cancel hp] using table ⟨p-2,by omega⟩
theorem three_moments {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 100/131)
    (h0 : v ≤ 49/2) (h1 : v*u ≤ 83/10) (h2 : v*u^2 ≤ 87/20) :
    v < 38*(1-u) := by
  by_contra! h
  by_cases a : u ≤ 7/20
  · linarith
  by_cases b : u ≤ 3/5
  · have e := mul_le_mul_of_nonneg_right h hu
    nlinarith [mul_nonneg (show 0 ≤ u-7/20 by linarith) (show 0 ≤ 3/5-u by linarith)]
  by_cases c : u ≤ 7/10
  · have e := mul_le_mul_of_nonneg_right h (sq_nonneg u)
    have hsq : (3/5:ℝ)^2 ≤ u^2 := by nlinarith [sq_nonneg (u-3/5)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (show 0 ≤ 1-u by linarith),
      mul_nonneg (show 0 ≤ u-3/5 by linarith) (show 0 ≤ 7/10-u by linarith),
      mul_nonneg (show 0 ≤ u^2-(3/5)^2 by linarith) (show 0 ≤ 7/10-u by linarith)]
  · have e := mul_le_mul_of_nonneg_right h (sq_nonneg u)
    have hsq : (7/10:ℝ)^2 ≤ u^2 := by nlinarith [sq_nonneg (u-7/10)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (show 0 ≤ 1-u by linarith)]
end GoldbachMomentProducts
end

section
namespace GoldbachEulerProduct
open ArithmeticFunction GoldbachEulerKernel Finset Filter
noncomputable def coeff (n p : ℕ) : ℝ := if p ∣ n then 1 else -1/((p:ℝ)-1)
noncomputable def moment (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => |kernel n d| * Real.sqrt d, by simp⟩
@[simp] theorem moment_apply (n d : ℕ) : moment n d = |kernel n d| * Real.sqrt d := rfl
theorem moment_mult (n : ℕ) : (moment n).IsMultiplicative := by
  constructor
  · simp [(kernel_multiplicative n).map_one]
  intro a b hab
  simp only [moment_apply, (kernel_multiplicative n).map_mul_of_coprime hab,
    abs_mul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  ring
theorem kernel_power (n p k : ℕ) (hp : p.Prime) :
    kernel n (p^(k+1)) = coeff n p * ((p:ℝ)⁻¹)^(k+1) := by
  rw [kernel_prime_pow n p k hp, coeff, inv_pow]
  split_ifs <;> simp [div_eq_mul_inv, mul_inv_rev]
namespace GoldbachBundlePrivate12
private theorem sqrt_power (x : ℝ) (hx : 0 ≤ x) (k : ℕ) :
    Real.sqrt (x^k) = (Real.sqrt x)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,Real.sqrt_mul (pow_nonneg hx _),ih,pow_succ]
end GoldbachBundlePrivate12
open GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
private theorem moment_power (n p k : ℕ) (hp : p.Prime) :
    moment n (p^(k+1)) = |coeff n p| * ((Real.sqrt p)⁻¹)^(k+1) := by
  rw [moment_apply, kernel_power n p k hp, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((p:ℝ)⁻¹)^(k+1)),
    Nat.cast_pow, sqrt_power _ (Nat.cast_nonneg p), mul_assoc, ← mul_pow]
  rw [mul_comm (p:ℝ)⁻¹, ← div_eq_mul_inv, Real.sqrt_div_self]
end GoldbachBundlePrivate12
theorem geometricFactor (f : ℕ → ℝ) (z c : ℝ) (hz : 1 < z)
    (h1 : f 0 = 1) (hpow : ∀ k, f (k+1) = c*(z⁻¹)^(k+1)) :
    HasSum f (1+c/(z-1)) := by
  have hz0 := zero_lt_one.trans hz
  have hinv : z⁻¹ < 1 := (inv_lt_one₀ hz0).mpr hz
  have hgeom := (hasSum_geometric_of_lt_one (inv_nonneg.mpr hz0.le) hinv).mul_left (c*z⁻¹)
  apply (hasSum_nat_add_iff' 1).mp
  simp only [sum_range_one, h1]
  have funEq : (fun k => f (k+1)) = fun i => c*z⁻¹*z⁻¹^i := by
    funext k
    rw [hpow,pow_succ]
    ring
  rw [funEq]
  have valEq : 1+c/(z-1)-1 = c*z⁻¹*(1-z⁻¹)⁻¹ := by
    field_simp [hz0.ne',sub_ne_zero.mpr hz.ne',ne_of_gt (sub_pos.mpr hinv)]
    ring
  rwa [valEq]
theorem local_mass (n p : ℕ) (hp : p.Prime) :
    HasSum (fun e : ℕ => kernel n (p^e)) (1 + coeff n p / ((p:ℝ)-1)) :=
  geometricFactor _ _ _ (by exact_mod_cast hp.one_lt)
    (by simp [(kernel_multiplicative n).map_one]) (kernel_power n p · hp)
noncomputable def excess (n p : ℕ) : ℝ := |coeff n p| / (Real.sqrt p - 1)
theorem local_moment (n p : ℕ) (hp : p.Prime) :
    HasSum (fun e : ℕ => moment n (p^e)) (1 + excess n p) :=
  geometricFactor _ _ _ (by have hs := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) (by exact_mod_cast hp.one_lt : (1:ℝ)<p); simpa using hs)
    (by simp [(kernel_multiplicative n).map_one]) (moment_power n p · hp)
theorem summable_excess (n : ℕ) (hn : n ≠ 0) : Summable (excess n) := by
  have hs := (Real.summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ) < -1)).mul_left 4
  apply hs.of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop (max (n+1) 4)] with p hp
  have hpn : n < p := by omega
  have h4 : (4:ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p by omega)
  have h0 : (0:ℝ) < p := by linarith
  have h1 : (0:ℝ) < (p:ℝ)-1 := by linarith
  have hdiv : ¬ p ∣ n := fun h => (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h).not_gt hpn
  have hs2 : 2 ≤ Real.sqrt (p:ℝ) := (Real.le_sqrt (by norm_num) h0.le).mpr (by nlinarith)
  have powEq : (p:ℝ) ^ (-(3/2:ℝ)) = 1 / ((p:ℝ)*Real.sqrt p) := by
    rw [Real.rpow_neg h0.le, ← one_div,Real.sqrt_eq_rpow,
      show (3/2:ℝ) = 1+(1/2:ℝ) by norm_num,Real.rpow_add h0,Real.rpow_one]
  simp only [Real.norm_eq_abs, excess, coeff, if_neg hdiv, abs_div, abs_neg, abs_one,
    abs_of_pos h1, abs_of_nonneg (by linarith : 0 ≤ Real.sqrt (p:ℝ)-1), powEq]
  have hs1 : 0 < Real.sqrt (p:ℝ)-1 := by linarith
  rw [div_div]
  field_simp [h1.ne',hs1.ne',h0.ne',(Real.sqrt_pos.2 h0).ne']
  nlinarith [mul_nonneg (show 0 ≤ (p:ℝ)-2 by linarith) (show 0 ≤ Real.sqrt (p:ℝ)-2 by linarith)]
theorem summable_moment (n : ℕ) (hn : n ≠ 0) : Summable (moment n) := by
  let g := moment n
  have hg (d : ℕ) : 0 ≤ g d := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hpNonneg {p : ℕ} (hp : p.Prime) : 0 ≤ excess n p :=
    div_nonneg (abs_nonneg _) (sub_nonneg.mpr (Real.one_le_sqrt.mpr (by exact_mod_cast hp.one_le)))
  have normg (d : ℕ) : ‖g d‖ = g d := by rw [Real.norm_eq_abs,abs_of_nonneg (hg _)]
  have hpSum {p : ℕ} (hp : p.Prime) : Summable (fun e : ℕ => ‖g (p^e)‖) := by
    simp_rw [normg]; exact (local_moment n p hp).summable
  let ex : ℕ → ℝ := fun p => if p.Prime then excess n p else 0
  have ex0 (p) : 0 ≤ ex p := by dsimp [ex]; split_ifs with hp; exacts [hpNonneg hp,le_rfl]
  have exsum : Summable ex := by
    have hs := (summable_excess n hn).norm
    apply Summable.of_nonneg_of_le ex0 _ hs
    intro p; rw [Real.norm_eq_abs]
    dsimp [ex]; split_ifs <;> first | exact le_abs_self _ | exact abs_nonneg _
  apply summable_of_sum_range_le hg (c := Real.exp (∑' p, ex p))
  intro N
  have smooth := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (moment_mult n).map_one (moment_mult n).map_mul_of_coprime hpSum N).2
  have hind := hasSum_subtype_iff_indicator.mp smooth
  calc
    (∑ i ∈ range N, g i) = ∑ i ∈ range N, N.smoothNumbers.indicator g i := by
      apply sum_congr rfl
      intro i hi
      by_cases hi0 : i = 0
      · subst i; simp [Set.indicator,g]
      · rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero hi0) (mem_range.mp hi))]
    _ ≤ ∑' i, N.smoothNumbers.indicator g i := hind.summable.sum_le_tsum _
      (fun _ _ => Set.indicator_nonneg (fun i _ => hg i) _)
    _ = _ := hind.tsum_eq
    _ = ∏ p ∈ N.primesBelow, (1 + ex p) := by
      refine prod_congr rfl fun p hp => ?_
      have hpp := Nat.prime_of_mem_primesBelow hp
      simpa [g,ex,hpp] using (local_moment n p hpp).tsum_eq
    _ ≤ Real.exp (∑ p ∈ N.primesBelow, ex p) := Real.prod_one_add_le_exp_sum _ ex0
    _ ≤ _ := Real.exp_le_exp.mpr (exsum.sum_le_tsum _ (fun p _ => ex0 p))
theorem summable_shifted_moment (n : ℕ) (hn : n ≠ 0) :
    Summable (fun k : ℕ => |kernel n (k+1)| * Real.sqrt ((k:ℝ)+1)) := by
  simpa [moment_apply] using (summable_nat_add_iff 1).mpr (summable_moment n hn)
theorem summable_abs_kernel (n : ℕ) (hn : n ≠ 0) : Summable (fun d => |kernel n d|) := by
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ (summable_moment n hn)
  intro d
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_sqrt.mpr
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd))
noncomputable def massFactor (n p : ℕ) : ℝ :=
  if p ∣ n then (p:ℝ)/(p-1) else 1-1/((p:ℝ)-1)^2
theorem mass_eq (n p : ℕ) (hp : p.Prime) :
    1+coeff n p/((p:ℝ)-1) = massFactor n p := by
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  unfold coeff massFactor
  split_ifs <;> field_simp [sub_ne_zero.mpr h.ne'] <;> ring
theorem mass_hasProd (n : ℕ) (hn : n ≠ 0) :
    HasProd (fun p : Nat.Primes => massFactor n p) (∑' k : ℕ, kernel n (k+1)) := by
  have hs : Summable (fun d => ‖kernel n d‖) := by simpa [Real.norm_eq_abs] using summable_abs_kernel n hn
  have ht := (kernel_multiplicative n).eulerProduct_hasProd hs
  have hu := hs.of_norm.tsum_eq_zero_add
  simp only [ArithmeticFunction.map_zero,zero_add] at hu
  rw [← hu]
  have eqfun : (fun p : Nat.Primes => ∑' e : ℕ, kernel n ((p:ℕ)^e)) = fun p : Nat.Primes => massFactor n p :=
    funext fun p : Nat.Primes => (local_mass n p p.2).tsum_eq.trans (mass_eq n p p.2)
  rwa [eqfun] at ht
noncomputable def momentFactor (n p : ℕ) : ℝ :=
  if p ∣ n then Real.sqrt p / (Real.sqrt p-1)
  else 1+1/(((p:ℝ)-1)*(Real.sqrt p-1))
theorem moment_eq (n p : ℕ) (hp : p.Prime) :
    1+excess n p = momentFactor n p := by
  have hpR : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hs : 1 < Real.sqrt p := by simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hpR
  unfold momentFactor excess coeff
  split_ifs <;> simp only [abs_one,abs_div,abs_neg,abs_of_pos (sub_pos.mpr hpR)]
    <;> field_simp [sub_ne_zero.mpr hs.ne',sub_ne_zero.mpr hpR.ne']
  ring
theorem moment_hasProd (n : ℕ) (hn : n ≠ 0) :
    HasProd (fun p : Nat.Primes => momentFactor n p)
      (∑' k : ℕ, |kernel n (k+1)| * Real.sqrt ((k:ℝ)+1)) := by
  have hs := summable_moment n hn
  have ht := (moment_mult n).eulerProduct_hasProd hs.norm
  have hu := hs.tsum_eq_zero_add
  simp only [moment_apply, ArithmeticFunction.map_zero, zero_add,
    Nat.cast_add, Nat.cast_one] at hu
  rw [← hu]
  have eqfun : (fun p : Nat.Primes => ∑' e : ℕ, moment n ((p:ℕ)^e)) = fun p : Nat.Primes => momentFactor n p :=
    funext fun p : Nat.Primes => (local_moment n p p.2).tsum_eq.trans (moment_eq n p p.2)
  rwa [eqfun] at ht
end GoldbachEulerProduct
end

section
namespace GoldbachConvolution
open Finset ArithmeticFunction
noncomputable def A (u : ArithmeticFunction ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ Ioc 0 ⌊x⌋₊, u j
noncomputable def B (u : ArithmeticFunction ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ Ioc 0 ⌊x⌋₊, u j * Real.log (x / j)
noncomputable def weighted (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun m => f m * Real.log m, by simp⟩
@[simp] theorem weighted_apply (f : ArithmeticFunction ℝ) (m : ℕ) :
    weighted f m = f m * Real.log m := rfl
theorem weighted_convolution (f g : ArithmeticFunction ℝ) :
    weighted (f*g) = weighted f * g + f * weighted g := by
  ext n
  simp only [weighted_apply, ArithmeticFunction.add_apply, ArithmeticFunction.mul_apply,
    sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun ⟨x,y⟩ hp => ?_
  have hxy := Nat.mem_divisorsAntidiagonal.mp hp
  change x*y = n ∧ n ≠ 0 at hxy
  have hx : x ≠ 0 := by rintro rfl; apply hxy.2; simpa using hxy.1.symm
  have hy : y ≠ 0 := by rintro rfl; apply hxy.2; simpa using hxy.1.symm
  rw [← hxy.1, Nat.cast_mul, Real.log_mul (by exact_mod_cast hx) (by exact_mod_cast hy)]
  ring
theorem finite_convolution (u h : ArithmeticFunction ℝ) (D : ℕ) :
    -(∑ d ∈ Ioc 0 D, (u*h) d * Real.log d) =
      ∑ r ∈ Ioc 0 D, h r * (B u ((D:ℝ)/r) - Real.log D * A u ((D:ℝ)/r)) := by
  have fold : (∑ d ∈ Ioc 0 D, (u*h) d * Real.log d) =
      ∑ d ∈ Ioc 0 D, weighted (h*u) d := by rw [mul_comm h u]; rfl
  rw [fold, weighted_convolution]
  simp only [ArithmeticFunction.add_apply, sum_add_distrib, ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  rw [← sum_add_distrib, ← sum_neg_distrib]
  apply sum_congr rfl
  intro r hr
  obtain ⟨hrpos,hrle⟩ := mem_Ioc.mp hr
  have hrR : (r:ℝ) ≠ 0 := by positivity
  have hDR : (D:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hrpos.trans_le hrle))
  simp only [weighted_apply, B, A, Nat.floor_div_eq_div, mul_sum]
  rw [← sum_add_distrib, ← sum_neg_distrib, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hjR : (j:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (mem_Ioc.mp hj).1)
  rw [Real.log_div (div_ne_zero hDR hrR) hjR, Real.log_div hDR hrR]
  ring
theorem tsum_convolution (u h : ArithmeticFunction ℝ) (D : ℕ) :
    -(∑ d ∈ Ioc 0 D, (u*h) d * Real.log d) =
      ∑' k : ℕ, h (k+1) * (B u ((D:ℝ)/((k:ℝ)+1)) -
        Real.log D * A u ((D:ℝ)/((k:ℝ)+1))) := by
  rw [finite_convolution, tsum_eq_sum (s := range D)]
  · have interval : Ioc 0 D = Ico 1 (D+1) := by ext t; simp; omega
    rw [interval, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, Nat.add_comm 1, Nat.cast_add, Nat.cast_one]
  · intro k hk
    have hlt : D < k+1 := by simp at hk; omega
    have hfloor : ⌊(D:ℝ) / ((k:ℝ)+1)⌋₊ = 0 := by
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.floor_div_eq_div]
      exact Nat.div_eq_of_lt hlt
    simp [B,A,hfloor]
theorem filtered_mainTerm (n D : ℕ) (u h : ArithmeticFunction ℝ)
    (hfactor : ∀ d, (u*h) d =
      if d.Coprime n then (moebius d : ℝ)/(Nat.totient d : ℝ) else 0) :
    -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
      (moebius d : ℝ)*Real.log d/(Nat.totient d : ℝ)) =
      ∑' k : ℕ, h (k+1) * (B u ((D:ℝ)/((k:ℝ)+1)) -
        Real.log D * A u ((D:ℝ)/((k:ℝ)+1))) := by
  rw [← tsum_convolution, sum_filter]
  congr 1
  have interval : Icc 1 D = Ioc 0 D := by ext d; simp; omega
  rw [interval]
  refine sum_congr rfl fun d _ => ?_
  rw [hfactor]
  split <;> ring
open GoldbachEulerKernel
theorem mainTerm_eq_tsum (n D : ℕ) :
    -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
      (moebius d : ℝ)*Real.log d/(Nat.totient d : ℝ)) =
      ∑' k : ℕ, kernel n (k+1) * (B mobiusOverId ((D:ℝ)/((k:ℝ)+1)) -
        Real.log D * A mobiusOverId ((D:ℝ)/((k:ℝ)+1))) := by
  apply filtered_mainTerm
  intro d
  rw [factorization, target_apply]
theorem mainTerm_gt_one {n D : ℕ} {C : ℝ} (hD : 1 ≤ D)
    (hH : 1 < ∑' k : ℕ, kernel n (k+1))
    (hA : ∀ y : ℝ, 0 < y → y ≤ D → Real.sqrt y * |A mobiusOverId y| ≤ Real.sqrt 2)
    (hB : ∀ y : ℝ, 0 < y → y ≤ D → Real.sqrt y * |B mobiusOverId y - 1| ≤ C)
    (hs : Summable (fun k : ℕ => |kernel n (k+1)| * Real.sqrt ((k:ℝ)+1)))
    (hmoment : (∑' k : ℕ, |kernel n (k+1)| * Real.sqrt ((k:ℝ)+1)) ≤
      ((∑' k : ℕ, kernel n (k+1))-1)*38*((D:ℝ)+1)^(4/57:ℝ))
    (hscalar : 38*((D:ℝ)+1)^(4/57:ℝ)*(C+Real.sqrt 2*Real.log D)<Real.sqrt D) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
      (moebius d : ℝ)*Real.log d/(Nat.totient d : ℝ)) := by
  apply GoldbachMomentBridge.mainTerm_of_convolution (by exact_mod_cast hD) hH
      (A mobiusOverId) (B mobiusOverId) (fun k => kernel n (k+1)) hA hB hs rfl
      (mainTerm_eq_tsum n D) hmoment hscalar
end GoldbachConvolution
end

section
namespace GoldbachMiddle
open Finset ArithmeticFunction GoldbachCutoff
noncomputable def mainTerm (n : ℕ) : ℝ :=
  -(∑ d ∈ (Icc 1 (cutoff n)).filter (fun d => d.Coprime n),
    (moebius d : ℝ)*Real.log d/(Nat.totient d : ℝ))
end GoldbachMiddle
end

section
namespace GoldbachMomentProducts
open Finset
noncomputable def a (p : ℕ) : ℝ :=
  (1 + 1/(((p:ℝ)-1)*(Real.sqrt p-1))) / (1-1/((p:ℝ)-1)^2)
noncomputable def b (p : ℕ) : ℝ :=
  (1+1/Real.sqrt p)/(p:ℝ)^(1/38:ℝ)
theorem prime_bounds (p : ℕ) (hp : 2 ≤ p) (hm : p ≤ 1024) :
    b p ≤ (present p : ℝ) ∧ (2 < p → a p ≤ (absent p : ℝ)) := by
  obtain ⟨rlo,rs,ulo,us⟩ := roots_checked p hp hm
  have hr : (1:ℝ) < (root2 p : ℝ) := by exact_mod_cast rlo
  have hr2 : (root2 p : ℝ)^2 ≤ p := by exact_mod_cast rs
  have hu : (0:ℝ) < (root38 p : ℝ) := by exact_mod_cast ulo
  have hu38 : (root38 p : ℝ)^38 ≤ p := by exact_mod_cast us
  have sqrt_le := (Real.le_sqrt (by linarith : 0 ≤ (root2 p : ℝ)) (by positivity : (0:ℝ) ≤ p)).2 hr2
  have rpow_le : (root38 p : ℝ) ≤ (p:ℝ)^(1/38:ℝ) := by
    calc
      _ = ((root38 p : ℝ)^38)^(1/38:ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hu.le 38) hu38 (by norm_num)
  constructor
  · unfold b present
    push_cast
    apply div_le_div₀ (by positivity) _ hu rpow_le
    exact add_le_add_right (one_div_le_one_div_of_le (by linarith) sqrt_le) _
  · intro hp3
    have hpr : (2:ℝ) < p := by exact_mod_cast hp3
    have hden : 0 < 1 - 1/((p:ℝ)-1)^2 := by
      have hsq : (1:ℝ) < ((p:ℝ)-1)^2 := by nlinarith [sq_nonneg ((p:ℝ)-2)]
      exact sub_pos.mpr ((div_lt_one (by linarith)).2 hsq)
    unfold a absent
    push_cast
    apply div_le_div_of_nonneg_right _ hden.le
    apply add_le_add_right
    apply one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith))
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
noncomputable def selected (n p : ℕ) : ℝ := if p ∣ n then b p else a p
def massFactor (n p : ℕ) : ℚ := if p ∣ n then ratio p else 1
namespace GoldbachBundlePrivate15
private theorem term_bound (n p t : ℕ) (hp : p ∈ oddPrimes) :
    0 ≤ selected n p * (massFactor n p : ℝ)^t ∧
      selected n p * (massFactor n p : ℝ)^t ≤ (cap p t : ℝ) := by
  have hp' := mem_Icc.mp (mem_filter.mp hp).1
  have hpr : (2:ℝ) < p := by exact_mod_cast (show 2 < p by omega)
  obtain ⟨hb,ha'⟩ := prime_bounds p (by omega) hp'.2
  have ha := ha' (by omega)
  have ht : max (absent p) (present p * ratio p^t) ≤ cap p t := by
    apply (le_div_iff₀ (by norm_num [scale])).mpr
    exact Int.le_ceil _
  have rat : 0 ≤ ratio p := by
    unfold ratio
    have hpq : (2:ℚ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
    exact div_nonneg (by linarith) (by linarith)
  have hmx : selected n p * (massFactor n p : ℝ)^t ≤
      (max (absent p) (present p * ratio p^t) : ℚ) := by
    unfold selected massFactor
    split_ifs with hd
    · have h := mul_le_mul_of_nonneg_right hb (pow_nonneg (show (0:ℝ) ≤ (ratio p : ℝ) by exact_mod_cast rat) t)
      push_cast
      exact h.trans (le_max_right _ _)
    · push_cast
      simpa using ha.trans (le_max_left _ ((present p:ℝ)*(ratio p:ℝ)^t))
  refine ⟨?_, hmx.trans (by exact_mod_cast ht)⟩
  have hq : 1 < Real.sqrt p := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  unfold selected massFactor
  split_ifs
  · unfold b
    have r : (0:ℝ) ≤ (ratio p : ℝ) := by exact_mod_cast rat
    positivity
  · simp only [Rat.cast_one, one_pow, mul_one]
    unfold a
    have den : 0 < 1 - 1/((p:ℝ)-1)^2 := by
      have hsq : (1:ℝ) < ((p:ℝ)-1)^2 := by nlinarith [sq_nonneg ((p:ℝ)-2)]
      exact sub_pos.mpr ((div_lt_one (by linarith)).2 hsq)
    apply div_nonneg _ den.le
    have hpos := mul_pos (show (0:ℝ)<p-1 by linarith) (show 0<Real.sqrt p-1 by linarith)
    positivity
end GoldbachBundlePrivate15
open GoldbachBundlePrivate15
theorem product_bound (n t : ℕ) :
    (15/14:ℝ) * b 2 * (100/131:ℝ)^t *
      ∏ p ∈ oddPrimes, (selected n p * (massFactor n p : ℝ)^t) ≤ (productCap t : ℝ) := by
  have hb := (prime_bounds 2 (by decide) (by decide)).1
  have bp : 0 ≤ b 2 := by unfold b; positivity
  have hh := Finset.prod_le_prod (fun p hp => (term_bound n p t hp).1)
    (fun p hp => (term_bound n p t hp).2)
  unfold productCap
  push_cast
  have hpos := Finset.prod_nonneg (fun p hp => (term_bound n p t hp).1)
  have pp := bp.trans hb
  gcongr
noncomputable def U (n : ℕ) : ℝ := (100/131) * ∏ p ∈ oddPrimes, (massFactor n p : ℝ)
noncomputable def V (n : ℕ) : ℝ := (15/14) * b 2 * ∏ p ∈ oddPrimes, selected n p
namespace GoldbachBundlePrivate15
private theorem mass_bounds (n p : ℕ) (hp : p ∈ oddPrimes) :
    0 ≤ (massFactor n p : ℝ) ∧ (massFactor n p : ℝ) ≤ 1 := by
  have h := (mem_Icc.mp (mem_filter.mp hp).1).1
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast h
  unfold massFactor ratio
  split_ifs
  · push_cast
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  · norm_num
end GoldbachBundlePrivate15
theorem mixed_bounds (n t : ℕ) : V n * U n ^ t ≤ productCap t := by
  simpa only [V, U, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow, mul_assoc,
    mul_left_comm, mul_comm] using product_bound n t
theorem normalized_margin (n : ℕ) : V n < 38 * (1-U n) := by
  have u0 : (0:ℝ) ≤ U n := by
    apply mul_nonneg (by norm_num : (0:ℝ) ≤ 100/131)
    exact prod_nonneg (fun p hp => (mass_bounds n p hp).1)
  have u1 : U n ≤ 100/131 := by
    have h := Finset.prod_le_prod (fun p hp => (mass_bounds n p hp).1)
      (fun p hp => (mass_bounds n p hp).2)
    simpa [U] using mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 100/131)
  obtain ⟨a0,a1,a2⟩ := caps_checked
  apply three_moments u0 u1
  · have h : (productCap 0 : ℝ) ≤ 49/2 := by simpa using (Rat.cast_le (K := ℝ)).mpr a0
    simpa using (mixed_bounds n 0).trans h
  · have h : (productCap 1 : ℝ) ≤ 83/10 := by simpa using (Rat.cast_le (K := ℝ)).mpr a1
    simpa using (mixed_bounds n 1).trans h
  · have h : (productCap 2 : ℝ) ≤ 87/20 := by simpa using (Rat.cast_le (K := ℝ)).mpr a2
    exact (mixed_bounds n 2).trans h
end GoldbachMomentProducts
end

section
namespace GoldbachAlternatingCancellation
open ArithmeticFunction Finset GoldbachEulerKernel GoldbachConvolution GoldbachAlternatingHarmonic
namespace GoldbachBundlePrivate16
private def spike : ArithmeticFunction ℝ :=
  ⟨fun d => (if d=1 then 1 else 0) - (if d=2 then 2 else 0),by norm_num⟩
end GoldbachBundlePrivate16
open GoldbachBundlePrivate16
namespace GoldbachBundlePrivate16
private theorem spike_apply (d : ℕ) : spike d = (if d=1 then 1 else 0) - (if d=2 then 2 else 0) := rfl
end GoldbachBundlePrivate16
noncomputable def alternating : ArithmeticFunction ℝ := twist ((zeta : ArithmeticFunction ℝ)*spike)
theorem alternating_apply (n : ℕ) (hn : 0<n) :
    alternating n = (-1:ℝ)^(n-1)/(n:ℝ) := by
  change ((zeta : ArithmeticFunction ℝ)*spike) n / (n:ℝ) = _
  rw [coe_zeta_mul_apply]
  simp only [spike_apply,sum_sub_distrib,Finset.sum_ite_eq',Nat.mem_divisors,one_dvd]
  congr 1
  by_cases he : 2 ∣ n
  · have odd : Odd (n-1) := by obtain ⟨j,h⟩ := he; exact ⟨j-1,by omega⟩
    norm_num [he,odd.neg_one_pow,hn.ne']
  · have even : Even (n-1) := by
      use (n-1)/2
      omega
    simp [he,even.neg_one_pow,hn.ne']
theorem A_alternating (x : ℝ) : A alternating x = S x := by
  unfold A S
  rw [show Ioc 0 ⌊x⌋₊ = Ico 1 (⌊x⌋₊+1) by ext; simp;omega,sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, Nat.add_comm 1]
  apply sum_congr rfl
  intro k _
  rw [alternating_apply _ (by omega)]
  simp
theorem alternating_mul : alternating * mobiusOverId = twist spike := by
  rw [mul_comm,alternating,mobiusOverId,←twist_mul,←mul_assoc,coe_moebius_mul_coe_zeta,one_mul]
theorem B_mul (f g : ArithmeticFunction ℝ) {x : ℝ} (hx : 0 < x) :
    B (g*f) x = ∑ k ∈ Ioc 0 ⌊x⌋₊, g k * B f (x/k) := by
  have H : B (g*f) x = Real.log x * ∑ d ∈ Ioc 0 ⌊x⌋₊, (g*f) d -
      ∑ d ∈ Ioc 0 ⌊x⌋₊, weighted (g*f) d := by
    rw [B,mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun d hd => ?_
    rw [Real.log_div hx.ne' (by exact_mod_cast (Nat.ne_of_gt (mem_Ioc.mp hd).1)),weighted_apply]
    ring
  rw [H,weighted_convolution]
  simp only [ArithmeticFunction.add_apply,sum_add_distrib,sum_Ioc_mul_eq_sum_sum]
  rw [mul_sum,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  have hr : (k:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (mem_Ioc.mp hk).1)
  simp only [B,Nat.floor_div_natCast,weighted_apply,mul_sum,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (mem_Ioc.mp hd).1)
  rw [Real.log_div (div_ne_zero hx.ne' hr) hdR,Real.log_div hx.ne' hr]
  ring
theorem alternating_B_function {x : ℝ} (hx : 2≤x) :
    ∑ k ∈ Ioc 0 ⌊x⌋₊, alternating k * B mobiusOverId (x/k) = Real.log 2 := by
  rw [←B_mul _ _ (by linarith),alternating_mul,B]
  have hf : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have one : 1 ∈ Ioc 0 ⌊x⌋₊ := mem_Ioc.mpr ⟨by decide,by omega⟩
  have two : 2 ∈ Ioc 0 ⌊x⌋₊ := mem_Ioc.mpr ⟨by decide,hf⟩
  have e (d : ℕ) : twist spike d * Real.log (x/d) =
      (if d=1 then Real.log x else 0) - (if d=2 then Real.log (x/2) else 0) := by
    change spike d/d * _ = _
    rw [spike_apply]
    by_cases u : d=1 <;> by_cases v : d=2 <;> simp_all
  simp only [e,sum_sub_distrib,sum_ite_eq',one,two,if_true]
  rw [Real.log_div (by linarith) (by norm_num)]
  ring
theorem alternating_B {x : ℝ} (hx : 2≤x) :
    ∑ k ∈ Ioc 0 ⌊x⌋₊, ((-1:ℝ)^(k-1)/(k:ℝ)) * B mobiusOverId (x/k) = Real.log 2 := by
  rw [← alternating_B_function hx]
  exact sum_congr rfl fun k hk => by rw [alternating_apply k (mem_Ioc.mp hk).1]
end GoldbachAlternatingCancellation
end

section
namespace GoldbachScalarCells
open Finset GoldbachConvolution
theorem A_step (u : ArithmeticFunction ℝ) (n : ℕ) :
    A u (n+1) = A u n + u (n+1) := by
  have hf : ⌊(n : ℝ)+1⌋₊ = n+1 := by exact_mod_cast Nat.floor_natCast (R := ℝ) (n+1)
  simp [A, hf, Finset.sum_Ioc_succ_top]
namespace GoldbachBundlePrivate17
private theorem B_sameTerms (u : ArithmeticFunction ℝ) (n : ℕ) (hn : 0 < n)
    (y : ℝ) (hy : 0 < y) :
    ∑ j ∈ Ioc 0 n, u j * Real.log (y/j) = B u n + A u n * Real.log (y/n) := by
  simp only [A,B,Nat.floor_natCast, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have hj' : (0:ℝ)<j := by exact_mod_cast (mem_Ioc.mp hj).1
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  rw [Real.log_div hy.ne' hj'.ne', Real.log_div hn'.ne' hj'.ne', Real.log_div hy.ne' hn'.ne']
  ring
end GoldbachBundlePrivate17
open GoldbachBundlePrivate17
theorem B_cell (u : ArithmeticFunction ℝ) (n : ℕ) (hn : 0 < n) {y : ℝ}
    (hlo : n ≤ y) (hhi : y < n+1) : B u y = B u n + A u n * Real.log (y/n) := by
  have hy := lt_of_lt_of_le (show (0:ℝ)<n by exact_mod_cast hn) hlo
  have hf := (Nat.floor_eq_iff hy.le).mpr ⟨hlo,hhi⟩
  rw [B,hf]
  exact B_sameTerms u n hn y hy
theorem B_step (u : ArithmeticFunction ℝ) (n : ℕ) (hn : 0 < n) :
    B u (n+1) = B u n + A u n * Real.log ((n+1)/n) := by
  have hf : ⌊(n : ℝ)+1⌋₊ = n+1 := by exact_mod_cast Nat.floor_natCast (R := ℝ) (n+1)
  calc
    _ = ∑ j ∈ Ioc 0 n, u j * Real.log (((n:ℝ)+1)/j) := by
      rw [B,hf,Finset.sum_Ioc_succ_top (Nat.zero_le n)]
      simp
    _ = _ := B_sameTerms u n hn _ (by positivity)
theorem B_enclose (u : ArithmeticFunction ℝ) (n : ℕ) (hn : 0<n) {y : ℝ}
    (hlo : n ≤ y) (hhi : y < n+1) :
    min (B u n) (B u (n+1)) ≤ B u y ∧ B u y ≤ max (B u n) (B u (n+1)) := by
  rw [B_cell u n hn hlo hhi,B_step u n hn]
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hy := hn'.trans_le hlo
  have ha : 0 ≤ Real.log (y/n) := Real.log_nonneg ((one_le_div hn').mpr hlo)
  have hb : Real.log (y/n) ≤ Real.log ((n+1)/n) :=
    Real.log_le_log (div_pos hy hn') (div_le_div_of_nonneg_right hhi.le hn'.le)
  by_cases hu : 0 ≤ A u n
  · exact ⟨(min_le_left ..).trans (le_add_of_nonneg_right (mul_nonneg hu ha)),
      (add_le_add_right (mul_le_mul_of_nonneg_left hb hu) _).trans (le_max_right ..)⟩
  · exact ⟨(min_le_right ..).trans (add_le_add_right (mul_le_mul_of_nonpos_left hb (le_of_not_ge hu)) _),
      (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hu) ha)).trans (le_max_left ..)⟩
def logLow (n k : ℕ) : ℚ :=
  2 * ∑ i ∈ range k, (1/((2:ℚ)*n+1))^(2*i+1)/(2*i+1)
def logHigh (n k : ℕ) : ℚ :=
  logLow n k + 2*((1/((2:ℚ)*n+1))^(2*k+1)/(1-(1/((2:ℚ)*n+1))^2))
theorem log_step_bounds (n k : ℕ) (hn : 0 < n) :
    (logLow n k : ℝ) ≤ Real.log (((n:ℝ)+1)/n) ∧
    Real.log (((n:ℝ)+1)/n) ≤ (logHigh n k : ℝ) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  let x : ℝ := 1/(2*n+1)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hx' : x < 1 := by dsimp [x]; rw [div_lt_one (by positivity)]; linarith
  have ratio : (1+x)/(1-x) = ((n:ℝ)+1)/n := by
    dsimp [x]; field_simp; ring
  have a := Real.sum_range_le_log_div hx hx' k
  have b := Real.log_div_le_sum_range_add hx hx' k
  rw [ratio] at a b
  dsimp [x] at a b
  unfold logHigh logLow
  push_cast
  constructor <;> linarith
theorem scalarCell (u : ArithmeticFunction ℝ) (n : ℕ) (hn : 0 < n) {y : ℝ}
    (hlo : n ≤ y) (hhi : y < n+1)
    (hA : ((n:ℝ)+1) * (A u n)^2 ≤ 2)
    (hB0 : ((n:ℝ)+1) * (B u n-1)^2 ≤ 1)
    (hB1 : ((n:ℝ)+1) * (B u (n+1)-1)^2 ≤ 1) :
    Real.sqrt y * |A u y| ≤ Real.sqrt 2 ∧ Real.sqrt y * |B u y-1| ≤ 1 := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hy := hn'.trans_le hlo
  have hf := (Nat.floor_eq_iff hy.le).mpr ⟨hlo,hhi⟩
  have hAy : A u y = A u n := by simp only [A,hf,Nat.floor_natCast]
  have e := B_enclose u n hn hlo hhi
  have eB : (B u y-1)^2 ≤ max ((B u n-1)^2) ((B u (n+1)-1)^2) := by
    have hprod : (B u y - B u n)*(B u y - B u (n+1)) ≤ 0 := by
      rcases le_total (B u n) (B u (n+1)) with h | h
      · rw [min_eq_left h,max_eq_right h] at e
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [e.1]) (by linarith [e.2])
      · rw [min_eq_right h,max_eq_left h] at e
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [e.2]) (by linarith [e.1])
    by_cases b : 1 ≤ B u y
    · by_cases c : B u y ≤ B u n
      · exact le_trans (pow_le_pow_left₀ (by linarith) (by linarith) 2) (le_max_left ..)
      · have h : B u y ≤ B u (n+1) := by
          by_contra! h; exact (not_lt_of_ge hprod) (mul_pos (by linarith) (by linarith))
        exact le_trans (pow_le_pow_left₀ (by linarith) (by linarith) 2) (le_max_right ..)
    · by_cases c : B u n ≤ B u y
      · have h := pow_le_pow_left₀ (show 0 ≤ 1-B u y by linarith)
            (show 1-B u y ≤ 1-B u n by linarith) 2
        exact le_trans (by nlinarith : (B u y-1)^2 ≤ (B u n-1)^2) (le_max_left ..)
      · have h : B u (n+1) ≤ B u y := by
          by_contra! h; exact (not_lt_of_ge hprod) (mul_pos_of_neg_of_neg (by linarith) (by linarith))
        have hh := pow_le_pow_left₀ (show 0 ≤ 1-B u y by linarith)
            (show 1-B u y ≤ 1-B u (n+1) by linarith) 2
        exact le_trans (by nlinarith : (B u y-1)^2 ≤ (B u (n+1)-1)^2) (le_max_right ..)
  have HB : ((n:ℝ)+1)*(B u y-1)^2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left eB (by positivity : 0 ≤ (n:ℝ)+1)
    rw [mul_max_of_nonneg _ _ (by positivity)] at h
    exact h.trans (max_le hB0 hB1)
  have A2 := (mul_le_mul_of_nonneg_right hhi.le (sq_nonneg (A u n))).trans hA
  have B2 := (mul_le_mul_of_nonneg_right hhi.le (sq_nonneg (B u y-1))).trans HB
  rw [hAy]
  constructor
  · rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hy.le]
    exact Real.sqrt_le_sqrt A2
  · rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hy.le,Real.sqrt_le_one]
    exact B2
theorem scalar_initial (u : ArithmeticFunction ℝ) (h1 : u 1 = 1) {y : ℝ}
    (hy : 0<y) (h2 : y<2) :
    Real.sqrt y * |A u y| ≤ Real.sqrt 2 ∧ Real.sqrt y * |B u y-1| ≤ 1 := by
  by_cases h : y<1
  · have hf : ⌊y⌋₊=0 := (Nat.floor_eq_iff hy.le).mpr (by simpa using And.intro hy.le h)
    simp [A,B,hf, Real.sqrt_le_one.mpr h.le]
  · have hyl : 1 ≤ y := le_of_not_gt h
    have hf : ⌊y⌋₊=1 := (Nat.floor_eq_iff hy.le).mpr (by norm_num; exact ⟨hyl,h2⟩)
    have small : Ioc 0 1 = ({1}:Finset ℕ) := by decide
    simp only [A,B,hf,small,Finset.sum_singleton,h1,Nat.cast_one,div_one,one_mul,abs_one,mul_one]
    constructor
    · exact Real.sqrt_le_sqrt h2.le
    · have hlog := Real.log_le_sub_one_of_pos hy
      have hlow := Real.one_sub_inv_le_log_of_pos hy
      rw [abs_of_nonpos (by linarith : Real.log y-1 ≤ 0)]
      have hroot : Real.sqrt y ≤ y := by
        rw [Real.sqrt_le_left hy.le]; nlinarith [mul_nonneg hy.le (sub_nonneg.mpr hyl)]
      calc
        Real.sqrt y * -(Real.log y-1) ≤ Real.sqrt y * y⁻¹ :=
           mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
        _ ≤ y * y⁻¹ := mul_le_mul_of_nonneg_right hroot (inv_nonneg.mpr hy.le)
        _ = 1 := mul_inv_cancel₀ hy.ne'
end GoldbachScalarCells
end

section
namespace GoldbachEulerMoment
open Finset Filter GoldbachEulerKernel
open GoldbachMomentProducts hiding massFactor b selected V
open GoldbachEulerProduct hiding mass_eq
noncomputable def b (r : ℝ) (p : ℕ) :=
  (1+1/Real.sqrt p)/(p:ℝ)^r
noncomputable def selected (r : ℝ) (n p : ℕ) := if p ∣ n then b r p else a p
noncomputable def V (r : ℝ) (n : ℕ) :=
  (15/14:ℝ) * b r 2 * ∏ p ∈ oddPrimes, selected r n p
namespace GoldbachBundlePrivate18
private noncomputable def charge (r : ℝ) (n p : ℕ) : ℝ :=
  if p ∣ n then (p:ℝ)^r else 1
end GoldbachBundlePrivate18
open GoldbachBundlePrivate18
namespace GoldbachBundlePrivate18
private theorem factor_pos (n p : ℕ) (he : Even n) (hp : p.Prime) :
    0 < massFactor n p := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  by_cases hd : p ∣ n
  · simp [massFactor,hd]; apply div_pos <;> linarith
  · have p3 : 3 ≤ p := by
      have h := even_iff_two_dvd.mp he
      have := hp.two_le
      by_contra! h3
      exact hd ((show p=2 by omega) ▸ h)
    have h3 : (3:ℝ) ≤ p := by exact_mod_cast p3
    rw [massFactor, if_neg hd]
    apply sub_pos.mpr
    apply (div_lt_one (sq_pos_of_pos (by linarith))).mpr
    nlinarith [sq_nonneg ((p:ℝ)-2)]
end GoldbachBundlePrivate18
namespace GoldbachBundlePrivate18
private theorem selected_pos (r : ℝ) (n p : ℕ) (he : Even n) (hp : p.Prime) :
    0 ≤ selected r n p := by
  have h0 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hs : 1 < Real.sqrt p := by simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ)≤1) h0
  have hm := (factor_pos n p he hp).le
  unfold selected
  split_ifs with h
  · unfold b; positivity
  · rw [massFactor, if_neg h] at hm
    unfold a
    apply div_nonneg _ hm
    have : 0 < ((p:ℝ)-1)*(Real.sqrt p-1) := mul_pos (by linarith) (by linarith)
    positivity
end GoldbachBundlePrivate18
namespace GoldbachBundlePrivate18
private theorem factorization (r : ℝ) (n p : ℕ) (he : Even n) (hp : p.Prime) :
    momentFactor n p = selected r n p * charge r n p * massFactor n p := by
  have h0 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hs : 1 < Real.sqrt p := by simpa using Real.sqrt_lt_sqrt (by norm_num : (0:ℝ)≤1) h0
  have hmass := factor_pos n p he hp
  unfold momentFactor selected charge massFactor at *
  by_cases hd : p ∣ n
  · simp only [hd,if_true,b]
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by linarith) _).ne']
    have hsq := Real.sq_sqrt (show 0 ≤ (p:ℝ) by positivity)
    field_simp [sub_ne_zero.mpr hs.ne', (by linarith : Real.sqrt p ≠ 0),
      sub_ne_zero.mpr h0.ne']
    nlinarith [congrArg (fun x : ℝ => x*(Real.sqrt p-1)) hsq]
  · simp only [hd,if_false,mul_one,a] at *
    rw [div_mul_cancel₀ _ hmass.ne']
end GoldbachBundlePrivate18
namespace GoldbachBundlePrivate18
private theorem charges_le {r : ℝ} (hr : 0 ≤ r) (n N : ℕ) (hn : n ≠ 0) :
    (∏ p ∈ N.primesBelow, charge r n p) ≤ (n:ℝ)^r := by
  let T := N.primesBelow.filter (· ∣ n)
  have sub : T ⊆ n.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesBelow (mem_filter.mp hp).1,
      (mem_filter.mp hp).2,hn⟩
  have hdiv := dvd_trans (prod_dvd_prod_of_subset T n.primeFactors id sub) (Nat.prod_primeFactors_dvd n)
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv
  simp only [charge, ← prod_filter]
  rw [Real.finsetProd_rpow _ (fun p:ℕ => (p:ℝ)) (by intros; positivity)]
  apply Real.rpow_le_rpow (prod_nonneg (by intros; positivity)) _ hr
  change (∏ i ∈ T, (i:ℝ)) ≤ (n:ℝ)
  rw [← Nat.cast_prod]
  exact_mod_cast hle
end GoldbachBundlePrivate18
namespace GoldbachBundlePrivate18
private theorem selected_prod_le {r : ℝ} (large : ∀ p : ℕ, 1024 < p → b r p ≤ max (GoldbachPrimeTail.absent p) (GoldbachPrimeTail.present p)) (n N : ℕ) (he : Even n) (hN : 1025 ≤ N) :
    (∏ p ∈ N.primesBelow, selected r n p) ≤ V r n := by
  let small := insert 2 oddPrimes
  have sub : small ⊆ N.primesBelow := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩
    · obtain ⟨hm,hpr⟩ := mem_filter.mp hp
      exact Nat.mem_primesBelow.mpr ⟨by have := (mem_Icc.mp hm).2; omega,hpr⟩
  have tail_prop (p : ℕ) (hp : p ∈ N.primesBelow \ small) : 1024 < p ∧ Odd p := by
    obtain ⟨hpr,hout⟩ := mem_sdiff.mp hp
    have pr := Nat.prime_of_mem_primesBelow hpr
    have hne : p ≠ 2 := by rintro rfl; exact hout (mem_insert_self ..)
    have gr : 1024 < p := by
      by_contra! h
      apply hout
      apply mem_insert_of_mem
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := pr.two_le; omega,h⟩,pr⟩
    exact ⟨gr,pr.odd_of_ne_two hne⟩
  have tail := GoldbachPrimeTail.product_le (N.primesBelow \ small) tail_prop
  have hle : (∏ p ∈ N.primesBelow \ small, selected r n p) ≤ 15/14 := by
    apply le_trans _ tail
    apply prod_le_prod (fun p hp => selected_pos r n p he
      (Nat.prime_of_mem_primesBelow (mem_sdiff.mp hp).1))
    intro p hp
    unfold selected
    split_ifs
    · exact large p (tail_prop p hp).1
    · exact le_max_left ..
  have h2 : 2 ∉ oddPrimes := by simp [oddPrimes]
  rw [← prod_sdiff sub (f := selected r n)]
  have h := mul_le_mul_of_nonneg_right hle (prod_nonneg
    (fun p hp => selected_pos r n p he (Nat.prime_of_mem_primesBelow (sub hp))))
  apply h.trans_eq
  simp only [small,prod_insert h2,V]
  rw [show selected r n 2 = b r 2 by simp [selected,even_iff_two_dvd.mp he]]
  ring
end GoldbachBundlePrivate18
theorem prefix_bound {r : ℝ} (hr : 0 ≤ r) (large : ∀ p : ℕ, 1024 < p → b r p ≤ max (GoldbachPrimeTail.absent p) (GoldbachPrimeTail.present p)) (n N : ℕ) (he : Even n) (hn : n ≠ 0) (hN : 1025 ≤ N) :
    (∏ p ∈ N.primesBelow, momentFactor n p) ≤
      V r n * (n:ℝ)^r * ∏ p ∈ N.primesBelow, massFactor n p := by
  have e : (∏ p ∈ N.primesBelow, momentFactor n p) =
      ∏ p ∈ N.primesBelow, selected r n p * charge r n p * massFactor n p :=
    prod_congr rfl (fun p hp => factorization r n p he (Nat.prime_of_mem_primesBelow hp))
  rw [e,prod_mul_distrib,prod_mul_distrib]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg (fun p hp =>
    (factor_pos n p he (Nat.prime_of_mem_primesBelow hp)).le))
  apply mul_le_mul (selected_prod_le large n N he hN) (charges_le hr n N hn)
  · apply prod_nonneg; intro p hp; unfold charge; split_ifs <;> positivity
  · exact (prod_nonneg (fun p hp => selected_pos r n p he (Nat.prime_of_mem_primesBelow hp))).trans
      (selected_prod_le large n N he hN)
namespace GoldbachBundlePrivate18
private theorem prefix_limit (f : ℕ → ℝ) (x : ℝ) (h : HasProd (fun p : Nat.Primes => f p) x) :
    Tendsto (fun N : ℕ => ∏ p ∈ N.primesBelow, f p) atTop (nhds x) := by
  have hNat := ((Nat.Primes.hasProd_iff_hasProd_ite f).mp h).tendsto_prod_nat
  simpa only [Nat.primesBelow,prod_filter] using hNat
end GoldbachBundlePrivate18
theorem numerator {r : ℝ} (hr : 0 ≤ r) (large : ∀ p : ℕ, 1024 < p → b r p ≤ max (GoldbachPrimeTail.absent p) (GoldbachPrimeTail.present p)) (n : ℕ) (he : Even n) (hn : n ≠ 0) :
    (∑' k : ℕ, |kernel n (k+1)| * Real.sqrt ((k:ℝ)+1)) ≤
      V r n * (n:ℝ)^r * ∑' k : ℕ, kernel n (k+1) := by
  apply le_of_tendsto_of_tendsto
    (prefix_limit _ _ (moment_hasProd n hn))
    ((tendsto_const_nhds (x := V r n * (n:ℝ)^r)).mul
      (prefix_limit _ _ (mass_hasProd n hn)))
  filter_upwards [eventually_ge_atTop 1025] with N hN
  exact prefix_bound hr large n N he hn hN
end GoldbachEulerMoment
end

section
namespace GoldbachMass
open Finset Filter
noncomputable def massFactor (n p : ℕ) : ℝ :=
  GoldbachEulerProduct.massFactor n p
noncomputable def baseFactor (p : ℕ) : ℝ :=
  if p = 2 then 2 else 1-1/((p:ℝ)-1)^2
def oddFactors (n : ℕ) := n.primeFactors.erase 2
noncomputable def correction (p : ℕ) : ℝ := ((p:ℝ)-1)/(p-2)
namespace GoldbachBundlePrivate19
private theorem corrected_factor (n p : ℕ) (hn : n ≠ 0) (he : Even n) (hp : p.Prime) :
    massFactor n p = baseFactor p * (if p ∈ oddFactors n then correction p else 1) := by
  by_cases eq : p = 2
  · subst p
    simp [oddFactors, massFactor, GoldbachEulerProduct.massFactor, baseFactor, even_iff_two_dvd.mp he]
    norm_num
  · have p2 : (2:ℝ) < p := by exact_mod_cast (show 2 < p by have := hp.two_le; omega)
    have h1 : (p:ℝ)-1 ≠ 0 := by linarith
    have h2 : (p:ℝ)-2 ≠ 0 := by linarith
    by_cases hd : p ∣ n
    · simp [massFactor, GoldbachEulerProduct.massFactor, hd, oddFactors, baseFactor, correction, eq, Nat.mem_primeFactors,hp,hn]
      field_simp
      ring
    · simp [massFactor, GoldbachEulerProduct.massFactor, hd, oddFactors, baseFactor, eq, Nat.mem_primeFactors]
end GoldbachBundlePrivate19
open GoldbachBundlePrivate19
theorem base_prefix (N : ℕ) :
    ∏ p ∈ range (2*N+3), (if p.Prime then baseFactor p else 1) =
      (GoldbachSingularSeries.partialProduct N : ℝ) := by
  induction N with
  | zero => norm_num [prod_range_succ, baseFactor, GoldbachSingularSeries.partialProduct]
  | succ N ih =>
    rw [show 2*(N+1)+3 = (2*N+3)+1+1 by omega,prod_range_succ,prod_range_succ,ih]
    have nprime : ¬ Nat.Prime (2*N+3+1) := by
      intro h
      have := (h.eq_two_or_odd).resolve_left (by omega)
      omega
    have odd_ne : 2*N+3 ≠ 2 := by omega
    simp only [nprime, if_false, mul_one, GoldbachSingularSeries.partialProduct,
      prod_range_succ, Rat.cast_mul, Rat.cast_prod, Rat.cast_ofNat]
    rw [← mul_assoc]
    congr 1
    unfold GoldbachSingularSeries.factor
    rw [show 2*(N+1)+1=2*N+3 by omega]
    split_ifs <;> simp [baseFactor,odd_ne]
    have eq : (2*(N:ℝ)+3-1)^2 = 4*((N:ℝ)+1)^2 := by ring
    rw [eq, mul_inv_rev]
theorem mass_prefix (n N : ℕ) (hn : n ≠ 0) (he : Even n) (hN : n ≤ N) :
    ∏ p ∈ range (2*N+3), (if p.Prime then massFactor n p else 1) =
      (GoldbachSingularSeries.partialProduct N : ℝ) * ∏ p ∈ oddFactors n, correction p := by
  rw [← base_prefix]
  have sub : oddFactors n ⊆ range (2*N+3) := by
    intro p hp
    have hdiv := Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv
    exact mem_range.mpr (by omega)
  have hprod : (∏ p ∈ oddFactors n, correction p) =
      ∏ p ∈ range (2*N+3), (if p ∈ oddFactors n then correction p else 1) := by
    rw [← prod_filter]
    have hsets : (range (2*N+3)).filter (· ∈ oddFactors n) = oddFactors n := by
      exact filter_mem_eq_inter.trans (inter_eq_right.mpr sub)
    rw [hsets]
  rw [hprod, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  by_cases hp : p.Prime
  · simp [hp,corrected_factor n p hn he hp]
  · have hnot : p ∉ oddFactors n := fun h => hp (Nat.prime_of_mem_primeFactors (mem_erase.mp h).2)
    simp [hp,hnot]
theorem mass_eq {n : ℕ} (hn : n ≠ 0) (he : Even n) {H : ℝ}
    (hH : HasProd (fun p : Nat.Primes => massFactor n p) H) :
    ∃ H₀ : ℝ, 131/100 ≤ H₀ ∧
      H = H₀ * ∏ p ∈ oddFactors n, correction p := by
  obtain ⟨H₀, h₀, hlim⟩ := GoldbachSingularSeries.exists_limit
  have hNat := (Nat.Primes.hasProd_iff_hasProd_ite (massFactor n)).mp hH
  have hI : Tendsto (fun N : ℕ => 2*N+3) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun b => ⟨b, fun N hN => by omega⟩)
  have hfinal := hNat.tendsto_prod_nat.comp hI
  have hsame : (fun N => ∏ p ∈ range (2*N+3), (if p.Prime then massFactor n p else 1))
      =ᶠ[atTop] fun N => (GoldbachSingularSeries.partialProduct N : ℝ) *
            ∏ p ∈ oddFactors n, correction p := by
    filter_upwards [eventually_ge_atTop n] with N hN
    exact mass_prefix n N hn he hN
  exact ⟨H₀,h₀,tendsto_nhds_unique (hfinal.congr' hsame)
    (hlim.mul tendsto_const_nhds)⟩
namespace GoldbachBundlePrivate19
private theorem correction_one_le {n p : ℕ} (hp : p ∈ oddFactors n) : 1 ≤ correction p := by
  obtain ⟨h2, hp'⟩ := mem_erase.mp hp
  have hprime := Nat.prime_of_mem_primeFactors hp'
  have hGt : (2:ℝ) < p := by exact_mod_cast (show 2 < p by have := hprime.two_le; omega)
  apply (le_div_iff₀ (by linarith : 0 < (p:ℝ)-2)).mpr
  linarith
end GoldbachBundlePrivate19
theorem inverse_mass_le {n : ℕ} (hn : n ≠ 0) (he : Even n) {H : ℝ}
    (hH : HasProd (fun p : Nat.Primes => massFactor n p) H)
    (S : Finset ℕ) (hS : S ⊆ oddFactors n) :
    H⁻¹ ≤ (100/131) * ∏ p ∈ S, (((p:ℝ)-2)/(p-1)) := by
  obtain ⟨H₀,h₀,h⟩ := mass_eq hn he hH
  have prod_le : (∏ p ∈ S, correction p) ≤ ∏ p ∈ oddFactors n, correction p := by
    apply prod_le_prod_of_subset_of_one_le hS
    · intro p hp
      exact zero_le_one.trans (correction_one_le (hS hp))
    · intro p hp _
      exact correction_one_le hp
  have prod_pos : 0 < ∏ p ∈ S, correction p := by
    apply prod_pos
    intro p hp
    exact zero_lt_one.trans_le (correction_one_le (hS hp))
  have lower : (131/100 : ℝ)*(∏ p ∈ S, correction p) ≤ H := by
    rw [h]
    exact mul_le_mul h₀ prod_le prod_pos.le (by linarith)
  have hi := one_div_le_one_div_of_le (mul_pos (by norm_num) prod_pos) lower
  simp only [one_div] at hi
  rw [mul_inv_rev,← Finset.prod_inv_distrib] at hi
  simpa [correction,inv_div,mul_comm] using hi
theorem kernel_inverse_le {n : ℕ} (hn : n ≠ 0) (he : Even n)
    (S : Finset ℕ) (hS : S ⊆ oddFactors n) :
    (∑' d : ℕ, GoldbachEulerKernel.kernel n (d+1))⁻¹ ≤
      (100/131) * ∏ p ∈ S, (((p:ℝ)-2)/(p-1)) :=
  inverse_mass_le hn he (GoldbachEulerProduct.mass_hasProd n hn) S hS
theorem kernel_mass_lower {n : ℕ} (hn : n ≠ 0) (he : Even n) :
    131/100 ≤ ∑' k : ℕ, GoldbachEulerKernel.kernel n (k+1) := by
  obtain ⟨H₀,h₀,h⟩ := mass_eq hn he (GoldbachEulerProduct.mass_hasProd n hn)
  rw [h]
  have hP : (1:ℝ) ≤ ∏ p ∈ oddFactors n, correction p :=
    one_le_prod (fun p hp => correction_one_le hp)
  have bound := mul_le_mul_of_nonneg_left hP (by linarith : 0 ≤ H₀)
  linarith
theorem kernel_mass_gt_one {n : ℕ} (hn : n ≠ 0) (he : Even n) :
    1 < ∑' k : ℕ, GoldbachEulerKernel.kernel n (k+1) :=
  lt_of_lt_of_le (by norm_num) (kernel_mass_lower hn he)
theorem kernel_inverse_le_U {n : ℕ} (hn : n ≠ 0) (he : Even n) :
    (∑' k : ℕ, GoldbachEulerKernel.kernel n (k+1))⁻¹ ≤ GoldbachMomentProducts.U n := by
  let S := GoldbachMomentProducts.oddPrimes.filter (· ∣ n)
  have sub : S ⊆ oddFactors n := by
    intro p hp
    obtain ⟨hP,hd⟩ := mem_filter.mp hp
    obtain ⟨hr,hprime⟩ := mem_filter.mp hP
    have h3 := (mem_Icc.mp hr).1
    exact mem_erase.mpr ⟨by omega,Nat.mem_primeFactors.mpr ⟨hprime,hd,hn⟩⟩
  have h := kernel_inverse_le hn he S sub
  unfold GoldbachMomentProducts.U
  convert h using 1
  congr 1
  unfold S
  rw [Finset.prod_filter]
  apply prod_congr rfl
  intro p _
  simp [GoldbachMomentProducts.massFactor,GoldbachMomentProducts.ratio]
  split_ifs <;> simp
end GoldbachMass
end

section
namespace GoldbachMoment50
open Finset
open GoldbachMomentProducts hiding b present selected cap productCap mixed_bounds product_bound V
namespace GoldbachBundlePrivate20
private def bisect (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | k+1, lo, hi =>
    let m := (lo+hi)/2
    if m^50 ≤ p*scale^50 then bisect p k m hi else bisect p k lo m
end GoldbachBundlePrivate20
open GoldbachBundlePrivate20
def root50 (p : ℕ) : ℚ := (bisect p 22 scale (2*scale) : ℚ) / scale
def present (p : ℕ) : ℚ := (1+1/root2 p)/root50 p
def cap (p t : ℕ) : ℚ := (⌈max (absent p) (present p * ratio p ^ t) * scale⌉ : ℚ) / scale
def productCap (t : ℕ) : ℚ :=
  (15/14) * present 2 * (100/131)^t * ∏ p ∈ oddPrimes, cap p t
namespace GoldbachBundlePrivate20
private def chunk (lo hi : ℕ) : ℚ :=
  ∏ p ∈ (Ico lo hi), if Nat.Prime p then cap p 3 else 1
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
private theorem chunk_join {lo mid hi : ℕ} (a : lo ≤ mid) (b : mid ≤ hi) :
    chunk lo mid * chunk mid hi = chunk lo hi := prod_Ico_consecutive _ a b
end GoldbachBundlePrivate20
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem cap_checked : productCap 3 ≤ 67/20 := by
  have eq : (∏ p ∈ oddPrimes, cap p 3) = chunk 3 1025 := by
    unfold oddPrimes chunk
    rw [prod_filter]
    congr
  have base : 0 ≤ present 2 ∧ present 2 ≤ 1.685 := by decide +kernel
  obtain ⟨bp,bu⟩ := base
  obtain ⟨p0,u0⟩ : 0 ≤ chunk 3 131 ∧ chunk 3 131 ≤ 403886/100000 := by decide +kernel
  obtain ⟨p1,u1⟩ : 0 ≤ chunk 131 259 ∧ chunk 131 259 ≤ 101137/100000 := by decide +kernel
  obtain ⟨p2,u2⟩ : 0 ≤ chunk 259 387 ∧ chunk 259 387 ≤ 100421/100000 := by decide +kernel
  obtain ⟨p3,u3⟩ : 0 ≤ chunk 387 515 ∧ chunk 387 515 ≤ 100247/100000 := by decide +kernel
  obtain ⟨p4,u4⟩ : 0 ≤ chunk 515 643 ∧ chunk 515 643 ≤ 100149/100000 := by decide +kernel
  obtain ⟨p5,u5⟩ : 0 ≤ chunk 643 771 ∧ chunk 643 771 ≤ 100118/100000 := by decide +kernel
  obtain ⟨p6,u6⟩ : 0 ≤ chunk 771 899 ∧ chunk 771 899 ≤ 100081/100000 := by decide +kernel
  obtain ⟨p7,u7⟩ : 0 ≤ chunk 899 1025 ∧ chunk 899 1025 ≤ 100066/100000 := by decide +kernel
  unfold productCap
  rw [eq,
    ← chunk_join (by decide : 3 ≤ 899) (by decide : 899 ≤ 1025),
    ← chunk_join (by decide : 3 ≤ 771) (by decide : 771 ≤ 899),
    ← chunk_join (by decide : 3 ≤ 643) (by decide : 643 ≤ 771),
    ← chunk_join (by decide : 3 ≤ 515) (by decide : 515 ≤ 643),
    ← chunk_join (by decide : 3 ≤ 387) (by decide : 387 ≤ 515),
    ← chunk_join (by decide : 3 ≤ 259) (by decide : 259 ≤ 387),
    ← chunk_join (by decide : 3 ≤ 131) (by decide : 131 ≤ 259)]
  calc
    _ ≤ (15/14:ℚ)*1.685*(100/131)^3*((403886/100000)*(101137/100000)*(100421/100000)*(100247/100000)*(100149/100000)*(100118/100000)*(100081/100000)*(100066/100000)) := by gcongr
    _ ≤ _ := by norm_num
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem roots50_checked (p : ℕ) (hp : 2 ≤ p) (hm : p ≤ 1024) :
    1 < root2 p ∧ root2 p ^ 2 ≤ p ∧ 0 < root50 p ∧ root50 p ^ 50 ≤ p := by
  have table : ∀ j : Fin 1023,
      let k := j.val + 2
      1 < root2 k ∧ root2 k ^ 2 ≤ k ∧ 0 < root50 k ∧ root50 k ^ 50 ≤ k := by
    decide +kernel
  simpa [Nat.sub_add_cancel hp] using table ⟨p-2,by omega⟩
noncomputable def b (p : ℕ) : ℝ :=
  (1+1/Real.sqrt p)/(p:ℝ)^(1/50:ℝ)
theorem prime50_bounds (p : ℕ) (hp : 2 ≤ p) (hm : p ≤ 1024) :
    b p ≤ (present p : ℝ) ∧ (2 < p → a p ≤ (absent p : ℝ)) := by
  obtain ⟨rlo,rs,ulo,us⟩ := roots50_checked p hp hm
  have hr : (1:ℝ) < (root2 p : ℝ) := by exact_mod_cast rlo
  have hr2 : (root2 p : ℝ)^2 ≤ p := by exact_mod_cast rs
  have hu : (0:ℝ) < (root50 p : ℝ) := by exact_mod_cast ulo
  have hu50 : (root50 p : ℝ)^50 ≤ p := by exact_mod_cast us
  have sqrt_le := (Real.le_sqrt (by linarith : 0 ≤ (root2 p : ℝ)) (by positivity : (0:ℝ) ≤ p)).2 hr2
  have rpow_le : (root50 p : ℝ) ≤ (p:ℝ)^(1/50:ℝ) := by
    calc
      _ = ((root50 p : ℝ)^50)^(1/50:ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hu.le 50) hu50 (by norm_num)
  constructor
  · unfold b present
    push_cast
    apply div_le_div₀ (by positivity) _ hu rpow_le
    exact add_le_add_right (one_div_le_one_div_of_le (by linarith) sqrt_le) _
  · exact (GoldbachMomentProducts.prime_bounds p hp hm).2
noncomputable def selected (n p : ℕ) : ℝ := if p ∣ n then b p else a p
namespace GoldbachBundlePrivate20
private theorem term_bound (n p t : ℕ) (hp : p ∈ oddPrimes) :
    0 ≤ selected n p * (massFactor n p : ℝ)^t ∧
      selected n p * (massFactor n p : ℝ)^t ≤ (cap p t : ℝ) := by
  have hp' := mem_Icc.mp (mem_filter.mp hp).1
  have hpr : (2:ℝ) < p := by exact_mod_cast (show 2 < p by omega)
  obtain ⟨hb,ha'⟩ := prime50_bounds p (by omega) hp'.2
  have ha := ha' (by omega)
  have ht : max (absent p) (present p * ratio p^t) ≤ cap p t := by
    apply (le_div_iff₀ (by norm_num [scale])).mpr
    exact Int.le_ceil _
  have rat : 0 ≤ ratio p := by
    unfold ratio
    have hpq : (2:ℚ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
    exact div_nonneg (by linarith) (by linarith)
  have hmx : selected n p * (massFactor n p : ℝ)^t ≤
      (max (absent p) (present p * ratio p^t) : ℚ) := by
    unfold selected massFactor
    split_ifs with hd
    · have h := mul_le_mul_of_nonneg_right hb (pow_nonneg (show (0:ℝ) ≤ (ratio p : ℝ) by exact_mod_cast rat) t)
      push_cast
      exact h.trans (le_max_right _ _)
    · push_cast
      simpa using ha.trans (le_max_left _ ((present p:ℝ)*(ratio p:ℝ)^t))
  refine ⟨?_, hmx.trans (by exact_mod_cast ht)⟩
  have hq : 1 < Real.sqrt p := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  unfold selected massFactor
  split_ifs
  · unfold b
    have r : (0:ℝ) ≤ (ratio p : ℝ) := by exact_mod_cast rat
    positivity
  · simp only [Rat.cast_one, one_pow, mul_one]
    unfold a
    have den : 0 < 1 - 1/((p:ℝ)-1)^2 := by
      have hsq : (1:ℝ) < ((p:ℝ)-1)^2 := by nlinarith [sq_nonneg ((p:ℝ)-2)]
      exact sub_pos.mpr ((div_lt_one (by linarith)).2 hsq)
    apply div_nonneg _ den.le
    have hpos := mul_pos (show (0:ℝ)<p-1 by linarith) (show 0<Real.sqrt p-1 by linarith)
    positivity
end GoldbachBundlePrivate20
theorem product_bound (n t : ℕ) :
    (15/14:ℝ) * b 2 * (100/131:ℝ)^t *
      ∏ p ∈ oddPrimes, (selected n p * (massFactor n p : ℝ)^t) ≤ (productCap t : ℝ) := by
  have hb := (prime50_bounds 2 (by decide) (by decide)).1
  have bp : 0 ≤ b 2 := by unfold b; positivity
  have hh := Finset.prod_le_prod (fun p hp => (term_bound n p t hp).1)
    (fun p hp => (term_bound n p t hp).2)
  unfold productCap
  push_cast
  have hpos := Finset.prod_nonneg (fun p hp => (term_bound n p t hp).1)
  have pp := bp.trans hb
  gcongr
noncomputable def V (n : ℕ) : ℝ := (15/14) * b 2 * ∏ p ∈ oddPrimes, selected n p
theorem mixed_bounds (n t : ℕ) : V n * U n ^ t ≤ productCap t := by
  simpa only [V, U, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow, mul_assoc,
    mul_left_comm, mul_comm] using product_bound n t
theorem mixed_three (n : ℕ) : V n * U n ^ 3 ≤ 67/20 := by
  apply (mixed_bounds n 3).trans
  simpa using (Rat.cast_le (K := ℝ)).mpr cap_checked
end GoldbachMoment50
end

section
namespace GoldbachAlternatingConvolution
open Finset MeasureTheory GoldbachConvolution
open scoped Interval
namespace GoldbachBundlePrivate21
private theorem expand (f : ArithmeticFunction ℝ) {s z : ℝ} (hs : 0 ≤ s) (hz : s ≤ z) :
    A f s = ∑ j ∈ Ioc 0 ⌊z⌋₊, if (j:ℝ) ≤ s then f j else 0 := by
  rw [A,← sum_filter]
  congr 1
  ext j
  simp only [mem_Ioc,mem_filter]
  rw [← Nat.le_floor_iff hs]
  have h := Nat.floor_mono hz
  omega
end GoldbachBundlePrivate21
open GoldbachBundlePrivate21
namespace GoldbachBundlePrivate21
private theorem inv_ii {b x : ℝ} (bp : 0 < b) (bx : b ≤ x) :
    IntervalIntegrable (fun u : ℝ => u⁻¹) volume b x := by
  apply ContinuousOn.intervalIntegrable
  apply continuousOn_inv₀.mono
  rw [Set.uIcc_of_le bx]
  exact fun u hu => ne_of_gt (bp.trans_le hu.1)
end GoldbachBundlePrivate21
namespace GoldbachBundlePrivate21
private theorem ind_ii {s : Set ℝ} {b x : ℝ} {F : ℝ → ℝ}
    (h : IntervalIntegrable F volume b x) (hs : MeasurableSet s) :
    IntervalIntegrable (s.indicator F) volume b x :=
  intervalIntegrable_iff.mpr (h.def'.indicator hs)
end GoldbachBundlePrivate21
namespace GoldbachBundlePrivate21
private noncomputable def up (f : ArithmeticFunction ℝ) (x : ℝ) (j : ℕ) : ℝ → ℝ :=
  (Set.Iic (x/j)).indicator (fun u => f j*u⁻¹)
end GoldbachBundlePrivate21
namespace GoldbachBundlePrivate21
private theorem up_eq (f : ArithmeticFunction ℝ) {x b u : ℝ} (bp : 0 < b) (bx : b ≤ x)
    (bu : b ≤ u) :
    A f (x/u)/u = ∑ j ∈ Ioc 0 ⌊x/b⌋₊, up f x j u := by
  have ux := bp.trans_le bu
  rw [expand f (div_nonneg (bp.trans_le bx).le ux.le)
    (div_le_div_of_nonneg_left (bp.trans_le bx).le bp bu),sum_div]
  apply sum_congr rfl
  intro j hj
  have jp : 0 < (j:ℝ) := by exact_mod_cast (mem_Ioc.mp hj).1
  have hiff : (j:ℝ) ≤ x/u ↔ u ≤ x/j := by
    rw [le_div_iff₀ ux,le_div_iff₀ jp,mul_comm]
  simp only [up,Set.indicator_apply,Set.mem_Iic,hiff]
  split_ifs <;> simp [div_eq_mul_inv]
end GoldbachBundlePrivate21
theorem summatory_ii (f : ArithmeticFunction ℝ) {b x : ℝ} (bp : 0 < b) (bx : b ≤ x) :
    IntervalIntegrable (fun u : ℝ => A f (x/u)/u) volume b x := by
  let s := Ioc 0 ⌊x/b⌋₊
  have good (j : ℕ) : IntervalIntegrable (up f x j) volume b x :=
    ind_ii ((inv_ii bp bx).const_mul _) measurableSet_Iic
  apply IntervalIntegrable.congr (f := ∑ j ∈ s,up f x j) _ (IntervalIntegrable.sum _ (fun j _ => good j))
  intro u hu
  rw [Set.uIoc_of_le bx] at hu
  simpa only [Finset.sum_apply,s] using (up_eq f bp bx hu.1.le).symm
theorem summatory_integral (f : ArithmeticFunction ℝ) {b x : ℝ} (bp : 0 < b) (bx : b ≤ x) :
    (∫ u in b..x, A f (x/u)/u) = B f (x/b) := by
  let s := Ioc 0 ⌊x/b⌋₊
  calc
    _ = ∫ u in b..x, ∑ j ∈ s,up f x j u := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le bx] at hu
      exact up_eq f bp bx hu.1
    _ = ∑ j ∈ s, ∫ u in b..x,up f x j u := intervalIntegral.integral_finsetSum
      (fun j _ => ind_ii ((inv_ii bp bx).const_mul _) measurableSet_Iic)
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      obtain ⟨jp,jb⟩ := mem_Ioc.mp hj
      have jp' : (0:ℝ) < j := by exact_mod_cast jp
      have j1 : (1:ℝ) ≤ j := by exact_mod_cast jp
      have hlow : b ≤ x/j := by
        have hs : (j:ℝ) ≤ x/b := (Nat.le_floor_iff (div_nonneg (bp.trans_le bx).le bp.le)).mp jb
        rw [le_div_iff₀ bp] at hs
        exact (le_div_iff₀ jp').mpr ((mul_comm b _).trans_le hs)
      have hhi : x/j ≤ x := div_le_self (bp.trans_le bx).le j1
      change (∫ u in b..x, (Set.Iic (x/j)).indicator (fun t => f j*t⁻¹) u) = _
      trans ∫ t in b..(x/j), f j*t⁻¹
      · exact intervalIntegral.integral_indicator (f := fun t => f j*t⁻¹)
          (show x/j ∈ Set.Icc b x from ⟨hlow,hhi⟩)
      rw [intervalIntegral.integral_const_mul,integral_inv_of_pos bp (bp.trans_le hlow)]
      congr 2
      ring
namespace GoldbachBundlePrivate21
private theorem lower_integral {F : ℝ → ℝ} {b c x : ℝ} (bc : b ≤ c) (cx : c ≤ x)
    (hi : IntervalIntegrable F volume b x) :
    (∫ u in b..x,(Set.Ici c).indicator F u) = ∫ u in c..x,F u := by
  have i := ind_ii hi (measurableSet_Ici (a := c))
  have i0 : Set.uIcc b c ⊆ Set.uIcc b x := by
    rw [Set.uIcc_of_le bc,Set.uIcc_of_le (bc.trans cx)]
    exact Set.Icc_subset_Icc le_rfl cx
  have i1 : Set.uIcc c x ⊆ Set.uIcc b x := by
    rw [Set.uIcc_of_le cx,Set.uIcc_of_le (bc.trans cx)]
    exact Set.Icc_subset_Icc bc le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals (i.mono_set i0) (i.mono_set i1)]
  have z : (∫ u in b..c,(Set.Ici c).indicator F u) = ∫ _ in b..c, (0:ℝ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le bc
    intro u hu
    exact Set.indicator_of_notMem (not_le.mpr hu.2) _
  rw [z,intervalIntegral.integral_zero,zero_add]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le cx] at hu
  exact Set.indicator_of_mem hu.1 _
end GoldbachBundlePrivate21
namespace GoldbachBundlePrivate21
private noncomputable def low (f g : ArithmeticFunction ℝ) (x : ℝ) (j : ℕ) : ℝ → ℝ :=
  (Set.Ici (j:ℝ)).indicator (fun u => g j * (A f (x/u)/u))
end GoldbachBundlePrivate21
namespace GoldbachBundlePrivate21
private theorem low_eq (f g : ArithmeticFunction ℝ) {x u : ℝ} (up : 0 ≤ u) (ux : u ≤ x) :
    A f (x/u)*A g u/u = ∑ j ∈ Ioc 0 ⌊x⌋₊,low f g x j u := by
  rw [expand g up ux,mul_sum,sum_div]
  apply sum_congr rfl
  intro j _
  simp only [low,Set.indicator_apply,Set.mem_Ici]
  split_ifs <;> ring
end GoldbachBundlePrivate21
theorem product_ii (f g : ArithmeticFunction ℝ) {x : ℝ} (hx : 1 ≤ x) :
    IntervalIntegrable (fun u : ℝ => A f (x/u)*A g u/u) volume 1 x := by
  let s := Ioc 0 ⌊x⌋₊
  have good (j : ℕ) : IntervalIntegrable (low f g x j) volume 1 x :=
    ind_ii ((summatory_ii f (by norm_num) hx).const_mul _) measurableSet_Ici
  apply IntervalIntegrable.congr (f := ∑ j ∈ s,low f g x j) _ (IntervalIntegrable.sum _ (fun j _ => good j))
  intro u hu
  rw [Set.uIoc_of_le hx] at hu
  simpa only [Finset.sum_apply,s] using (low_eq f g (show 0≤u by linarith only [hu.1]) hu.2).symm
theorem integral_mellin (f g : ArithmeticFunction ℝ) {x : ℝ} (hx : 1 ≤ x) :
    (∫ u in (1:ℝ)..x, A f (x/u)*A g u/u) =
      ∑ j ∈ Ioc 0 ⌊x⌋₊, g j*B f (x/j) := by
  let s := Ioc 0 ⌊x⌋₊
  calc
    _ = ∫ u in (1:ℝ)..x, ∑ j ∈ s,low f g x j u := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hx] at hu
      exact low_eq f g (by linarith only [hu.1]) hu.2
    _ = ∑ j ∈ s, ∫ u in (1:ℝ)..x,low f g x j u := intervalIntegral.integral_finsetSum
      (fun j _ => ind_ii ((summatory_ii f (by norm_num) hx).const_mul _) measurableSet_Ici)
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      obtain ⟨jp,jb⟩ := mem_Ioc.mp hj
      have jp' : (0:ℝ) < j := by exact_mod_cast jp
      have j1 : (1:ℝ) ≤ j := by exact_mod_cast jp
      have jx : (j:ℝ) ≤ x := (Nat.le_floor_iff (by linarith : 0 ≤ x)).mp jb
      rw [low, lower_integral j1 jx ((summatory_ii f (by norm_num) hx).const_mul _),
        intervalIntegral.integral_const_mul,summatory_integral f jp' jx]
theorem error_ii (f g : ArithmeticFunction ℝ) {x : ℝ} (hx : 1 ≤ x) (c : ℝ) :
    IntervalIntegrable (fun u : ℝ => A f (x/u)*(c-A g u)/u) volume 1 x := by
  apply IntervalIntegrable.congr (f := fun u => c*(A f (x/u)/u) - A f (x/u)*A g u/u) _
    (((summatory_ii f (by norm_num) hx).const_mul c).sub (product_ii f g hx))
  intro u _; ring
theorem error_integral (f g : ArithmeticFunction ℝ) {x : ℝ} (hx : 1 ≤ x) (c : ℝ) :
    (∫ u in (1:ℝ)..x, A f (x/u)*(c-A g u)/u) =
      c*B f x - ∑ j ∈ Ioc 0 ⌊x⌋₊,g j*B f (x/j) := by
  calc
    _ = ∫ u in (1:ℝ)..x, c*(A f (x/u)/u) - A f (x/u)*A g u/u := by
      apply intervalIntegral.integral_congr
      intro u _; ring
    _ = _ := by
      rw [intervalIntegral.integral_sub ((summatory_ii f (by norm_num) hx).const_mul _) (product_ii f g hx),
        intervalIntegral.integral_const_mul,summatory_integral f (by norm_num) hx,
        div_one,integral_mellin f g hx]
open GoldbachEulerKernel GoldbachAlternatingHarmonic GoldbachAlternatingCancellation
theorem alternating_identity {x : ℝ} (hx : 2 ≤ x) :
    Real.log 2*(B mobiusOverId x-1) =
      ∫ u in (1:ℝ)..x, A mobiusOverId (x/u)*(Real.log 2-S u)/u := by
  have h := error_integral mobiusOverId alternating (show 1 ≤ x by linarith) (Real.log 2)
  simp only [A_alternating,alternating_B_function hx] at h
  rw [h]
  ring
theorem alternating_integrable {x : ℝ} (hx : 1 ≤ x) :
    IntervalIntegrable (fun u => A mobiusOverId (x/u)*(Real.log 2-S u)/u) volume 1 x := by
  simpa only [A_alternating] using error_ii mobiusOverId alternating hx (Real.log 2)
end GoldbachAlternatingConvolution
end

section
namespace GoldbachFastScalar
open ArithmeticFunction GoldbachConvolution GoldbachEulerKernel GoldbachScalarCells
def scale : ℤ := 1000000000000000000
structure Box where
  aL : ℤ
  aU : ℤ
  bL : ℤ
  bU : ℤ
deriving DecidableEq, Repr
def Box.valid (s : Box) (n : ℕ) : Prop :=
  (s.aL:ℝ) ≤ scale * A mobiusOverId n ∧ scale * A mobiusOverId n ≤ s.aU ∧
  (s.bL:ℝ) ≤ scale * B mobiusOverId n ∧ scale * B mobiusOverId n ≤ s.bU
namespace GoldbachBundlePrivate22
private theorem floor_div_le (a b : ℤ) (hb : 0 < b) : ((a/b:ℤ):ℝ) ≤ (a:ℝ)/b := by
  apply (le_div_iff₀ (by exact_mod_cast hb)).mpr
  exact_mod_cast Int.ediv_mul_le a hb.ne'
end GoldbachBundlePrivate22
open GoldbachBundlePrivate22
theorem log_bounds (n : ℕ) (hn : 0<n) :
    2/(2*(n:ℝ)+1) ≤ Real.log (((n:ℝ)+1)/n) ∧
    Real.log (((n:ℝ)+1)/n) ≤ 2/(2*(n:ℝ)+1) + 1/(n:ℝ)^3 := by
  have h := log_step_bounds n 1 hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  let t := 2*(n:ℝ)+1
  have ht : 0 < t := by dsimp [t]; positivity
  have h3 : 3 ≤ t := by dsimp [t]; linarith
  have dpos : 0 < 1 - (1/t)^2 := by
    have ho : 1/t < 1 := (div_lt_one ht).mpr (by linarith)
    have hz : 0 ≤ 1/t := by positivity
    nlinarith [mul_pos (show 0 < 1-1/t by linarith) (show 0 < 1+1/t by linarith)]
  have lo : (logLow n 1 : ℝ) = 2/t := by
    simp [logLow,t, div_eq_mul_inv]
  have hi : (logHigh n 1 : ℝ) = 2/t + 2*((1/t)^3 / (1-(1/t)^2)) := by
    unfold logHigh
    push_cast
    rw [lo]
  rw [lo,hi] at h
  refine ⟨h.1,h.2.trans (add_le_add_right ?_ _)⟩
  have eq : 2*((1/t)^3/(1-(1/t)^2)) = 2/(t*(t^2-1)) := by
    have den : 0 < t^2-1 := by nlinarith [sq_nonneg (t-1)]
    apply (eq_div_iff (mul_pos ht den).ne').mpr
    rw [mul_div_assoc',div_mul_eq_mul_div]
    apply (div_eq_iff dpos.ne').mpr
    field_simp
  rw [eq]
  apply (div_le_div_iff₀ (by apply mul_pos ht; nlinarith [sq_nonneg (t-1)]) (by positivity)).mpr
  dsimp [t]
  nlinarith [pow_nonneg hp.le 3,sq_nonneg (n:ℝ)]
def lowerDelta (n : ℕ) (z : ℤ) : ℤ :=
  (2*z)/(2*(n:ℤ)+1) + min 0 z / (n:ℤ)^3
namespace GoldbachBundlePrivate22
private theorem lowerDelta_spec (n : ℕ) (hn : 0<n) (z : ℤ) :
    (lowerDelta n z : ℝ) ≤ (z:ℝ)*Real.log (((n:ℝ)+1)/n) := by
  obtain ⟨lo,hi⟩ := log_bounds n hn
  have hp : 0 < (n:ℤ) := by exact_mod_cast hn
  have a := floor_div_le (2*z) (2*(n:ℤ)+1) (by omega)
  have b := floor_div_le (min 0 z) ((n:ℤ)^3) (by positivity)
  unfold lowerDelta
  push_cast at a b ⊢
  by_cases hz : 0 ≤ z
  · have H := mul_le_mul_of_nonneg_left lo (show (0:ℝ)≤z by exact_mod_cast hz)
    have hh : min (0:ℤ) z = 0 := min_eq_left hz
    simp only [hh,Int.zero_ediv,Int.cast_zero,add_zero]
    simp only [div_eq_mul_inv] at a H ⊢
    linarith only [H,a]
  · have H := mul_le_mul_of_nonpos_left hi (show (z:ℝ) ≤ 0 by exact_mod_cast (le_of_not_ge hz))
    have hh : min (0:ℤ) z = z := min_eq_right (le_of_not_ge hz)
    simp only [hh] at b ⊢
    rw [min_eq_right (show (z:ℝ) ≤ 0 by exact_mod_cast (le_of_not_ge hz))] at b
    simp only [div_eq_mul_inv] at a b H ⊢
    linarith only [a,b,H]
end GoldbachBundlePrivate22
def advance (n : ℕ) (m : ℤ) (s : Box) : Box :=
  let d : ℤ := n+1
  ⟨s.aL + (scale*m)/d, s.aU - (-(scale*m))/d,
    s.bL + lowerDelta n s.aL, s.bU - lowerDelta n (-s.aU)⟩
theorem advance_valid (n : ℕ) (hn : 0 < n) (s : Box) (hs : s.valid n) :
    (advance n (moebius (n+1)) s).valid (n+1) := by
  obtain ⟨al,au,bl,bu⟩ := hs
  let m := moebius (n+1)
  have dp : (0:ℤ)<n+1 := by positivity
  have a := floor_div_le (scale*m) ((n:ℤ)+1) dp
  have b := floor_div_le (-(scale*m)) ((n:ℤ)+1) dp
  have c := lowerDelta_spec n hn s.aL
  have d := lowerDelta_spec n hn (-s.aU)
  have sign : 0 ≤ Real.log (((n:ℝ)+1)/n) :=
    Real.log_nonneg ((one_le_div (by exact_mod_cast hn : (0:ℝ)<n)).mpr (by linarith))
  have e := mul_le_mul_of_nonneg_right al sign
  have f := mul_le_mul_of_nonneg_right au sign
  unfold Box.valid advance
  simp only [Nat.cast_add, Nat.cast_one,A_step,B_step _ _ hn,mobiusOverId_apply]
  push_cast at a b c d ⊢
  dsimp [m] at a b
  simp only [div_eq_mul_inv] at a b c d e f ⊢
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [al,au,bl,bu,a,b,c,d,e,f]
def squareOK (n : ℕ) (z t : ℤ) : Bool := ((n:ℤ)+1)*z^2 ≤ t*scale^2
def cellOK (n : ℕ) (s w : Box) : Bool :=
  squareOK n s.aL 2 && squareOK n s.aU 2 &&
  squareOK n (s.bL-scale) 1 && squareOK n (s.bU-scale) 1 &&
  squareOK n (w.bL-scale) 1 && squareOK n (w.bU-scale) 1
namespace GoldbachBundlePrivate22
private theorem scaled_square {n : ℕ} {l r t : ℤ} {x : ℝ}
    (hl : (l:ℝ) ≤ scale*x) (hr : scale*x ≤ r)
    (a : squareOK n l t = true) (b : squareOK n r t = true) :
    ((n:ℝ)+1)*x^2 ≤ t := by
  simp only [squareOK,decide_eq_true_eq] at a b
  have al : ((n:ℝ)+1)*(l:ℝ)^2 ≤ (t:ℝ)*(scale:ℝ)^2 := by exact_mod_cast a
  have ar : ((n:ℝ)+1)*(r:ℝ)^2 ≤ (t:ℝ)*(scale:ℝ)^2 := by exact_mod_cast b
  have S : (0:ℝ)<scale := by norm_num [scale]
  have H : ((n:ℝ)+1)*((scale:ℝ)*x)^2 ≤ (t:ℝ)*(scale:ℝ)^2 := by
    by_cases hx : 0 ≤ (scale:ℝ)*x
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hr 2) (by positivity)).trans ar
    · have h := pow_le_pow_left₀ (neg_nonneg.mpr (le_of_not_ge hx)) (neg_le_neg hl) 2
      exact (mul_le_mul_of_nonneg_left (by nlinarith : ((scale:ℝ)*x)^2 ≤ (l:ℝ)^2)
        (by positivity)).trans al
  apply (mul_le_mul_iff_left₀ (show (0:ℝ)<(scale:ℝ)^2 by positivity)).mp
  linarith only [H]
end GoldbachBundlePrivate22
theorem cellOK_sound {n : ℕ} (hn : 0<n) {s w : Box} (hs : s.valid n)
    (hw : w.valid (n+1)) (ok : cellOK n s w = true) {y : ℝ}
    (hy : n ≤ y) (hy' : y < n+1) : Real.sqrt y * |A mobiusOverId y| ≤ Real.sqrt 2 ∧
    Real.sqrt y * |B mobiusOverId y-1| ≤ 1 := by
  simp only [cellOK,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := ok
  obtain ⟨al,au,bl,bu⟩ := hs
  obtain ⟨_,_,cl,cu⟩ := hw
  push_cast at cl cu
  apply scalarCell _ n hn hy hy'
  · exact_mod_cast (scaled_square al au a b)
  · simpa only [Int.cast_one] using (scaled_square (x := B mobiusOverId n-1)
      (by push_cast; linarith) (by push_cast; linarith) c d)
  · simpa only [Int.cast_one] using (scaled_square (x := B mobiusOverId (n+1)-1)
      (by push_cast; linarith) (by push_cast; linarith) e f)
def run (mu : ℕ → ℤ) : ℕ → ℕ → Box → Option Box
  | 0, _, s => some s
  | len+1, n, s =>
      let w := advance n (mu (n+1)) s
      if cellOK n s w then run mu len (n+1) w else none
theorem run_sound (mu : ℕ → ℤ) (len n : ℕ) (s w : Box) (hn : 0<n) (hs : s.valid n)
    (hm : ∀ j, n<j → j≤n+len → mu j = moebius j) (cert : run mu len n s = some w) :
    w.valid (n+len) ∧ ∀ y : ℝ, n ≤ y → y < (n:ℝ)+len →
      Real.sqrt y * |A mobiusOverId y| ≤ Real.sqrt 2 ∧ Real.sqrt y * |B mobiusOverId y-1| ≤ 1 := by
  induction len generalizing n s with
  | zero =>
    simp only [run,Option.some.injEq] at cert
    subst w
    refine ⟨by simpa using hs,?_⟩
    intro y lo hi
    push_cast at hi
    linarith
  | succ k ih =>
    simp only [run] at cert
    split at cert <;> rename_i h
    · have hmu := hm (n+1) (by omega) (by omega)
      have hw : (advance n (mu (n+1)) s).valid (n+1) := by
        rw [hmu]
        exact advance_valid n hn s hs
      obtain ⟨endValid,tail⟩ := ih (n+1) _ (by omega) hw
        (fun j hj hj' => hm j (by omega) (by omega)) cert
      refine ⟨by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using endValid,?_⟩
      intro y lo hi
      push_cast at hi
      by_cases first : y < (n:ℝ)+1
      · exact cellOK_sound hn hs hw h lo first
      · exact tail y (by push_cast; linarith) (by push_cast; linarith)
    · contradiction
theorem advance_widths (n : ℕ) (hn : 0<n) (m : ℤ) (s : Box) (ord : s.aL ≤ s.aU) :
    s.aU-s.aL ≤ (advance n m s).aU-(advance n m s).aL ∧
    s.bU-s.bL ≤ (advance n m s).bU-(advance n m s).bL := by
  have dp : (0:ℤ)<n+1 := by positivity
  have a := floor_div_le (scale*m) ((n:ℤ)+1) dp
  have b := floor_div_le (-(scale*m)) ((n:ℤ)+1) dp
  have c := lowerDelta_spec n hn s.aL
  have d := lowerDelta_spec n hn (-s.aU)
  have sign : 0 ≤ Real.log (((n:ℝ)+1)/n) :=
    Real.log_nonneg ((one_le_div (by exact_mod_cast hn : (0:ℝ)<n)).mpr (by linarith))
  have o : (s.aL:ℝ) ≤ (s.aU:ℝ) := by exact_mod_cast ord
  have e := mul_le_mul_of_nonneg_right o sign
  push_cast at a b c d
  unfold advance
  constructor <;> apply (Int.cast_le (R:=ℝ)).mp <;> push_cast
  · simp only [div_eq_mul_inv] at a b
    linarith only [a,b]
  · linarith only [c,d,e]
theorem run_widths (mu : ℕ → ℤ) (len n : ℕ) (s w : Box) (hn : 0<n) (ho : s.aL ≤ s.aU)
    (cert : run mu len n s = some w) :
    s.aU-s.aL ≤ w.aU-w.aL ∧ s.bU-s.bL ≤ w.bU-w.bL := by
  induction len generalizing n s with
  | zero =>
    simp only [run,Option.some.injEq] at cert
    subst w
    exact ⟨le_rfl,le_rfl⟩
  | succ k ih =>
    simp only [run] at cert
    split at cert
    · have a := advance_widths n hn (mu (n+1)) s ho
      have h := ih (n+1) _ (by omega) (by linarith only [a.1,ho]) cert
      exact ⟨a.1.trans h.1,a.2.trans h.2⟩
    · contradiction
theorem run_append (mu : ℕ → ℤ) (len rest n : ℕ) (s : Box) :
    run mu (len+rest) n s = (run mu len n s).bind (run mu rest (n+len)) := by
  induction len generalizing n s with
  | zero => simp [run]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [run]
    split <;> rename_i h
    · simpa [h,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
        ih (n+1) (advance n (mu (n+1)) s)
    · simp
theorem width_le_end_of_prefix (mu : ℕ → ℤ) (n k len : ℕ) (s mid w : Box)
    (hn : 0<n) (ho : s.aL ≤ s.aU) (hk : k≤len)
    (pref : run mu k n s = some mid) (cert : run mu len n s = some w) :
    mid.aU-mid.aL ≤ w.aU-w.aL ∧ mid.bU-mid.bL ≤ w.bU-w.bL := by
  have hsplit : k+(len-k)=len := by omega
  rw [← hsplit,run_append,pref] at cert
  have initial := run_widths mu k n s mid hn ho pref
  exact run_widths mu (len-k) (n+k) mid w (by omega) (by linarith only [initial.1,ho]) cert
end GoldbachFastScalar
end

section
namespace GoldbachScalarCheck
open GoldbachConvolution GoldbachScalarCells GoldbachEulerKernel ArithmeticFunction
def muWeight (n : ℕ) : ℚ := (moebius n : ℤ) / (n:ℚ)
namespace GoldbachBundlePrivate23
private theorem cast_weight (n : ℕ) : (muWeight n : ℝ) = mobiusOverId n := by
  simp [muWeight, mobiusOverId, twist]
end GoldbachBundlePrivate23
open GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
private theorem weight_one : mobiusOverId 1 = 1 := by simp [mobiusOverId,twist]
end GoldbachBundlePrivate23
def scale : ℚ := 100000000000000
def down (x : ℚ) : ℚ := (⌊x*scale⌋:ℤ)/scale
def up (x : ℚ) : ℚ := (⌈x*scale⌉:ℤ)/scale
namespace GoldbachBundlePrivate23
private theorem down_le (x : ℚ) : down x ≤ x := by
  apply (div_le_iff₀ (by decide : (0:ℚ)<scale)).mpr
  exact Int.floor_le _
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
private theorem le_up (x : ℚ) : x ≤ up x := by
  apply (le_div_iff₀ (by decide : (0:ℚ)<scale)).mpr
  exact Int.le_ceil _
end GoldbachBundlePrivate23
structure Box where
  aL : ℚ
  aU : ℚ
  bL : ℚ
  bU : ℚ
deriving DecidableEq
def Box.valid (s : Box) (n : ℕ) : Prop :=
  (s.aL:ℝ) ≤ A mobiusOverId n ∧ A mobiusOverId n ≤ (s.aU:ℝ) ∧
    (s.bL:ℝ) ≤ B mobiusOverId n ∧ B mobiusOverId n ≤ (s.bU:ℝ)
def terms (n : ℕ) := if n < 16 then 12 else if n < 512 then 4 else 2
def advance (n : ℕ) (s : Box) : Box :=
  let m := muWeight (n+1)
  let lo := logLow n (terms n)
  let hi := logHigh n (terms n)
  ⟨down (s.aL+m), up (s.aU+m), down (s.bL+min (s.aL*lo) (s.aL*hi)),
   up (s.bU+max (s.aU*lo) (s.aU*hi))⟩
namespace GoldbachBundlePrivate23
private theorem cast_down (x : ℚ) : (down x : ℝ) ≤ (x : ℝ) := (Rat.cast_le (K:=ℝ)).2 (down_le x)
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
private theorem cast_up (x : ℚ) : (x : ℝ) ≤ (up x : ℝ) := (Rat.cast_le (K:=ℝ)).2 (le_up x)
end GoldbachBundlePrivate23
theorem advance_valid {n : ℕ} (hn : 0<n) (s : Box) (h : s.valid n) :
    (advance n s).valid (n+1) := by
  obtain ⟨a,b,c,d⟩ := h
  simp only [Box.valid,advance,Nat.cast_add,Nat.cast_one,A_step,B_step _ _ hn]
  obtain ⟨l,r⟩ := log_step_bounds n (terms n) hn
  have logN : 0 ≤ Real.log (((n:ℝ)+1)/n) :=
    Real.log_nonneg ((one_le_div (by exact_mod_cast hn : (0:ℝ)<n)).mpr (by linarith))
  refine ⟨(cast_down _).trans ?_, le_trans ?_ (cast_up _),
    (cast_down _).trans ?_, le_trans ?_ (cast_up _)⟩
  · push_cast; rw [cast_weight]; linarith
  · push_cast; rw [cast_weight]; linarith
  · push_cast
    apply add_le_add c
    apply le_trans _ (mul_le_mul_of_nonneg_right a logN)
    rcases le_total (0:ℝ) (s.aL:ℝ) with h|h
    · exact (min_le_left ..).trans (mul_le_mul_of_nonneg_left l h)
    · exact (min_le_right ..).trans (mul_le_mul_of_nonpos_left r h)
  · push_cast
    apply add_le_add d
    apply le_trans (mul_le_mul_of_nonneg_right b logN) _
    rcases le_total (0:ℝ) (s.aU:ℝ) with h|h
    · exact (mul_le_mul_of_nonneg_left r h).trans (le_max_right ..)
    · exact (mul_le_mul_of_nonpos_left l h).trans (le_max_left ..)
def initial : Box := ⟨1,1,0,0⟩
theorem initial_valid : initial.valid 1 := by
  have H : Finset.Ioc 0 1 = ({1}:Finset ℕ) := by decide
  simp [Box.valid,initial,A,B,H]
def state : ℕ → Box
  | 0 => initial
  | k+1 => advance (k+1) (state k)
theorem state_valid (k : ℕ) : (state k).valid (k+1) := by
  induction k with
  | zero => exact initial_valid
  | succ k ih => exact advance_valid (by omega) _ ih
def squaredOK (z v : ℚ) (n : ℕ) : Bool := decide (((n:ℚ)+1)*z^2 ≤ v)
def cellOK (n : ℕ) (s w : Box) : Bool :=
  squaredOK s.aL 2 n && squaredOK s.aU 2 n &&
  squaredOK (s.bL-1) 1 n && squaredOK (s.bU-1) 1 n &&
  squaredOK (w.bL-1) 1 n && squaredOK (w.bU-1) 1 n
namespace GoldbachBundlePrivate23
private theorem box_square {n : ℕ} {x T : ℝ} {l r : ℝ} (hl : l ≤ x) (hr : x ≤ r)
    (a : ((n:ℝ)+1)*l^2 ≤ T) (b : ((n:ℝ)+1)*r^2 ≤ T) : ((n:ℝ)+1)*x^2 ≤ T := by
  by_cases hx : 0 ≤ x
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hr 2) (by positivity)).trans b
  · have z := pow_le_pow_left₀ (neg_nonneg.mpr (le_of_not_ge hx)) (neg_le_neg hl) 2
    exact (mul_le_mul_of_nonneg_left (by nlinarith : x^2 ≤ l^2) (by positivity)).trans a
end GoldbachBundlePrivate23
theorem cellOK_sound {n : ℕ} (hn : 0<n) {s w : Box} (hs : s.valid n)
    (hw : w.valid (n+1)) (ok : cellOK n s w = true) {y : ℝ}
    (hy : n ≤ y) (hy' : y < n+1) : Real.sqrt y * |A mobiusOverId y| ≤ Real.sqrt 2 ∧
    Real.sqrt y * |B mobiusOverId y-1| ≤ 1 := by
  simp only [cellOK,Bool.and_eq_true,squaredOK,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := ok
  obtain ⟨aL,aR,bL,bR⟩ := hs
  obtain ⟨_,_,dL,dR⟩ := hw
  push_cast at dL dR
  apply scalarCell _ n hn hy hy'
  · apply box_square aL aR <;> first | simpa using (Rat.cast_le (K:=ℝ)).2 a | simpa using (Rat.cast_le (K:=ℝ)).2 b
  · apply box_square (sub_le_sub_right bL 1) (sub_le_sub_right bR 1) <;> first | simpa using (Rat.cast_le (K:=ℝ)).2 c | simpa using (Rat.cast_le (K:=ℝ)).2 d
  · apply box_square (sub_le_sub_right dL 1) (sub_le_sub_right dR 1) <;> first | simpa using (Rat.cast_le (K:=ℝ)).2 e | simpa using (Rat.cast_le (K:=ℝ)).2 f
def run : ℕ → ℕ → Box → Bool
  | 0, _, _ => true
  | len+1, n, s =>
      let w := advance n s
      cellOK n s w && run len (n+1) w
theorem run_sound (len n : ℕ) (s : Box) (hn : 0<n) (h : s.valid n) (ok : run len n s = true)
    {y : ℝ} (lo : n ≤ y) (hi : y < (n:ℝ)+len) :
    Real.sqrt y * |A mobiusOverId y| ≤ Real.sqrt 2 ∧ Real.sqrt y * |B mobiusOverId y-1| ≤ 1 := by
  induction len generalizing n s with
  | zero => push_cast at hi; linarith
  | succ k ih =>
    simp only [run,Bool.and_eq_true] at ok
    push_cast at hi
    have hv := advance_valid hn s h
    by_cases hy : y < (n:ℝ)+1
    · exact cellOK_sound hn h hv ok.1 lo hy
    · exact ih (n+1) _ (by omega) hv ok.2 (by push_cast; linarith) (by push_cast; linarith)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem firstRange {y : ℝ} (hy : 0<y) (hi : y<1026) :
    Real.sqrt y * |A mobiusOverId y| ≤ Real.sqrt 2 ∧ Real.sqrt y * |B mobiusOverId y-1| ≤ 1 := by
  by_cases h : y<2
  · exact scalar_initial _ weight_one hy h
  · have cert : run 1024 2 (state 1) = true := by decide +kernel
    exact run_sound 1024 2 _ (by decide) (state_valid 1) cert (by push_cast; linarith) (by push_cast; linarith)
end GoldbachScalarCheck
end

section
namespace GoldbachNumerator
open Finset Filter GoldbachEulerKernel
open GoldbachMomentProducts hiding massFactor
open GoldbachEulerProduct hiding mass_eq
namespace GoldbachBundlePrivate24
private theorem large (p : ℕ) (_hp : 1024 < p) :
    GoldbachEulerMoment.b (1/38:ℝ) p ≤ max (GoldbachPrimeTail.absent p) (GoldbachPrimeTail.present p) :=
  le_max_right ..
end GoldbachBundlePrivate24
open GoldbachBundlePrivate24
theorem prefix_bound (n N : ℕ) (he : Even n) (hn : n ≠ 0) (hN : 1025 ≤ N) :
    (∏ p ∈ N.primesBelow, momentFactor n p) ≤
      V n * (n:ℝ)^(1/38:ℝ) * ∏ p ∈ N.primesBelow, massFactor n p :=
  GoldbachEulerMoment.prefix_bound (by norm_num : (0:ℝ) ≤ 1/38) large n N he hn hN
theorem numerator (n : ℕ) (he : Even n) (hn : n ≠ 0) :
    (∑' k : ℕ, |kernel n (k+1)| * Real.sqrt ((k:ℝ)+1)) ≤
      V n * (n:ℝ)^(1/38:ℝ) * ∑' k : ℕ, kernel n (k+1) :=
  GoldbachEulerMoment.numerator (by norm_num : (0:ℝ) ≤ 1/38) large n he hn
end GoldbachNumerator
end

section
namespace GoldbachAbsoluteMass
open Finset Filter GoldbachEulerKernel GoldbachEulerProduct
noncomputable def absKernel (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => |kernel n d|, by simp⟩
namespace GoldbachBundlePrivate25
private theorem abs_mult (n : ℕ) : (absKernel n).IsMultiplicative := by
  constructor
  · change |kernel n 1| = 1
    simp [(kernel_multiplicative n).map_one]
  intro a b hab
  change |kernel n (a*b)| = |kernel n a| * |kernel n b|
  rw [(kernel_multiplicative n).map_mul_of_coprime hab,abs_mul]
end GoldbachBundlePrivate25
open GoldbachBundlePrivate25
noncomputable def absFactor (n p : ℕ) : ℝ := 1 + |coeff n p|/((p:ℝ)-1)
theorem local_abs (n p : ℕ) (hp : p.Prime) :
    HasSum (fun e : ℕ => absKernel n (p^e)) (absFactor n p) := by
  apply geometricFactor _ _ _ (by exact_mod_cast hp.one_lt)
  · change |kernel n (p^0)| = 1
    simp [(kernel_multiplicative n).map_one]
  · intro k
    change |kernel n (p^(k+1))| = _
    rw [kernel_power n p k hp, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((p:ℝ)⁻¹)^(k+1))]
theorem absolute_hasProd (n : ℕ) (hn : n ≠ 0) :
    HasProd (fun p : Nat.Primes => absFactor n p) (∑' k : ℕ, |kernel n (k+1)|) := by
  have hs : Summable (absKernel n) := summable_abs_kernel n hn
  have ht := (abs_mult n).eulerProduct_hasProd hs.norm
  have hu := hs.tsum_eq_zero_add
  change (∑' k, absKernel n k) = absKernel n 0 + ∑' k, |kernel n (k+1)| at hu
  simp only [ArithmeticFunction.map_zero, zero_add] at hu
  rw [← hu]
  have eqfun : (fun p : Nat.Primes => ∑' e : ℕ, absKernel n ((p:ℕ)^e)) = fun p : Nat.Primes => absFactor n p :=
    funext fun p : Nat.Primes => (local_abs n p p.2).tsum_eq
  rwa [eqfun] at ht
namespace GoldbachBundlePrivate25
private theorem local_bound (n p : ℕ) (he : Even n) (hp : p.Prime) :
    absFactor n p * (GoldbachMass.baseFactor p)^2 ≤
      massFactor n p * (if p = 2 then (4:ℝ) else 1) := by
  by_cases eq : p = 2
  · subst p
    norm_num [absFactor,coeff,massFactor,GoldbachMass.baseFactor,even_iff_two_dvd.mp he]
  have h2 : (2:ℝ)<p := by exact_mod_cast (show 2 < p by have := hp.two_le; omega)
  have pos : 0 < (p:ℝ)-1 := by linarith
  let u : ℝ := 1/((p:ℝ)-1)^2
  have hu : 0 ≤ u := by unfold u; positivity
  have hu1 : u < 1 := by
    apply (div_lt_one (by positivity)).mpr
    nlinarith [sq_nonneg ((p:ℝ)-2)]
  by_cases hd : p ∣ n
  · have hm := mass_eq n p hp
    simp only [massFactor, coeff, if_pos hd] at hm
    simp only [absFactor,coeff,if_pos hd,abs_one,massFactor,GoldbachMass.baseFactor,if_neg eq,mul_one]
    rw [hm]
    change (p:ℝ)/(p-1)*(1-u)^2 ≤ _
    have hpow := mul_le_mul_of_nonneg_right hu (show 0≤1-u by linarith)
    have hunit : (1-u)^2 ≤ 1 := by nlinarith
    exact mul_le_of_le_one_right (by positivity) hunit
  · simp only [absFactor, coeff, if_neg hd, GoldbachMass.baseFactor,if_neg eq,
      abs_div, abs_neg,abs_one,abs_of_pos pos, massFactor, mul_one,div_div,←sq]
    change (1+u)*(1-u)^2 ≤ 1-u
    nlinarith [mul_nonneg (sq_nonneg u) (show 0≤1-u by linarith)]
end GoldbachBundlePrivate25
namespace GoldbachBundlePrivate25
private noncomputable def pref (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∏ p ∈ range (2*N+3), (if p.Prime then f p else 1)
end GoldbachBundlePrivate25
namespace GoldbachBundlePrivate25
private theorem pref_tendsto {f : ℕ → ℝ} {x : ℝ} (h : HasProd (fun p : Nat.Primes => f p) x) :
    Tendsto (pref f) atTop (nhds x) := by
  have hNat := (Nat.Primes.hasProd_iff_hasProd_ite f).mp h
  exact hNat.tendsto_prod_nat.comp (tendsto_atTop_atTop.mpr (fun b => ⟨b,fun x hx => by omega⟩) :
    Tendsto (fun x : ℕ => 2*x+3) atTop atTop)
end GoldbachBundlePrivate25
namespace GoldbachBundlePrivate25
private theorem pref_bound (n N : ℕ) (he : Even n) (hN : 1 ≤ N) :
    pref (absFactor n) N * pref GoldbachMass.baseFactor N ^ 2 ≤ (15/4)*pref (massFactor n) N := by
  let S := range (2*N+3)
  let w (p : ℕ) : ℝ := if p.Prime then absFactor n p else 1
  let b (p : ℕ) : ℝ := if p.Prime then GoldbachMass.baseFactor p else 1
  let h (p : ℕ) : ℝ := if p.Prime then massFactor n p else 1
  let c (p : ℕ) : ℝ := (if p=2 then 4 else 1)*(if p=3 then 15/16 else 1)
  have hlocal (p : ℕ) : w p * (b p)^2 ≤ c p*h p := by
    by_cases p3 : p=3
    · subst p
      by_cases d : 3 ∣ n <;>
        norm_num [c,w,b,h,absFactor,coeff,massFactor,GoldbachMass.baseFactor,d,Nat.prime_three]
    dsimp only [c]
    rw [if_neg p3,mul_one]
    by_cases hp : p.Prime
    · simpa [w,b,h,hp,mul_comm] using local_bound n p he hp
    · have ne : p ≠ 2 := fun eq => hp (eq ▸ Nat.prime_two)
      simp [w,b,h,hp,ne]
  have wpos (p) : 0 ≤ w p := by
    unfold w
    split_ifs with hp
    · have : (1:ℝ) < p := by exact_mod_cast hp.one_lt
      unfold absFactor
      positivity
    · norm_num
  have step := prod_le_prod (s:=S)
    (fun p _ => mul_nonneg (wpos p) (sq_nonneg (b p))) (fun p _ => hlocal p)
  rw [prod_mul_distrib,prod_pow,prod_mul_distrib] at step
  have d2 : 2 ∈ S := by simp [S]
  have d3 : 3 ∈ S := by change 3 ∈ range (2*N+3);exact mem_range.mpr (by omega)
  have delta : (∏ p ∈ S, c p) = 15/4 := by
    unfold c
    rw [prod_mul_distrib]
    simp [d2,d3]; norm_num
  rw [delta] at step
  exact step
end GoldbachBundlePrivate25
theorem absolute_scaled_le_fifteen_fourths (n : ℕ) (hn : n ≠ 0) (he : Even n) :
    (∑' k : ℕ, |kernel n (k+1)|)*(131/100 : ℝ)^2 ≤ (15/4) * ∑' k : ℕ, kernel n (k+1) := by
  have hW := pref_tendsto (absolute_hasProd n hn)
  have hH := pref_tendsto (mass_hasProd n hn)
  obtain ⟨H₀,hl,hlim⟩ := GoldbachSingularSeries.exists_limit
  have hb : Tendsto (pref GoldbachMass.baseFactor) atTop (nhds H₀) := by
    exact hlim.congr (fun N => (GoldbachMass.base_prefix N).symm)
  have dom := le_of_tendsto_of_tendsto (hW.mul (hb.pow 2)) (hH.const_mul (15/4))
    ((eventually_ge_atTop 1).mono (fun N hN => pref_bound n N he hN))
  have w0 : 0 ≤ ∑' k : ℕ, |kernel n (k+1)| := tsum_nonneg (fun _ => abs_nonneg _)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hl 2) w0).trans dom
theorem absolute_scaled_le_four (n : ℕ) (hn : n ≠ 0) (he : Even n) :
    (∑' k : ℕ, |kernel n (k+1)|)*(131/100 : ℝ)^2 ≤ 4 * ∑' k : ℕ, kernel n (k+1) := by
  exact (absolute_scaled_le_fifteen_fourths n hn he).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (le_trans zero_le_one (GoldbachMass.kernel_mass_gt_one hn he).le))
theorem absolute_le_four (n : ℕ) (hn : n ≠ 0) (he : Even n) :
    (∑' k : ℕ, |kernel n (k+1)|) ≤ 4 * ∑' k : ℕ, kernel n (k+1) := by
  apply le_trans _ (absolute_scaled_le_four n hn he)
  exact le_mul_of_one_le_right (tsum_nonneg (fun _ => abs_nonneg _)) (by norm_num)
theorem absolute_le_ten_margin (n : ℕ) (hn : n ≠ 0) (he : Even n) :
    (∑' k : ℕ, |kernel n (k+1)|) ≤ 10*((∑' k : ℕ, kernel n (k+1))-1) := by
  have h := GoldbachMass.kernel_inverse_le hn he ∅ (empty_subset _)
  simp only [prod_empty,mul_one] at h
  have hH := GoldbachMass.kernel_mass_gt_one hn he
  rw [←one_div, div_le_iff₀ (by linarith)] at h
  linarith [absolute_scaled_le_four n hn he]
theorem absolute_le_margin (n : ℕ) (hn : n ≠ 0) (he : Even n) :
    (∑' k : ℕ, |kernel n (k+1)|) ≤ 17*((∑' k : ℕ, kernel n (k+1))-1) := by
  linarith [absolute_le_ten_margin n hn he,GoldbachMass.kernel_mass_gt_one hn he]
end GoldbachAbsoluteMass
end

section
namespace GoldbachNumerator50
open Finset Filter GoldbachEulerKernel
open GoldbachMomentProducts hiding massFactor b selected V
open GoldbachMoment50
open GoldbachEulerProduct hiding mass_eq
namespace GoldbachBundlePrivate26
private theorem present_le_absent (p : ℕ) (hp : 1024 < p) :
    b p ≤ GoldbachPrimeTail.absent p := by
  have hx : (1024:ℝ) ≤ p := by exact_mod_cast hp.le
  have hs : 32 ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (by linarith)
  have xp : 0 < (p:ℝ) := by linarith
  have hr : 33/32 ≤ (p:ℝ)^((50:ℝ)⁻¹) := by
    apply (Real.le_rpow_inv_iff_of_pos (by norm_num) xp.le (by norm_num)).mpr
    exact le_trans (by norm_num : (33/32:ℝ)^(50:ℝ) ≤ 1024) hx
  have hb : b p ≤ 1 := by
    apply (div_le_one (Real.rpow_pos_of_pos xp _)).mpr
    rw [one_div (50:ℝ)]
    apply le_trans _ hr
    have := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<32) hs
    linarith
  apply hb.trans
  unfold GoldbachPrimeTail.absent
  have hsq : 1 < ((p:ℝ)-1)^2 := by nlinarith [sq_nonneg ((p:ℝ)-2)]
  have hspos : 0 < (p:ℝ)-1 := by linarith
  have hden := sub_pos.mpr ((div_lt_one (sq_pos_of_pos hspos)).mpr hsq)
  apply (le_div_iff₀ hden).mpr
  have ha := one_div_nonneg.mpr (mul_pos hspos (show 0 < Real.sqrt p-1 by linarith)).le
  have hb := one_div_nonneg.mpr (sq_nonneg ((p:ℝ)-1))
  linarith
end GoldbachBundlePrivate26
open GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
private theorem large (p : ℕ) (hp : 1024 < p) :
    GoldbachEulerMoment.b (1/50:ℝ) p ≤ max (GoldbachPrimeTail.absent p) (GoldbachPrimeTail.present p) :=
  (present_le_absent p hp).trans (le_max_left ..)
end GoldbachBundlePrivate26
theorem prefix_bound (n N : ℕ) (he : Even n) (hn : n ≠ 0) (hN : 1025 ≤ N) :
    (∏ p ∈ N.primesBelow, momentFactor n p) ≤
      V n * (n:ℝ)^(1/50:ℝ) * ∏ p ∈ N.primesBelow, massFactor n p :=
  GoldbachEulerMoment.prefix_bound (by norm_num : (0:ℝ) ≤ 1/50) large n N he hn hN
theorem numerator (n : ℕ) (he : Even n) (hn : n ≠ 0) :
    (∑' k : ℕ, |kernel n (k+1)| * Real.sqrt ((k:ℝ)+1)) ≤
      V n * (n:ℝ)^(1/50:ℝ) * ∑' k : ℕ, kernel n (k+1) :=
  GoldbachEulerMoment.numerator (by norm_num : (0:ℝ) ≤ 1/50) large n he hn
end GoldbachNumerator50
end

section
namespace GoldbachFastScalar
open GoldbachConvolution GoldbachEulerKernel ArithmeticFunction
def seed128 : Box := ⟨-569080356460000,-569080355720000,
    999458083382510000,999458083387090000⟩
set_option maxRecDepth 200000 in
set_option maxHeartbeats 10000000 in
theorem seed128_valid : seed128.valid 128 := by
  let s := GoldbachScalarCheck.state 127
  have hs : s.valid 128 := GoldbachScalarCheck.state_valid 127
  obtain ⟨al,au,bl,bu⟩ := hs
  have hs' : (seed128.aL:ℚ) = scale*s.aL ∧ (seed128.aU:ℚ) = scale*s.aU ∧
    (seed128.bL:ℚ) = scale*s.bL ∧ (seed128.bU:ℚ) = scale*s.bU := by decide +kernel
  obtain ⟨a,b,c,d⟩ := hs'
  have ar : (seed128.aL:ℝ) = scale*(s.aL:ℝ) := by exact_mod_cast a
  have br : (seed128.aU:ℝ) = scale*(s.aU:ℝ) := by exact_mod_cast b
  have cr : (seed128.bL:ℝ) = scale*(s.bL:ℝ) := by exact_mod_cast c
  have dr : (seed128.bU:ℝ) = scale*(s.bU:ℝ) := by exact_mod_cast d
  have S : (0:ℝ) ≤ scale := by norm_num [scale]
  unfold Box.valid
  rw [ar,br,cr,dr]
  exact ⟨mul_le_mul_of_nonneg_left al S,mul_le_mul_of_nonneg_left au S,
    mul_le_mul_of_nonneg_left bl S,mul_le_mul_of_nonneg_left bu S⟩
def at2048 : Box := ⟨4274394040271142,4274394041012309,
    999865923668711330,999866190525670693⟩
set_option maxRecDepth 500000 in
set_option maxHeartbeats 20000000 in
theorem cert2048 : run moebius 1920 128 seed128 = some at2048 := by decide +kernel
def Checked (n finish : ℕ) (s : Box) : Prop :=
  s.valid finish ∧ ∀ y : ℝ, n ≤ y → y < finish →
    Real.sqrt y * |A mobiusOverId y| ≤ Real.sqrt 2 ∧ Real.sqrt y * |B mobiusOverId y-1| ≤ 1
theorem verified2048 : Checked 128 2048 at2048 := by
  unfold Checked
  convert run_sound moebius 1920 128 seed128 at2048 (by decide)
    seed128_valid (fun _ _ _ => rfl) cert2048 using 1
  norm_num
def at4096 : Box := ⟨-4117006692432617,-4117006691690204,
    1000047204649171219,1000047471776394196⟩
set_option maxRecDepth 500000 in
set_option maxHeartbeats 30000000 in
theorem cert4096 : run moebius 2048 2048 at2048 = some at4096 := by decide +kernel
theorem verified4096 : Checked 2048 4096 at4096 := by
  unfold Checked
  convert run_sound moebius 2048 2048 at2048 at4096 (by decide)
    verified2048.1 (fun _ _ _ => rfl) cert4096 using 1
  norm_num
theorem first4096 {y : ℝ} (hy : 0<y) (hi : y<4096) :
    Real.sqrt y * |A mobiusOverId y| ≤ Real.sqrt 2 ∧ Real.sqrt y * |B mobiusOverId y-1| ≤ 1 := by
  by_cases h : y<128
  · exact GoldbachScalarCheck.firstRange hy (by linarith)
  by_cases k : y<2048
  · exact verified2048.2 y (by norm_num; linarith) (by norm_num; linarith)
  · exact verified4096.2 y (by norm_num; linarith) (by norm_num; linarith)
def Prefix (n : ℕ) (s : Box) : Prop :=
  s.valid n ∧ ∀ y : ℝ, 0 < y → y < n →
    Real.sqrt y * |A mobiusOverId y| ≤ Real.sqrt 2 ∧ Real.sqrt y * |B mobiusOverId y-1| ≤ 1
theorem prefix4096 : Prefix 4096 at4096 := ⟨verified4096.1, fun _ => first4096⟩
theorem extendPrefix (mu : ℕ → ℤ) (n len finish : ℕ) (s w : Box) (hn : 0<n)
    (he : n+len=finish) (h : Prefix n s)
    (hm : ∀ j, n<j → j ≤ finish → mu j = moebius j)
    (cert : run mu len n s = some w) : Prefix finish w := by
  subst finish
  obtain ⟨endValid,interval⟩ := run_sound mu len n s w hn h.1 hm cert
  refine ⟨endValid,?_⟩
  intro y hy hi
  by_cases lo : y < n
  · exact h.2 y hy lo
  · exact interval y (le_of_not_gt lo) (by simpa using hi)
end GoldbachFastScalar
end

section
namespace GoldbachMiddle
open Finset ArithmeticFunction GoldbachEulerKernel GoldbachMomentProducts
open GoldbachCutoff GoldbachConvolution
noncomputable def H (n : ℕ) : ℝ := ∑' k : ℕ, kernel n (k+1)
noncomputable def J (n : ℕ) : ℝ := ∑' k : ℕ, |kernel n (k+1)| * Real.sqrt ((k:ℝ)+1)
theorem moment_n (n : ℕ) (hn : n ≠ 0) (he : Even n) :
    J n ≤ (H n-1)*38*(n:ℝ)^(1/38:ℝ) := by
  have h1 : 1 < H n := GoldbachMass.kernel_mass_gt_one hn he
  have h0 : 0 < H n := by linarith
  have hu : (H n)⁻¹ ≤ U n := GoldbachMass.kernel_inverse_le_U hn he
  have hv := normalized_margin n
  have vh : V n < 38*(1-(H n)⁻¹) := by linarith
  have mul := mul_lt_mul_of_pos_right vh h0
  have id : 38*(1-(H n)⁻¹)*H n = (H n-1)*38 := by
    field_simp [h0.ne']
  rw [id] at mul
  have raw : J n ≤ V n*(n:ℝ)^(1/38:ℝ)*H n := GoldbachNumerator.numerator n he hn
  calc
    _ ≤ _ := raw
    _ = V n*H n*(n:ℝ)^(1/38:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right mul.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
theorem weight_le_cutoff (n : ℕ) (hn : n ≠ 0) :
    (n:ℝ)^(1/38:ℝ) ≤ ((cutoff n:ℝ)+1)^(4/57:ℝ) := by
  have key : (n:ℝ)^3 ≤ ((cutoff n:ℝ)+1)^8 := by
    exact_mod_cast (cube_lt n (Nat.pos_of_ne_zero hn)).le
  have hm := Real.rpow_le_rpow (by positivity : 0 ≤ (n:ℝ)^3) key (by norm_num : 0 ≤ (1/114:ℝ))
  rw [← Real.rpow_natCast (n:ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg _),
      ← Real.rpow_natCast ((cutoff n:ℝ)+1) 8, ← Real.rpow_mul (by positivity)] at hm
  norm_num at hm ⊢
  exact hm
theorem moment_cutoff (n : ℕ) (hn : n ≠ 0) (he : Even n) :
    J n ≤ (H n-1)*38*((cutoff n:ℝ)+1)^(4/57:ℝ) := by
  have h1 : 1 < H n := GoldbachMass.kernel_mass_gt_one hn he
  exact (moment_n n hn he).trans (mul_le_mul_of_nonneg_left (weight_le_cutoff n hn) (by positivity))
theorem middle_of_scalar (n : ℕ) (hn : 50000 < n) (he : Even n)
    (hD : 10^7 ≤ cutoff n)
    (hA : ∀ y : ℝ, 0 < y → y ≤ cutoff n → Real.sqrt y*|A mobiusOverId y| ≤ Real.sqrt 2)
    (hB : ∀ y : ℝ, 0 < y → y ≤ cutoff n → Real.sqrt y*|B mobiusOverId y - 1| ≤
      (if cutoff n < 2*10^7 then (1:ℝ) else 779/100)) :
    1 < mainTerm n := by
  have hn0 : n ≠ 0 := by omega
  apply mainTerm_gt_one (C := if cutoff n < 2*10^7 then (1:ℝ) else 779/100)
      (by omega) (GoldbachMass.kernel_mass_gt_one hn0 he) hA hB
      (GoldbachEulerProduct.summable_shifted_moment n hn0) (moment_cutoff n hn0 he)
  split_ifs with h
  · apply GoldbachMomentBridge.scalarSmall
    exact_mod_cast hD
  · apply GoldbachMomentBridge.scalarLarge
    exact_mod_cast (show 20000000 ≤ cutoff n by omega)
end GoldbachMiddle
end

section
namespace GoldbachScalar8192
open GoldbachFastScalar ArithmeticFunction
def at8192 : Box := ⟨2874498430778666,2874498431523570,999934227878884218,999934495041618910⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 50000000 in
theorem cert8192 : run moebius 4096 4096 at4096 = some at8192 := by decide +kernel
theorem prefix8192 : Prefix 8192 at8192 :=
  extendPrefix moebius 4096 4096 8192 at4096 at8192 (by decide) rfl prefix4096
    (fun _ _ _ => rfl) cert8192
end GoldbachScalar8192
end

section
namespace GoldbachStrongScalar
open GoldbachFastScalar GoldbachConvolution GoldbachEulerKernel ArithmeticFunction
def strongCell (n : ℕ) (s : Box) : Bool :=
  (n+1:ℤ)*625*max (s.aL^2) (s.aU^2) ≤ 196*scale^2
namespace GoldbachBundlePrivate30
private def primes : List ℕ := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
  43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
  103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
  173, 179, 181, 191, 193, 197, 199, 211]
end GoldbachBundlePrivate30
open GoldbachBundlePrivate30
namespace GoldbachBundlePrivate30
private theorem primes_checked : primes = GoldbachLocalSieve.primesAfter 221 0 := by decide +kernel
end GoldbachBundlePrivate30
namespace GoldbachBundlePrivate30
private def mu (n : ℕ) : ℤ := GoldbachLocalSieve.trial primes ⟨n,1⟩
end GoldbachBundlePrivate30
namespace GoldbachBundlePrivate30
private theorem mu_spec {n : ℕ} (hn : 0<n) (hu : n≤49153) : mu n = moebius n := by
  unfold mu
  rw [primes_checked]
  have hs : Nat.sqrt 49153 = 221 := by decide +kernel
  simpa only [GoldbachLocalSieve.trialMoebius, hs] using GoldbachLocalSieve.trialMoebius_spec 49153 n hn hu
end GoldbachBundlePrivate30
def checkCells : ℕ → ℕ → Box → Bool
  | 0, _, _ => true
  | k+1, n, s =>
    strongCell n s && checkCells k (n+1) (advance n (mu (n+1)) s)
def Bound (n m : ℕ) : Prop :=
  ∀ y : ℝ, n ≤ y → y < m → Real.sqrt y * |A mobiusOverId y| ≤ 0.56
theorem strongCell_sound {n : ℕ} {s : Box} (hs : s.valid n)
    (cert : strongCell n s = true) {y : ℝ} (lo : n ≤ y) (hi : y < n+1) :
    Real.sqrt y * |A mobiusOverId y| ≤ 0.56 := by
  simp only [strongCell, decide_eq_true_eq] at cert
  have realCert : ((n:ℝ)+1)*625*max ((s.aL:ℝ)^2) ((s.aU:ℝ)^2) ≤ 196*(scale:ℝ)^2 := by
    exact_mod_cast cert
  have sc : 0 < (scale:ℝ) := by norm_num [scale]
  let a := A mobiusOverId n
  have ll : (s.aL:ℝ) ≤ scale*a := hs.1
  have uu : (scale:ℝ)*a ≤ s.aU := hs.2.1
  have H : ((scale:ℝ)*a)^2 ≤ max ((s.aL:ℝ)^2) ((s.aU:ℝ)^2) := by
    by_cases h : 0 ≤ (scale:ℝ)*a
    · exact (pow_le_pow_left₀ h uu 2).trans (le_max_right ..)
    · have t := pow_le_pow_left₀ (neg_nonneg.mpr (le_of_not_ge h)) (neg_le_neg ll) 2
      exact (show ((scale:ℝ)*a)^2 ≤ (s.aL:ℝ)^2 by nlinarith only [t]).trans (le_max_left ..)
  have H' := (mul_le_mul_of_nonneg_left H (by positivity : 0≤((n:ℝ)+1)*625)).trans realCert
  have ha : ((n:ℝ)+1)*a^2 ≤ (0.56:ℝ)^2 := by
    apply (mul_le_mul_iff_left₀ (show 0<(scale:ℝ)^2*625 by positivity)).mp
    linarith only [H']
  have yn : 0 ≤ y := (Nat.cast_nonneg n).trans lo
  have hf := (Nat.floor_eq_iff yn).mpr ⟨lo, hi⟩
  have hAy : A mobiusOverId y = a := by simp only [a,A,hf,Nat.floor_natCast]
  rw [hAy,← Real.sqrt_sq_eq_abs,← Real.sqrt_mul yn, Real.sqrt_le_left (by norm_num)]
  exact (mul_le_mul_of_nonneg_right hi.le (sq_nonneg a)).trans ha
theorem checkCells_sound {n k : ℕ} {s : Box} (hn : 0 < n) (hs : s.valid n)
    (bound : n+k ≤ 49153) (cert : checkCells k n s = true) : Bound n (n+k) := by
  induction k generalizing n s with
  | zero =>
    intro y lo hi
    simp only [Nat.add_zero] at hi
    exact (not_lt_of_ge lo hi).elim
  | succ k ih =>
    obtain ⟨hc,ht⟩ := Bool.and_eq_true_iff.mp cert
    have hw : (advance n (mu (n+1)) s).valid (n+1) := by
      rw [mu_spec (by omega) (by omega)]
      exact advance_valid n hn s hs
    have tail := ih (Nat.zero_lt_succ n) hw (by omega) ht
    intro y lo hi
    push_cast at hi
    by_cases h : y < n+1
    · exact strongCell_sound hs hc lo h
    · exact tail y (by push_cast; linarith) (by push_cast; linarith)
theorem join {n m k : ℕ} (h : Bound n m) (r : Bound m k) : Bound n k := by
  intro y lo hi
  by_cases yh : y < m
  · exact h y lo yh
  · exact r y (le_of_not_gt yh) hi
end GoldbachStrongScalar
end

section
namespace GoldbachCardReduction
open ArithmeticFunction Finset GoldbachCutoff GoldbachConvolution GoldbachMiddle
open GoldbachEulerKernel GoldbachLargeError
def FiniteCutoffs : Prop :=
  ∀ n : ℕ, 50000 < n → Even n → cutoff n < 10^7 → 1 < mainTerm n
def FiniteScalar : Prop :=
  ∀ y : ℝ, 0 < y → y ≤ 2*10^7 →
    Real.sqrt y * |A mobiusOverId y| ≤ Real.sqrt 2 ∧
    Real.sqrt y * |B mobiusOverId y - 1| ≤ 1
def ExplicitScalar : Prop :=
  ∀ y : ℝ, 15 ≤ y →
    |A mobiusOverId y| ≤ Real.sqrt 2 / Real.sqrt y + 0.010032 * indicator y ∧
    |B mobiusOverId y - 1| ≤ (779/100) / Real.sqrt y + 0.0336 * indicator y
theorem explicit_bounds {y : ℝ} (hy : 0 < y) (hp : ExplicitScalar) :
    |A mobiusOverId y| ≤ Real.sqrt 2 / Real.sqrt y + 0.010032 * indicator y ∧
    |B mobiusOverId y - 1| ≤ (779/100) / Real.sqrt y + 0.0336 * indicator y := by
  by_cases h : 15 ≤ y
  · exact hp y h
  · obtain ⟨a,b⟩ := GoldbachScalarCheck.firstRange hy (by linarith)
    have hs := Real.sqrt_pos.mpr hy
    have hi : indicator y = 0 := if_neg (show ¬(10^12:ℝ) ≤ y by linarith)
    simp only [hi,mul_zero,add_zero]
    exact ⟨(le_div_iff₀ hs).mpr (by linarith), (le_div_iff₀ hs).mpr (by linarith)⟩
theorem large_of_explicit (n : ℕ) (hn : 50000 < n) (he : Even n) (hd : 10^12 ≤ cutoff n)
    (hp : ExplicitScalar) : 1 < mainTerm n := by
  let D : ℝ := cutoff n
  have hD : (10^12:ℝ) ≤ D := by dsimp [D]; exact_mod_cast hd
  have d1 : 1 ≤ D := by linarith
  have hn0 : n ≠ 0 := by omega
  have hA (y : ℝ) (hy : 0 < y) (_ : y ≤ D) :
      |A mobiusOverId y| ≤ (3/2)/Real.sqrt y + 0.010032*indicator y := by
    have h := (explicit_bounds hy hp).1
    apply le_trans h
    apply add_le_add_left
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  have hB (y : ℝ) (hy : 0 < y) (_ : y ≤ D) :
      |B mobiusOverId y - 1| ≤ 8/Real.sqrt y + 0.0336*indicator y := by
    apply le_trans (explicit_bounds hy hp).2
    exact add_le_add_left (div_le_div_of_nonneg_right (show (779/100:ℝ) ≤ 8 by norm_num) (Real.sqrt_nonneg y)) _
  have h := convolution_large d1 _ _ (fun k => kernel n (k+1)) hA hB
    (GoldbachEulerProduct.summable_shifted_moment n hn0)
  apply large_cutoff hD (GoldbachMass.kernel_mass_gt_one hn0 he) (moment_cutoff n hn0 he)
    (GoldbachAbsoluteMass.absolute_le_margin n hn0 he)
  simpa only [mainTerm, mainTerm_eq_tsum, H, J, D] using h
theorem explicit_below {y : ℝ} (hy : 0 < y) (hu : y < 10^12) (hp : ExplicitScalar) :
    Real.sqrt y * |A mobiusOverId y| ≤ Real.sqrt 2 ∧
    Real.sqrt y * |B mobiusOverId y - 1| ≤ (779/100:ℝ) := by
  obtain ⟨a,b⟩ := explicit_bounds hy hp
  have hi : indicator y = 0 := if_neg (not_le.mpr hu)
  simp only [hi,mul_zero,add_zero] at a b
  have sy := Real.sqrt_pos.mpr hy
  exact ⟨by simpa only [mul_comm] using (le_div_iff₀ sy).mp a,
    by simpa only [mul_comm] using (le_div_iff₀ sy).mp b⟩
theorem large_of_scalar (n : ℕ) (hn : 50000 < n) (he : Even n) (hd : 10^12 ≤ cutoff n)
    (_hf : FiniteScalar) (hp : ExplicitScalar) : 1 < mainTerm n :=
  large_of_explicit n hn he hd hp
namespace GoldbachBundlePrivate31
private theorem middle_of_inputs (n : ℕ) (hn : 50000 < n) (he : Even n)
    (hl : 10^7 ≤ cutoff n) (hu : cutoff n < 10^12)
    (hf : FiniteScalar) (hp : ExplicitScalar) : 1 < mainTerm n := by
  apply middle_of_scalar n hn he hl
  · exact fun y hy hY => (explicit_below hy (lt_of_le_of_lt hY (by exact_mod_cast hu)) hp).1
  · intro y hy hY
    split_ifs with h
    · have hd : ((cutoff n):ℝ) < 2*10^7 := by exact_mod_cast h
      exact (hf y hy (le_trans hY hd.le)).2
    · exact (explicit_below hy (lt_of_le_of_lt hY (by exact_mod_cast hu)) hp).2
end GoldbachBundlePrivate31
open GoldbachBundlePrivate31
theorem card_of_inputs (hFinite : FiniteCutoffs) (hTable : FiniteScalar) (hPaper : ExplicitScalar) :
    ∀ n : ℕ, 50000 < n → Even n →
      (1:ℝ) < -(∑ d ∈ (Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter
        (fun d => Nat.Coprime d n), (moebius d : ℝ)*Real.log d/(Nat.totient d : ℝ)) := by
  intro n hn he
  change 1 < mainTerm n
  by_cases hl : cutoff n < 10^7
  · exact hFinite n hn he hl
  by_cases hu : cutoff n < 10^12
  · exact middle_of_inputs n hn he (by omega) hu hTable hPaper
  · exact large_of_scalar n hn he (by omega) hTable hPaper
end GoldbachCardReduction
end

section
namespace GoldbachScalar16384
open GoldbachFastScalar ArithmeticFunction
set_option maxRecDepth 500000 in
set_option maxHeartbeats 40000000 in
def at8192 : Box := ⟨2874498430778666,2874498431523570,
    999934227878884218,999934495041618910⟩
set_option maxRecDepth 500000 in
set_option maxHeartbeats 40000000 in
def at10240 : Box := ⟨-1387891069005395,-1387891068259243,
    999989496769854803,999989763938010223⟩
set_option maxRecDepth 500000 in
set_option maxHeartbeats 40000000 in
theorem next10240 (h : Prefix 8192 at8192) : Prefix 10240 at10240 :=
  extendPrefix moebius 8192 2048 10240 at8192 at10240 (by decide) (by decide)
    h (fun _ _ _ => rfl) (by decide +kernel)
set_option maxRecDepth 500000 in
set_option maxHeartbeats 40000000 in
def at12288 : Box := ⟨1875046563566783,1875046564314174,
    999996523739328705,999996790909812629⟩
set_option maxRecDepth 500000 in
set_option maxHeartbeats 40000000 in
theorem next12288 (h : Prefix 10240 at10240) : Prefix 12288 at12288 :=
  extendPrefix moebius 10240 2048 12288 at10240 at12288 (by decide) (by decide)
    h (fun _ _ _ => rfl) (by decide +kernel)
set_option maxRecDepth 500000 in
set_option maxHeartbeats 40000000 in
def at14336 : Box := ⟨973368611905160,973368612653797,
    1000065075384256078,1000065342555521080⟩
set_option maxRecDepth 500000 in
set_option maxHeartbeats 40000000 in
theorem next14336 (h : Prefix 12288 at12288) : Prefix 14336 at14336 :=
  extendPrefix moebius 12288 2048 14336 at12288 at14336 (by decide) (by decide)
    h (fun _ _ _ => rfl) (by decide +kernel)
set_option maxRecDepth 500000 in
set_option maxHeartbeats 40000000 in
def at16384 : Box := ⟨-1840579540773094,-1840579540023210,
    999997360177339394,999997627349250741⟩
set_option maxRecDepth 500000 in
set_option maxHeartbeats 40000000 in
theorem next16384 (h : Prefix 14336 at14336) : Prefix 16384 at16384 :=
  extendPrefix moebius 14336 2048 16384 at14336 at16384 (by decide) (by decide)
    h (fun _ _ _ => rfl) (by decide +kernel)
set_option maxRecDepth 500000 in
set_option maxHeartbeats 40000000 in
theorem continuation (h : Prefix 8192 at8192) : Prefix 16384 at16384 :=
  next16384 (next14336 (next12288 (next10240 h)))
set_option maxRecDepth 500000 in
set_option maxHeartbeats 40000000 in
theorem prefix16384 : Prefix 16384 at16384 := continuation GoldbachScalar8192.prefix8192
end GoldbachScalar16384
end

section
namespace GoldbachLogOnly
open GoldbachConvolution GoldbachEulerKernel GoldbachAlternatingHarmonic GoldbachAlternatingConvolution
open GoldbachCardReduction GoldbachMiddle GoldbachCutoff GoldbachLargeError GoldbachMomentBridge
open MeasureTheory intervalIntegral
abbrev T : ℝ := 30000000
def FiniteTable : Prop := ∀ y : ℝ, 0 < y → y ≤ T →
  Real.sqrt y * |A mobiusOverId y| ≤ Real.sqrt 2 ∧ Real.sqrt y * |B mobiusOverId y-1| ≤ 1
def LogBound : Prop := ∀ y : ℝ, 11815 ≤ y → |A mobiusOverId y| ≤ 0.03/Real.log y
namespace GoldbachBundlePrivate33
private noncomputable def I (y : ℝ) := if T ≤ y then (Real.log y)⁻¹ else 0
end GoldbachBundlePrivate33
open GoldbachBundlePrivate33
namespace GoldbachBundlePrivate33
private theorem logT : 17 ≤ Real.log T := by
  have a := Real.log_le_log (by norm_num : (0:ℝ)<2^74) (by norm_num [T] : (2:ℝ)^74 ≤ T^3)
  rw [Real.log_pow,Real.log_pow] at a
  norm_num at a
  linarith only [a,Real.log_two_gt_d9]
end GoldbachBundlePrivate33
namespace GoldbachBundlePrivate33
private theorem Ibound (y : ℝ) : 0 ≤ I y ∧ I y ≤ 1/17 := by
  unfold I
  split_ifs with h
  · have hh := logT.trans (Real.log_le_log (by norm_num [T]) h)
    exact ⟨inv_nonneg.mpr (by linarith),by simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<17) hh⟩
  · norm_num
end GoldbachBundlePrivate33
namespace GoldbachBundlePrivate33
private theorem allA (ht : FiniteTable) (hl : LogBound) {y : ℝ} (hy : 0<y) :
    |A mobiusOverId y| ≤ Real.sqrt 2/Real.sqrt y + 0.03*I y := by
  by_cases h : T ≤ y
  · have b := hl y (le_trans (by norm_num [T]) h)
    rw [I,if_pos h]
    exact b.trans (by rw [div_eq_mul_inv]; linarith only [show 0 ≤ Real.sqrt 2/Real.sqrt y by positivity])
  · rw [I,if_neg h,mul_zero,add_zero]
    exact (le_div_iff₀ (Real.sqrt_pos.mpr hy)).mpr (by linarith [(ht y hy (le_of_not_ge h)).1])
end GoldbachBundlePrivate33
namespace GoldbachBundlePrivate33
private theorem bigB (ht : FiniteTable) (hl : LogBound) {x : ℝ} (hx : T ≤ x) :
    |B mobiusOverId x-1| ≤ 0.006 := by
  have xp : 0<x := lt_of_lt_of_le (by norm_num [T]) hx
  have x2 : 2 ≤ x := le_trans (by norm_num [T]) hx
  have boundA (u : ℝ) (hu : 1 ≤ u) : |A mobiusOverId (x/u)| ≤ Real.sqrt u*0.002 := by
    have up : 0<u := by linarith
    have yp := div_pos xp up
    by_cases h : T ≤ x/u
    · have hp := hl (x/u) (le_trans (by norm_num [T]) h)
      have l := logT.trans (Real.log_le_log (by norm_num [T]) h)
      apply hp.trans
      have a : (0.03:ℝ)/Real.log (x/u) ≤ 0.002 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      linarith only [a,Real.one_le_sqrt.mpr hu]
    · have hb := (ht _ yp (le_of_not_ge h)).1
      have hh : |A mobiusOverId (x/u)| ≤ Real.sqrt 2/Real.sqrt (x/u) :=
        (le_div_iff₀ (Real.sqrt_pos.mpr yp)).mpr (by linarith only [hb])
      have rt : 1000 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) xp.le).mpr (by dsimp [T] at hx; linarith)
      have hs : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
      apply hh.trans
      rw [Real.sqrt_div xp.le]
      have rat : Real.sqrt 2/Real.sqrt x ≤ 0.002 :=
        (div_le_iff₀ (Real.sqrt_pos.mpr xp)).mpr (by linarith only [rt,hs])
      calc _ = Real.sqrt u*(Real.sqrt 2/Real.sqrt x) := by field_simp
           _ ≤ _ := mul_le_mul_of_nonneg_left rat (Real.sqrt_nonneg _)
  have imaj : IntervalIntegrable (fun u : ℝ => 0.002*u^(-(3/2):ℝ)) volume 1 x := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.mul
    intro u hu
    rw [Set.uIcc_of_le (show 1≤x by linarith)] at hu
    exact (Real.continuousAt_rpow_const u _ (.inl (by linarith [hu.1]))).continuousWithinAt
  have inte : |∫ u in 1..x, A mobiusOverId (x/u)*(Real.log 2-S u)/u| ≤
      ∫ u : ℝ in 1..x, 0.002*u^(-(3/2):ℝ) := by
    rw [←Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le (by linarith) _ imaj
    filter_upwards with u
    intro hu
    have up : 0 < u := by linarith [hu.1]
    have b := boundA u hu.1.le
    rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos up]
    apply (div_le_div_of_nonneg_right (mul_le_mul b (log_two_sub_S up) (abs_nonneg _) (by positivity)) up.le).trans_eq
    have pp : Real.sqrt u*(1/u)/u = u^(-(3/2):ℝ) := by
      have t : Real.sqrt u*(1/u)/u = u^(1/2:ℝ)*u^(-1:ℝ)*u^(-1:ℝ) := by
        simp only [Real.sqrt_eq_rpow,Real.rpow_neg_one,div_eq_mul_inv,one_mul]
      rw [t,←Real.rpow_add up,←Real.rpow_add up]; norm_num
    rw [←pp]; ring
  have n0 : (0:ℝ) ∉ Set.uIcc 1 x := by rw [Set.uIcc_of_le (by linarith)]; simp
  have ib : (∫ u : ℝ in 1..x,u^(-(3/2):ℝ)) ≤ 2 := by
    rw [integral_rpow (Or.inr ⟨by norm_num,n0⟩)]
    norm_num; nlinarith [Real.rpow_nonneg xp.le (-(1/2):ℝ)]
  rw [←alternating_identity x2,abs_mul,abs_of_pos (Real.log_pos (by norm_num)),
    intervalIntegral.integral_const_mul] at inte
  apply (mul_le_mul_iff_right₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp
  linarith only [inte,ib,Real.log_two_gt_d9]
end GoldbachBundlePrivate33
namespace GoldbachBundlePrivate33
private theorem allB (ht : FiniteTable) (hl : LogBound) {y : ℝ} (hy : 0<y) :
    |B mobiusOverId y-1| ≤ 1/Real.sqrt y + 0.006 := by
  by_cases h : T ≤ y
  · linarith only [bigB ht hl h,show 0 ≤ 1/Real.sqrt y by positivity]
  · have a := (ht y hy (le_of_not_ge h)).2
    have hh : |B mobiusOverId y-1| ≤ 1/Real.sqrt y :=
      (le_div_iff₀ (Real.sqrt_pos.mpr hy)).mpr (by linarith only [a])
    linarith
end GoldbachBundlePrivate33
namespace GoldbachBundlePrivate33
private theorem split_I {D r : ℝ} (hd : 1 ≤ D) (hr : 0 < r) :
    Real.log D * I (D/r) ≤ 2 + (Real.log D/17)*Real.sqrt r/D^(1/4:ℝ) := by
  have dp : 0 < D := lt_of_lt_of_le zero_lt_one hd
  have ld := Real.log_nonneg hd
  have rp : 0 < D^(1/4:ℝ) := Real.rpow_pos_of_pos dp _
  have extra : 0 ≤ (Real.log D/17)*Real.sqrt r/D^(1/4:ℝ) := by positivity
  by_cases h : D ≤ (D/r)^2
  · apply le_trans _ (le_add_of_nonneg_right extra)
    unfold I
    split_ifs with hy
    · have hp := logT.trans (Real.log_le_log (by norm_num [T]) hy)
      have hl := Real.log_le_log dp h
      rw [Real.log_pow] at hl
      rw [← div_eq_mul_inv]
      exact (div_le_iff₀ (by linarith)).mpr (by linarith)
    · simp
  · have dr : D ≤ r^2 := by
      have z : (D/r)^2 < D := lt_of_not_ge h
      rw [div_pow] at z
      have z' := (div_lt_iff₀ (sq_pos_of_pos hr)).mp z
      by_contra! hz
      nlinarith only [z',mul_le_mul_of_nonneg_left hz.le dp.le]
    have hg : D^(1/4:ℝ) ≤ Real.sqrt r := calc
      _ ≤ (r^2)^(1/4:ℝ) := Real.rpow_le_rpow dp.le dr (by norm_num)
      _ = _ := by rw [← Real.rpow_natCast,← Real.rpow_mul hr.le,Real.sqrt_eq_rpow]; norm_num
    have hx := mul_le_mul_of_nonneg_left ((Ibound (D/r)).2) ld
    have hh := mul_le_mul_of_nonneg_left hg (show 0 ≤ Real.log D/17 by positivity)
    have hq := (le_div_iff₀ rp).mpr hh
    linarith only [hx,hq]
end GoldbachBundlePrivate33
namespace GoldbachBundlePrivate33
private theorem conv (ht : FiniteTable) (hl : LogBound) {n : ℕ} (hn : n ≠ 0)
    {D : ℝ} (hD : D = (cutoff n:ℝ)) (h1 : 1 ≤ D) {U V : ℝ}
    (bounds : ∀ r : ℝ, 0<r → Real.log D*I (D/r) ≤ U+Real.sqrt r*V) :
    |mainTerm n - H n| ≤ J n*((1+Real.sqrt 2*Real.log D)/Real.sqrt D) +
      (∑' k : ℕ,|kernel n (k+1)|)*(0.006+0.03*U) + J n*(0.03*V) := by
  have dp : 0 < D := by linarith
  have ld := Real.log_nonneg h1
  have point (k : ℕ) :
      |(B mobiusOverId (D/((k:ℝ)+1))-1)-Real.log D*A mobiusOverId (D/((k:ℝ)+1))| ≤
      Real.sqrt ((k:ℝ)+1)*((1+Real.sqrt 2*Real.log D)/Real.sqrt D+0.03*V)+(0.006+0.03*U) := by
    let r : ℝ := (k:ℝ)+1
    have rp : 0 < r := by dsimp [r]; positivity
    have aa := mul_le_mul_of_nonneg_left (allA ht hl (div_pos dp rp)) ld
    have bb := allB ht hl (div_pos dp rp)
    have ii := bounds r rp
    rw [Real.sqrt_div dp.le] at aa bb
    have tr := abs_sub (B mobiusOverId (D/r)-1) (Real.log D*A mobiusOverId (D/r))
    rw [abs_mul, abs_of_nonneg ld] at tr
    change |(B mobiusOverId (D/r)-1)-Real.log D*A mobiusOverId (D/r)| ≤
      Real.sqrt r*((1+Real.sqrt 2*Real.log D)/Real.sqrt D+0.03*V)+(0.006+0.03*U)
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv] at aa bb ii tr ⊢
    linarith only [tr,aa,bb,ii]
  have h := convolution_of_majorant _ _ (fun k => kernel n (k+1)) point
    (GoldbachEulerProduct.summable_shifted_moment n hn)
  rw [mainTerm,mainTerm_eq_tsum,←hD]
  exact h.trans_eq (by dsimp [H,J];ring)
end GoldbachBundlePrivate33
namespace GoldbachBundlePrivate33
private theorem cutoff_shape₃₀ {D : ℝ} (hD : T ≤ D) :
    38*(D+1)^(4/57:ℝ)*(1+Real.sqrt 2*Real.log D) < (3/5)*Real.sqrt D := by
  have b : (T+1)^(4/57:ℝ) ≤ 84/25 :=
    fractionPower (by norm_num [T]) (by norm_num) (by norm_num [T])
  have l := Real.log_le_log (by norm_num [T] : 0<T) (by norm_num [T] : T ≤ (2:ℝ)^25)
  rw [Real.log_pow] at l
  norm_num at l
  have logle : Real.log T ≤ 17.4 := by linarith only [l,Real.log_two_lt_d9]
  have sq : Real.sqrt 2 ≤ 1.42 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have sr : 5477 ≤ Real.sqrt T := (Real.le_sqrt (by norm_num) (by norm_num [T])).mpr (by norm_num [T])
  have base : (38/(3/5:ℝ))*(T+1)^(4/57:ℝ)*(1+Real.sqrt 2*Real.log T) < Real.sqrt T := calc
    _ ≤ (38/(3/5:ℝ))*(84/25)*(1+1.42*17.4) := by gcongr
    _ < 5477 := by norm_num
    _ ≤ _ := sr
  have h := propagate (by norm_num : (0:ℝ)≤38/(3/5)) (by norm_num [T] : 0<T) hD
    (by norm_num : (0:ℝ)≤1) (by linarith only [logT]) base
  linarith only [h]
end GoldbachBundlePrivate33
namespace GoldbachBundlePrivate33
private theorem cutoff_shape₁₀₀ {D : ℝ} (hD : 10^8 ≤ D) :
    38*(D+1)^(4/57:ℝ)*(1+Real.sqrt 2*Real.log D) < (2/5)*Real.sqrt D := by
  let t : ℝ := 10^8
  have b : (t+1)^(4/57:ℝ) ≤ 37/10 :=
    fractionPower (by norm_num [t]) (by norm_num) (by norm_num [t])
  have l := Real.log_le_log (by norm_num [t] : 0<t) (by norm_num [t] : t ≤ (2:ℝ)^27)
  rw [Real.log_pow (2:ℝ) 27] at l; push_cast at l
  have logle : Real.log t ≤ 18.8 := l.trans (by linarith only [Real.log_two_lt_d9])
  have sq : Real.sqrt 2 ≤ 1.42 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have sr : Real.sqrt t = 10000 := by norm_num [t]
  have base : (38/(2/5:ℝ))*(t+1)^(4/57:ℝ)*(1+Real.sqrt 2*Real.log t) < Real.sqrt t := calc
    _ ≤ (38/(2/5:ℝ))*(37/10)*(1+1.42*18.8) := by gcongr
    _ < 10000 := by norm_num
    _ = _ := sr.symm
  have h := propagate (by norm_num : (0:ℝ)≤38/(2/5)) (by norm_num [t] : 0<t) hD
    (by norm_num : (0:ℝ)≤1) (logLower t (by norm_num [t])) base
  linarith only [h]
end GoldbachBundlePrivate33
namespace GoldbachBundlePrivate33
private theorem regular_range (ht : FiniteTable) (hl : LogBound) {n : ℕ} (hn : n ≠ 0)
    (he : Even n) {D : ℝ} (hd : D = (cutoff n:ℝ)) (h1 : 1 ≤ D)
    {L q : ℝ} (hL : 0 ≤ L) (logle : Real.log D ≤ L)
    (shape : 38*(D+1)^(4/57:ℝ)*(1+Real.sqrt 2*Real.log D) < q*Real.sqrt D)
    (check : q+10*(0.006+0.03*(L/17)) < 1) : 1 < mainTerm n := by
  have mass : 1 < H n := GoldbachMass.kernel_mass_gt_one hn he
  have w := GoldbachAbsoluteMass.absolute_le_ten_margin n hn he
  have hj := moment_cutoff n hn he
  rw [← hd] at hj
  have ep := conv ht hl hn hd h1 (U:=L/17) (V:=0) (fun r _ => by
    rw [mul_zero,add_zero]
    exact (mul_le_mul logle (Ibound (D/r)).2 (Ibound _).1 hL).trans_eq (by ring))
  simp only [mul_zero,add_zero] at ep
  have dp : 0<D := by linarith
  have sd := Real.sqrt_pos.mpr dp
  have beta : 0 ≤ (1+Real.sqrt 2*Real.log D)/Real.sqrt D := by positivity [Real.log_nonneg h1]
  have first : J n*((1+Real.sqrt 2*Real.log D)/Real.sqrt D) ≤ q*(H n-1) := by
    apply (mul_le_mul_of_nonneg_right hj beta).trans
    rw [←mul_div_assoc]
    apply (div_le_iff₀ sd).mpr
    have m := mul_le_mul_of_nonneg_left shape.le (show 0 ≤ H n-1 by linarith)
    linarith only [m]
  have last := mul_le_mul_of_nonneg_right w (show 0 ≤ (0.006+0.03*(L/17)) by positivity)
  change _ ≤ 10*(H n-1)*_ at last
  have ck := mul_lt_mul_of_pos_right check (show 0 < H n-1 by linarith)
  linarith only [first,last,ep,ck,neg_le_abs (mainTerm n-H n)]
end GoldbachBundlePrivate33
theorem above_table (ht : FiniteTable) (hl : LogBound) {n : ℕ} (hn : n ≠ 0) (he : Even n)
    (high : T ≤ (cutoff n:ℝ)) : 1 < mainTerm n := by
  let D : ℝ := cutoff n
  have hT : T ≤ D := high
  have d1 : 1 ≤ D := (by norm_num [T] : (1:ℝ) ≤ T).trans hT
  have dp : 0 < D := by linarith
  have ld := Real.log_nonneg d1
  by_cases m : D ≤ 10^8
  · have z := Real.log_le_log dp (m.trans (by norm_num : (10:ℝ)^8 ≤ 2^27))
    rw [Real.log_pow (2:ℝ) 27] at z; push_cast at z
    exact regular_range ht hl hn he rfl d1 (by norm_num : (0:ℝ)≤19)
      (by linarith only [z,Real.log_two_lt_d9]) (cutoff_shape₃₀ hT) (by norm_num)
  by_cases big : D ≤ 10^12
  · have z := Real.log_le_log dp (big.trans (by norm_num : (10:ℝ)^12 ≤ 2^40))
    rw [Real.log_pow (2:ℝ) 40] at z; push_cast at z
    exact regular_range ht hl hn he rfl d1 (by norm_num : (0:ℝ)≤28)
      (by linarith only [z,Real.log_two_lt_d9]) (cutoff_shape₁₀₀ (le_of_not_ge m)) (by norm_num)
  have h12 : 10^12 ≤ D := le_of_not_ge big
  have mass : 1 < H n := GoldbachMass.kernel_mass_gt_one hn he
  have w := GoldbachAbsoluteMass.absolute_le_ten_margin n hn he
  have hj := moment_cutoff n hn he
  obtain ⟨loss1,loss2⟩ := large_losses h12 mass hj
  have e := conv ht hl hn (D:=D) rfl d1 (U:=2) (V:=Real.log D/(17*D^(1/4:ℝ))) (fun r hr => by
    have h := split_I d1 hr
    convert h using 1; ring)
  have jpos : 0 ≤ J n := tsum_nonneg (fun _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
  have sq : Real.sqrt 2 ≤ 3/2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have comp : J n*((1+Real.sqrt 2*Real.log D)/Real.sqrt D) ≤
      J n*((8+(3/2)*Real.log D)/Real.sqrt D) := by gcongr; norm_num
  have extra : J n*(0.03*(Real.log D/(17*D^(1/4:ℝ)))) =
      (75/17)*(J n*(Real.log D/(2500*D^(1/4:ℝ)))) := by ring
  rw [extra] at e
  change _ ≤ 10*(H n-1) at w
  linarith only [loss1,loss2,mass,w,comp,e,neg_le_abs (mainTerm n-H n)]
theorem card_of_log_only (hFinite : FiniteCutoffs) (ht : FiniteTable) (hl : LogBound) :
    ∀ n : ℕ, 50000 < n → Even n → 1 < mainTerm n := by
  intro n hn he
  by_cases hD : cutoff n < 10^7
  · exact hFinite n hn he hD
  by_cases high : T ≤ (cutoff n:ℝ)
  · exact above_table ht hl (by omega) he high
  have nz : n ≠ 0 := by omega
  exact mainTerm_gt_one (C := 1) (by omega) (GoldbachMass.kernel_mass_gt_one nz he)
    (fun y hy hyD => (ht y hy (hyD.trans (le_of_not_ge high))).1)
    (fun y hy hyD => (ht y hy (hyD.trans (le_of_not_ge high))).2)
    (GoldbachEulerProduct.summable_shifted_moment n nz) (moment_cutoff n nz he)
    (scalarSmall (by exact_mod_cast (show 10^7 ≤ cutoff n by omega)))
end GoldbachLogOnly
end

section
namespace GoldbachStrongScalar
open GoldbachFastScalar GoldbachConvolution GoldbachEulerKernel ArithmeticFunction
namespace GoldbachBundlePrivate34
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
private def start : Box := ⟨scale, scale, 0, 0⟩
end GoldbachBundlePrivate34
open GoldbachBundlePrivate34
namespace GoldbachBundlePrivate34
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
private theorem start_valid : start.valid 1 := by
  have eq : Finset.Ioc 0 1 = ({1} : Finset ℕ) := by decide
  simp [Box.valid,start,A,B,eq,mobiusOverId,twist]
end GoldbachBundlePrivate34
namespace GoldbachBundlePrivate34
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
private def seed4 := advance 3 (moebius 4) (advance 2 (moebius 3) (advance 1 (moebius 2) start))
end GoldbachBundlePrivate34
namespace GoldbachBundlePrivate34
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
private theorem seed4_valid : seed4.valid 4 :=
  advance_valid 3 (by decide) _ (advance_valid 2 (by decide) _ (advance_valid 1 (by decide) _ start_valid))
end GoldbachBundlePrivate34
namespace GoldbachBundlePrivate34
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
private theorem part4 : Bound 4 128 :=
  checkCells_sound (n:=4) (k:=124) (by decide) seed4_valid (by decide) (by decide +kernel)
end GoldbachBundlePrivate34
namespace GoldbachBundlePrivate34
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
private theorem part128 : Bound 128 2048 :=
  checkCells_sound (n:=128) (k:=1920) (by decide) seed128_valid (by decide) (by decide +kernel)
end GoldbachBundlePrivate34
namespace GoldbachBundlePrivate34
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
private theorem part2048 : Bound 2048 4096 :=
  checkCells_sound (n:=2048) (k:=2048) (by decide) verified2048.1 (by decide) (by decide +kernel)
end GoldbachBundlePrivate34
namespace GoldbachBundlePrivate34
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
private theorem part4096 : Bound 4096 8192 :=
  checkCells_sound (n:=4096) (k:=4096) (by decide) prefix4096.1 (by decide) (by decide +kernel)
end GoldbachBundlePrivate34
namespace GoldbachBundlePrivate34
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
private theorem part8192 : Bound 8192 10240 :=
  checkCells_sound (n:=8192) (k:=2048) (by decide) GoldbachScalar8192.prefix8192.1 (by decide) (by decide +kernel)
end GoldbachBundlePrivate34
namespace GoldbachBundlePrivate34
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
private theorem part10240 : Bound 10240 12288 :=
  checkCells_sound (n:=10240) (k:=2048) (by decide) (GoldbachScalar16384.next10240 GoldbachScalar8192.prefix8192).1 (by decide) (by decide +kernel)
end GoldbachBundlePrivate34
namespace GoldbachBundlePrivate34
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
private theorem part12288 : Bound 12288 14336 :=
  checkCells_sound (n:=12288) (k:=2048) (by decide) (GoldbachScalar16384.next12288 (GoldbachScalar16384.next10240 GoldbachScalar8192.prefix8192)).1 (by decide) (by decide +kernel)
end GoldbachBundlePrivate34
namespace GoldbachBundlePrivate34
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
private theorem part14336 : Bound 14336 16384 :=
  checkCells_sound (n:=14336) (k:=2048) (by decide) (GoldbachScalar16384.next14336 (GoldbachScalar16384.next12288 (GoldbachScalar16384.next10240 GoldbachScalar8192.prefix8192))).1 (by decide) (by decide +kernel)
end GoldbachBundlePrivate34
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem band16384 : Bound 4 16384 :=
  join part4 (join part128 (join part2048 (join part4096 (join part8192 (join part10240 (join part12288 (part14336)))))))
end GoldbachStrongScalar
end

section
namespace GoldbachScalarBlock20480
open GoldbachFastScalar ArithmeticFunction
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
def at18432 : Box := ⟨-1036180041796615,-1036180041045482,999884647696014161,999884914868398567⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem prefix18432 : Prefix 18432 at18432 :=
  extendPrefix moebius 16384 2048 18432 GoldbachScalar16384.at16384 at18432 (by decide) rfl
    GoldbachScalar16384.prefix16384 (fun _ _ _ => rfl) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
def at20480 : Box := ⟨1251155722343400,1251155723095775,1000022864587709540,1000023131760614431⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem prefix20480 : Prefix 20480 at20480 :=
  extendPrefix moebius 18432 2048 20480 at18432 at20480 (by decide) rfl
    prefix18432 (fun _ _ _ => rfl) (by decide +kernel)
end GoldbachScalarBlock20480
end

section
namespace GoldbachDyadicMoment
open GoldbachConvolution GoldbachEulerKernel GoldbachMiddle GoldbachCutoff Finset
abbrev K : ℝ := 49152
def StrongA : Prop := ∀ y : ℝ, 4 ≤ y → y ≤ K → Real.sqrt y*|A mobiusOverId y| ≤ 0.56
def SmallAB : Prop := ∀ y : ℝ, 0 < y → y ≤ K →
  Real.sqrt y*|A mobiusOverId y| ≤ Real.sqrt 2 ∧ Real.sqrt y*|B mobiusOverId y-1| ≤ 1
noncomputable def I (y : ℝ) := if K ≤ y then (Real.log y)⁻¹ else 0
noncomputable def credit (y : ℝ) : ℝ := if y<1 then 1.87 else if y<2 then 0.46 else 0
theorem I_bound (y : ℝ) : 0 ≤ I y ∧ I y ≤ 1/10.7 := by
  unfold I
  split_ifs with h
  · have l := Real.log_le_log (by norm_num : (0:ℝ)<2^31) (by norm_num [K] : (2:ℝ)^31 ≤ K^2)
    rw [Real.log_pow (2:ℝ) 31,Real.log_pow K 2] at l
    push_cast at l
    have hh := Real.log_le_log (by norm_num [K] : 0<K) h
    have hh' : 10.7 ≤ Real.log y := by linarith only [l,hh,Real.log_two_gt_d9]
    exact ⟨inv_nonneg.mpr (by linarith),by simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<10.7) hh'⟩
  · norm_num
theorem kernel_two (n r : ℕ) (he : Even n) : kernel n (2*r) = kernel n r/2 := by
  by_cases rz : r = 0
  · simp [rz]
  obtain ⟨e,m,hm,eqr⟩ := Nat.exists_eq_pow_mul_and_not_dvd rz 2 (by decide)
  have cop : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr hm
  have p2 (j : ℕ) : kernel n (2^j) = 1/(2:ℝ)^j := by
    cases j with
    | zero => simp [(kernel_multiplicative n).map_one]
    | succ j => simpa [even_iff_two_dvd.mp he] using kernel_prime_pow n 2 j Nat.prime_two
  rw [eqr,←mul_assoc,←pow_succ',
    (kernel_multiplicative n).map_mul_of_coprime (cop.pow_left _),
    (kernel_multiplicative n).map_mul_of_coprime (cop.pow_left _),p2,p2,pow_succ]
  ring
namespace GoldbachBundlePrivate36
private theorem small_A {y : ℝ} (h2 : 2 ≤ y) (h4 : y < 4) :
    Real.sqrt y*|A mobiusOverId y| ≤ 0.87 := by
  by_cases h3 : y < 3
  · have fl : ⌊y⌋₊ = 2 := (Nat.floor_eq_iff (by linarith)).mpr ⟨by norm_num;exact h2,by norm_num;exact h3⟩
    have e : Ioc 0 2 = ({1,2} : Finset ℕ) := by decide
    have eq : A mobiusOverId y = 1/2 := by rw [A,fl,e]; norm_num [ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    rw [eq,abs_of_nonneg (by norm_num)]
    have sy : Real.sqrt y ≤ 1.74 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    linarith
  · have fl : ⌊y⌋₊ = 3 := (Nat.floor_eq_iff (by linarith)).mpr ⟨by norm_num;linarith,by norm_num;exact h4⟩
    have e : Ioc 0 3 = ({1,2,3} : Finset ℕ) := by decide
    have eq : A mobiusOverId y = 1/6 := by rw [A,fl,e]; norm_num [ArithmeticFunction.moebius_apply_prime Nat.prime_two,ArithmeticFunction.moebius_apply_prime Nat.prime_three]
    rw [eq,abs_of_nonneg (by norm_num)]
    have sy : Real.sqrt y ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    linarith
end GoldbachBundlePrivate36
open GoldbachBundlePrivate36
def LogBoundTo (cap : ℝ) : Prop :=
  ∀ y : ℝ, 11815 ≤ y → y ≤ cap → |A mobiusOverId y| ≤ 0.03/Real.log y
theorem amort_A_to (hs : StrongA) (ha : SmallAB) {cap : ℝ} (hl : LogBoundTo cap)
    {y : ℝ} (hy : 0 < y) (yc : y ≤ cap) :
    |A mobiusOverId y| ≤ (0.56+credit (y/2)/Real.sqrt 2-credit y)/Real.sqrt y + 0.03*I y := by
  have sr := Real.sqrt_pos.mpr hy
  have hh : Real.sqrt 2 ≤ 1.415 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have ir : 0.706 ≤ 1/Real.sqrt 2 := (le_div_iff₀ (by positivity)).mpr (by linarith only [hh])
  by_cases large : K ≤ y
  · have c : credit y = 0 := by simp [credit,show ¬y<1 by dsimp [K] at large;linarith,show ¬y<2 by dsimp [K] at large;linarith]
    have c2 : credit (y/2) = 0 := by simp [credit,show ¬y/2<1 by dsimp [K] at large;linarith,show ¬y/2<2 by dsimp [K] at large;linarith]
    rw [c,c2,I,if_pos large,zero_div,add_zero,sub_zero,← div_eq_mul_inv]
    exact (hl y (le_trans (by norm_num [K]) large) yc).trans (le_add_of_nonneg_left (by positivity))
  rw [I,if_neg large,mul_zero,add_zero]
  apply (le_div_iff₀ sr).mpr
  by_cases h1 : y<1
  · have z : A mobiusOverId y=0 := by simp [A,Nat.floor_eq_zero.mpr h1]
    rw [z,abs_zero,zero_mul]
    simp only [credit,if_pos h1,if_pos (show y/2<1 by linarith)]
    simp only [div_eq_mul_inv,one_mul] at ir ⊢
    linarith only [ir]
  by_cases h2 : y<2
  · have h := (ha y hy (le_of_not_ge large)).1
    simp only [credit,if_neg h1,if_pos h2,if_pos (show y/2<1 by linarith)]
    simp only [div_eq_mul_inv,one_mul] at ir ⊢
    linarith only [ir,h,hh]
  by_cases h4 : y<4
  · have h := small_A (le_of_not_gt h2) h4
    simp only [credit,if_neg h1,if_neg h2,if_neg (show ¬y/2<1 by linarith),if_pos (show y/2<2 by linarith),sub_zero]
    simp only [div_eq_mul_inv,one_mul] at ir ⊢
    linarith only [ir,h]
  · simp only [credit,if_neg h1,if_neg h2,if_neg (show ¬y/2<1 by linarith),
      if_neg (show ¬y/2<2 by linarith),zero_div,add_zero,sub_zero]
    simpa only [mul_comm] using hs y (le_of_not_gt h4) (le_of_not_ge large)
theorem amort_A (hs : StrongA) (ha : SmallAB) (hl : GoldbachLogOnly.LogBound)
    {y : ℝ} (hy : 0 < y) :
    |A mobiusOverId y| ≤ (0.56+credit (y/2)/Real.sqrt 2-credit y)/Real.sqrt y + 0.03*I y :=
  amort_A_to hs ha (cap := y) (fun z hz _ => hl z hz) hy le_rfl
theorem credit_range (y : ℝ) : 0 ≤ credit y ∧ credit y ≤ 2 := by
  unfold credit; split_ifs <;> norm_num
noncomputable def m (n k : ℕ) : ℝ := |kernel n (k+1)| * Real.sqrt ((k:ℝ)+1)
theorem m_double (n k : ℕ) (he : Even n) : m n (2*k+1) = m n k/Real.sqrt 2 := by
  simp only [m,show 2*k+1+1=2*(k+1) by omega,kernel_two n _ he,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  rw [show (2*(k:ℝ)+1+1)=2*((k:ℝ)+1) by ring,Real.sqrt_mul (by norm_num)]
  apply (eq_div_iff (by positivity)).mpr
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),
    congrArg (fun z : ℝ => (|kernel n (k+1)| *Real.sqrt ((k:ℝ)+1))*z) (Real.sq_sqrt (by norm_num : (0:ℝ)≤2))]
open MeasureTheory intervalIntegral GoldbachAlternatingHarmonic GoldbachAlternatingConvolution
theorem bigB (ht : SmallAB) (hl : GoldbachLogOnly.LogBound) {x : ℝ} (hx : K ≤ x) :
    |B mobiusOverId x-1| ≤ 0.013 := by
  have xp : 0<x := lt_of_lt_of_le (by norm_num [K]) hx
  have x2 : 2 ≤ x := le_trans (by norm_num [K]) hx
  have boundA (u : ℝ) (hu : 1 ≤ u) : |A mobiusOverId (x/u)| ≤ Real.sqrt u*0.0065 := by
    have up : 0<u := by linarith
    have yp := div_pos xp up
    by_cases h : K ≤ x/u
    · have hp := hl (x/u) (le_trans (by norm_num [K]) h)
      have le := (I_bound (x/u)).2
      rw [I,if_pos h,←one_div] at le
      have l : 0 < Real.log (x/u) := Real.log_pos ((by norm_num [K] : 1<K).trans_le h)
      apply hp.trans
      have a : (0.03:ℝ)/Real.log (x/u) ≤ 0.0065 := by
        calc _ = 0.03*(1/Real.log (x/u)) := by ring
             _ ≤ 0.03*(1/10.7) := mul_le_mul_of_nonneg_left le (by norm_num)
             _ ≤ _ := by norm_num
      linarith only [a,Real.one_le_sqrt.mpr hu]
    · have hb := (ht _ yp (le_of_not_ge h)).1
      have hh : |A mobiusOverId (x/u)| ≤ Real.sqrt 2/Real.sqrt (x/u) :=
        (le_div_iff₀ (Real.sqrt_pos.mpr yp)).mpr (by linarith only [hb])
      have rt : 220 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) xp.le).mpr (by dsimp [K] at hx; linarith)
      have hs : Real.sqrt 2 ≤ 1.42 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
      apply hh.trans
      rw [Real.sqrt_div xp.le]
      have rat : Real.sqrt 2/Real.sqrt x ≤ 0.0065 :=
        (div_le_iff₀ (Real.sqrt_pos.mpr xp)).mpr (by linarith only [rt,hs])
      calc _ = Real.sqrt u*(Real.sqrt 2/Real.sqrt x) := by field_simp
           _ ≤ _ := mul_le_mul_of_nonneg_left rat (Real.sqrt_nonneg _)
  have imaj : IntervalIntegrable (fun u : ℝ => (0.0065*(2/3))*u^(-(3/2):ℝ)) volume 1 x := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.mul
    intro u hu
    rw [Set.uIcc_of_le (show 1≤x by linarith)] at hu
    exact (Real.continuousAt_rpow_const u _ (.inl (by linarith [hu.1]))).continuousWithinAt
  have inte : |∫ u in 1..x, A mobiusOverId (x/u)*(Real.log 2-S u)/u| ≤
      ∫ u : ℝ in 1..x, (0.0065*(2/3))*u^(-(3/2):ℝ) := by
    rw [←Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le (by linarith) _ imaj
    filter_upwards with u
    intro hu
    have up : 0 < u := by linarith [hu.1]
    have b := boundA u hu.1.le
    rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos up]
    apply (div_le_div_of_nonneg_right (mul_le_mul b (log_two_sub_S_sharp hu.1.le) (abs_nonneg _) (by positivity)) up.le).trans_eq
    have pp : Real.sqrt u*(1/u)/u = u^(-(3/2):ℝ) := by
      have t : Real.sqrt u*(1/u)/u = u^(1/2:ℝ)*u^(-1:ℝ)*u^(-1:ℝ) := by
        simp only [Real.sqrt_eq_rpow,Real.rpow_neg_one,div_eq_mul_inv,one_mul]
      rw [t,←Real.rpow_add up,←Real.rpow_add up]; norm_num
    rw [←pp]; ring
  have n0 : (0:ℝ) ∉ Set.uIcc 1 x := by rw [Set.uIcc_of_le (by linarith)]; simp
  have ib : (∫ u : ℝ in 1..x,u^(-(3/2):ℝ)) ≤ 2 := by
    rw [integral_rpow (Or.inr ⟨by norm_num,n0⟩)]
    norm_num; nlinarith [Real.rpow_nonneg xp.le (-(1/2):ℝ)]
  rw [←alternating_identity x2,abs_mul,abs_of_pos (Real.log_pos (by norm_num)),
    intervalIntegral.integral_const_mul] at inte
  apply (mul_le_mul_iff_right₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp
  linarith only [inte,ib,Real.log_two_gt_d9]
theorem allB (ht : SmallAB) (hl : GoldbachLogOnly.LogBound) {y : ℝ} (hy : 0<y) :
    |B mobiusOverId y-1| ≤ 1/Real.sqrt y + 0.013 := by
  by_cases h : K ≤ y
  · linarith only [bigB ht hl h,show 0 ≤ 1/Real.sqrt y by positivity]
  · have a := (ht y hy (le_of_not_ge h)).2
    have hh : |B mobiusOverId y-1| ≤ 1/Real.sqrt y :=
      (le_div_iff₀ (Real.sqrt_pos.mpr hy)).mpr (by linarith only [a])
    linarith
namespace GoldbachBundlePrivate36
private def dbl (k : ℕ) := 2*k+1
end GoldbachBundlePrivate36
namespace GoldbachBundlePrivate36
private theorem inj : Function.Injective dbl := fun a b h => by dsimp [dbl] at h; omega
end GoldbachBundlePrivate36
namespace GoldbachBundlePrivate36
private theorem transfer {D : ℝ} (n : ℕ) (hn : n ≠ 0) {L C : ℝ} (P : ℕ → ℝ)
    (ps : Summable P) (pp : ∀ k, 0 ≤ P k) (bound : ∀ k : ℕ,
      |kernel n (k+1)*((B mobiusOverId (D/((k:ℝ)+1))-1)-
        Real.log D*A mobiusOverId (D/((k:ℝ)+1)))| ≤
        m n k*L + |kernel n (k+1)| *C + (P (dbl k)-P k)) :
    |(∑' k : ℕ,kernel n (k+1)*(B mobiusOverId (D/((k:ℝ)+1))-
      Real.log D*A mobiusOverId (D/((k:ℝ)+1)))) - H n| ≤
      J n*L + (∑' k : ℕ,|kernel n (k+1)|)*C := by
  let h (k : ℕ) := kernel n (k+1)
  let err (k : ℕ) := h k*((B mobiusOverId (D/((k:ℝ)+1))-1)-Real.log D*A mobiusOverId (D/((k:ℝ)+1)))
  have ms : Summable (m n) := GoldbachEulerProduct.summable_shifted_moment n hn
  have hs : Summable (fun k => |h k|) := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k =>
    le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_sqrt.mpr (le_add_of_nonneg_left (Nat.cast_nonneg k)))) ms
  have p2s : Summable (fun k => P (dbl k)) := ps.comp_injective inj
  have major := ((ms.mul_right L).add (hs.mul_right C)).add (p2s.sub ps)
  have es : Summable err := Summable.of_norm_bounded major (by simpa only [Real.norm_eq_abs] using bound)
  have ds : (∑' k,P (dbl k)) ≤ ∑' k,P k :=
    Summable.tsum_le_tsum_of_inj dbl inj (fun c _ => pp c) (fun _ => le_rfl) p2s ps
  have eqa : (fun k : ℕ => h k*(B mobiusOverId (D/((k:ℝ)+1))-
      Real.log D*A mobiusOverId (D/((k:ℝ)+1)))) = fun k => err k + h k := by
    funext k; dsimp [err]; ring
  change |(∑' k,h k*(B mobiusOverId (D/((k:ℝ)+1))-Real.log D*A mobiusOverId (D/((k:ℝ)+1)))) -
    ∑' k,h k| ≤ _
  rw [eqa,es.tsum_add hs.of_abs,add_sub_cancel_right]
  apply (by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm es.norm :
    |∑' k,err k| ≤ ∑' k,|err k|).trans
  apply ((by simpa only [Real.norm_eq_abs] using es.norm : Summable (fun k => |err k|)).tsum_mono major bound).trans
  rw [((ms.mul_right L).add (hs.mul_right C)).tsum_add (p2s.sub ps),
    (ms.mul_right L).tsum_add (hs.mul_right C),p2s.tsum_sub ps,tsum_mul_right,tsum_mul_right]
  change J n*L+_*C+_ ≤ _
  linarith only [ds]
end GoldbachBundlePrivate36
theorem convolutionBoundTo {cap b₀ : ℝ} (bh : ∀ {y : ℝ}, 0 < y → y ≤ cap → |B mobiusOverId y-1| ≤ 1/Real.sqrt y+b₀)
    (hs : StrongA) (ha : SmallAB) (hl : LogBoundTo cap)
    {n : ℕ} (hn : n ≠ 0) (he : Even n) {D : ℝ} (hD : D = (cutoff n:ℝ)) (h1 : 1 ≤ D) (dc : D ≤ cap) {U V : ℝ}
    (bounds : ∀ r : ℝ, 0<r → Real.log D*I (D/r) ≤ U+Real.sqrt r*V) :
    |mainTerm n-H n| ≤ J n*((1+0.56*Real.log D)/Real.sqrt D) +
      (∑' k : ℕ,|kernel n (k+1)|)*(b₀+0.03*U) + J n*(0.03*V) := by
  have dp : 0<D := by linarith
  have sd := Real.sqrt_pos.mpr dp
  have ld := Real.log_nonneg h1
  let P (k : ℕ) := m n k*credit (D/((k:ℝ)+1))*(Real.log D/Real.sqrt D)
  have mp (k : ℕ) : 0 ≤ m n k := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have pp (k : ℕ) : 0 ≤ P k := mul_nonneg (mul_nonneg (mp k) (credit_range _).1) (div_nonneg ld sd.le)
  have ps : Summable P := by
    apply Summable.of_nonneg_of_le pp _ (((GoldbachEulerProduct.summable_shifted_moment n hn).mul_right 2).mul_right (Real.log D/Real.sqrt D))
    intro k; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (credit_range _).2 (mp k)) (div_nonneg ld sd.le)
  have point (k : ℕ) : |kernel n (k+1)*((B mobiusOverId (D/((k:ℝ)+1))-1)-Real.log D*A mobiusOverId (D/((k:ℝ)+1)))| ≤
      m n k*((1+0.56*Real.log D)/Real.sqrt D+0.03*V)+|kernel n (k+1)| *(b₀+0.03*U)+(P (dbl k)-P k) := by
    let r : ℝ := (k:ℝ)+1
    have rp : 0<r := by dsimp [r];positivity
    have yy : D/((dbl k:ℕ)+1:ℝ) = D/r/2 := by dsimp [dbl,r];push_cast;field_simp; ring
    have xP : P (dbl k) = (m n k/Real.sqrt 2)*credit (D/r/2)*(Real.log D/Real.sqrt D) := by
      dsimp only [P]; rw [yy,dbl,m_double n k he]
    rw [xP,abs_mul]
    have rc : 1 ≤ r := by dsimp [r]; linarith only [Nat.cast_nonneg (α := ℝ) k]
    have yc : D/r ≤ cap := (div_le_self dp.le rc).trans dc
    have aa := mul_le_mul_of_nonneg_left (amort_A_to hs ha hl (div_pos dp rp) yc) ld
    have bb := bh (div_pos dp rp) yc
    have ii := bounds r rp
    rw [Real.sqrt_div dp.le] at aa bb
    have tr := abs_sub (B mobiusOverId (D/r)-1) (Real.log D*A mobiusOverId (D/r))
    rw [abs_mul,abs_of_nonneg ld] at tr
    have q : |(B mobiusOverId (D/r)-1)-Real.log D*A mobiusOverId (D/r)| ≤
        Real.sqrt r*((1+0.56*Real.log D)/Real.sqrt D+0.03*V)+(b₀+0.03*U)+
        (Real.sqrt r/Real.sqrt 2*credit (D/r/2)-Real.sqrt r*credit (D/r))*(Real.log D/Real.sqrt D) := by
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv] at aa bb ii tr ⊢
      linarith only [aa,bb,ii,tr]
    apply (mul_le_mul_of_nonneg_left q (abs_nonneg (kernel n (k+1)))).trans_eq
    dsimp [P,m,r]; ring
  have b := transfer n hn P ps pp point
  rw [mainTerm,mainTerm_eq_tsum,←hD]
  exact b.trans_eq (by ring)
theorem convolutionBound {b₀ : ℝ} (bh : ∀ {y : ℝ}, 0 < y → |B mobiusOverId y-1| ≤ 1/Real.sqrt y+b₀)
    (hs : StrongA) (ha : SmallAB) (hl : GoldbachLogOnly.LogBound)
    {n : ℕ} (hn : n ≠ 0) (he : Even n) {D : ℝ} (hD : D = (cutoff n:ℝ)) (h1 : 1 ≤ D) {U V : ℝ}
    (bounds : ∀ r : ℝ, 0<r → Real.log D*I (D/r) ≤ U+Real.sqrt r*V) :
    |mainTerm n-H n| ≤ J n*((1+0.56*Real.log D)/Real.sqrt D) +
      (∑' k : ℕ,|kernel n (k+1)|)*(b₀+0.03*U) + J n*(0.03*V) :=
  convolutionBoundTo (cap := D) (fun h _ => bh h) hs ha (fun y hy _ => hl y hy) hn he hD h1 le_rfl bounds
theorem convolution (hs : StrongA) (ha : SmallAB) (hl : GoldbachLogOnly.LogBound)
    {n : ℕ} (hn : n ≠ 0) (he : Even n) {D : ℝ} (hD : D = (cutoff n:ℝ)) (h1 : 1 ≤ D) {U V : ℝ}
    (bounds : ∀ r : ℝ, 0<r → Real.log D*I (D/r) ≤ U+Real.sqrt r*V) :
    |mainTerm n-H n| ≤ J n*((1+0.56*Real.log D)/Real.sqrt D) +
      (∑' k : ℕ,|kernel n (k+1)|)*(0.013+0.03*U) + J n*(0.03*V) :=
  convolutionBound (fun h => allB ha hl h) hs ha hl hn he hD h1 bounds
theorem split_I {D r : ℝ} (hd : 1 ≤ D) (hr : 0 < r) :
    Real.log D * I (D/r) ≤ 2 + (Real.log D/10.7)*Real.sqrt r/D^(1/4:ℝ) := by
  have dp : 0 < D := lt_of_lt_of_le zero_lt_one hd
  have ld := Real.log_nonneg hd
  have rp : 0 < D^(1/4:ℝ) := Real.rpow_pos_of_pos dp _
  have extra : 0 ≤ (Real.log D/10.7)*Real.sqrt r/D^(1/4:ℝ) := by positivity
  by_cases h : D ≤ (D/r)^2
  · apply le_trans _ (le_add_of_nonneg_right extra)
    unfold I
    split_ifs with hy
    · have hp : 0 < Real.log (D/r) := Real.log_pos ((by norm_num [K] : 1<K).trans_le hy)
      have hl := Real.log_le_log dp h
      rw [Real.log_pow] at hl
      rw [← div_eq_mul_inv]
      exact (div_le_iff₀ (by linarith)).mpr (by linarith)
    · simp
  · have dr : D ≤ r^2 := by
      have z : (D/r)^2 < D := lt_of_not_ge h
      rw [div_pow] at z
      have z' := (div_lt_iff₀ (sq_pos_of_pos hr)).mp z
      by_contra! hz
      nlinarith only [z',mul_le_mul_of_nonneg_left hz.le dp.le]
    have hg : D^(1/4:ℝ) ≤ Real.sqrt r := calc
      _ ≤ (r^2)^(1/4:ℝ) := Real.rpow_le_rpow dp.le dr (by norm_num)
      _ = _ := by rw [← Real.rpow_natCast,← Real.rpow_mul hr.le,Real.sqrt_eq_rpow]; norm_num
    have hx := mul_le_mul_of_nonneg_left ((I_bound (D/r)).2) ld
    have hh := mul_le_mul_of_nonneg_left hg (show 0 ≤ Real.log D/10.7 by positivity)
    have hq := (le_div_iff₀ rp).mpr hh
    rw [mul_one_div] at hx
    exact (hx.trans hq).trans (le_add_of_nonneg_left (by norm_num))
end GoldbachDyadicMoment
end

section
namespace GoldbachScalarBlock24576
open GoldbachFastScalar ArithmeticFunction
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
def at22528 : Box := ⟨-783785639995653,-783785639242037,1000105573282547454,1000105840455779519⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem prefix22528 : Prefix 22528 at22528 :=
  extendPrefix moebius 20480 2048 22528 GoldbachScalarBlock20480.at20480 at22528 (by decide) rfl
    GoldbachScalarBlock20480.prefix20480 (fun _ _ _ => rfl) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
def at24576 : Box := ⟨-2101123802910437,-2101123802155576,999980155789882153,999980422963405445⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem prefix24576 : Prefix 24576 at24576 :=
  extendPrefix moebius 22528 2048 24576 at22528 at24576 (by decide) rfl
    prefix22528 (fun _ _ _ => rfl) (by decide +kernel)
end GoldbachScalarBlock24576
end

section
namespace GoldbachDyadicCard
open GoldbachConvolution GoldbachEulerKernel GoldbachMiddle GoldbachCutoff GoldbachMomentBridge
open GoldbachCardReduction GoldbachDyadicMoment GoldbachLogOnly GoldbachLargeError
theorem shape {D t q p a : ℝ} {k : ℕ} (bound : t ≤ D)
    (tlo : (2:ℝ)^8 ≤ t) (thi : t ≤ (2:ℝ)^k) (qp : 0<q) (pp : 0≤p)
    (pow : (t+1)^4 ≤ p^57) (ap : 0≤a) (rt : a^2 ≤ t)
    (check : (0.4*38/q)*p*(2.5+1.415*(k*0.694)) < a) :
    38*(D+1)^(4/57:ℝ)*(1+0.56*Real.log D) < q*Real.sqrt D := by
  have tp : 0<t := lt_of_lt_of_le (by norm_num) tlo
  have dp : 1≤D := ((by norm_num : (1:ℝ) ≤ 2^8).trans tlo).trans bound
  have pwr := fractionPower (show 0≤t+1 by linarith) pp pow
  have sl := (Real.le_sqrt ap tp.le).mpr rt
  have l := Real.log_le_log tp thi
  rw [Real.log_pow (2:ℝ) k] at l
  have lup : Real.log t ≤ (k:ℝ)*0.694 := l.trans (mul_le_mul_of_nonneg_left
    (by linarith only [Real.log_two_lt_d9]) (Nat.cast_nonneg k))
  have sq : Real.sqrt 2 ≤ 1.415 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have pos : 0 ≤ Real.log t := Real.log_nonneg ((by norm_num : (1:ℝ)≤2^8).trans tlo)
  have base : (0.4*38/q)*(t+1)^(4/57:ℝ)*(2.5+Real.sqrt 2*Real.log t) < Real.sqrt t := calc
    _ ≤ (0.4*38/q)*p*(2.5+1.415*((k:ℝ)*0.694)) := by gcongr
    _ < a := check
    _ ≤ _ := sl
  have h := propagate (show 0≤0.4*38/q by positivity) tp bound (by norm_num : (0:ℝ)≤2.5) (logLower _ tlo) base
  have low : 1.4 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have cmp : 1+0.56*Real.log D ≤ 0.4*(2.5+Real.sqrt 2*Real.log D) := by
    nlinarith only [mul_le_mul_of_nonneg_right low (Real.log_nonneg dp)]
  have h' : (0.4*38*(D+1)^(4/57:ℝ)*(2.5+Real.sqrt 2*Real.log D))/q < Real.sqrt D := by
    convert h using 1; ring
  have h'' := (div_lt_iff₀ qp).mp h'
  have w := mul_le_mul_of_nonneg_left cmp (show 0≤38*(D+1)^(4/57:ℝ) by positivity)
  linarith only [w,h'']
namespace GoldbachBundlePrivate38
private theorem regular_range (hs : StrongA) (ht : SmallAB) (hl : LogBound) {n : ℕ} (hn : n ≠ 0)
    (he : Even n) {D : ℝ} (hd : D = (cutoff n:ℝ)) (h1 : 1 ≤ D)
    {L q : ℝ} (hL : 0 ≤ L) (logle : Real.log D ≤ L)
    (shape : 38*(D+1)^(4/57:ℝ)*(1+0.56*Real.log D) < q*Real.sqrt D)
    (check : q+10*(0.013+0.03*(L/10.7)) < 1) : 1 < mainTerm n := by
  have mass : 1 < H n := GoldbachMass.kernel_mass_gt_one hn he
  have w := GoldbachAbsoluteMass.absolute_le_ten_margin n hn he
  have hj := moment_cutoff n hn he
  rw [← hd] at hj
  have ep := convolution hs ht hl hn he hd h1 (U:=L/10.7) (V:=0) (fun r _ => by
    rw [mul_zero,add_zero]
    exact (mul_le_mul logle (I_bound (D/r)).2 (I_bound _).1 hL).trans_eq (by ring))
  simp only [mul_zero,add_zero] at ep
  have dp : 0<D := by linarith
  have sd := Real.sqrt_pos.mpr dp
  have beta : 0 ≤ (1+0.56*Real.log D)/Real.sqrt D := by positivity [Real.log_nonneg h1]
  have first : J n*((1+0.56*Real.log D)/Real.sqrt D) ≤ q*(H n-1) := by
    apply (mul_le_mul_of_nonneg_right hj beta).trans
    rw [←mul_div_assoc]
    apply (div_le_iff₀ sd).mpr
    have m := mul_le_mul_of_nonneg_left shape.le (show 0 ≤ H n-1 by linarith)
    linarith only [m]
  have last := mul_le_mul_of_nonneg_right w (show 0 ≤ (0.013+0.03*(L/10.7)) by positivity)
  change _ ≤ 10*(H n-1)*_ at last
  have ck := mul_lt_mul_of_pos_right check (show 0 < H n-1 by linarith)
  linarith only [first,last,ep,ck,neg_le_abs (mainTerm n-H n)]
end GoldbachBundlePrivate38
open GoldbachBundlePrivate38
theorem analytic (hs : StrongA) (ht : SmallAB) (hl : LogBound)
    {n : ℕ} (hn : n ≠ 0) (he : Even n) (h10 : 10^7 ≤ cutoff n) : 1 < mainTerm n := by
  let D : ℝ := cutoff n
  have h7 : 10^7 ≤ D := by dsimp [D];exact_mod_cast h10
  have d1 : 1≤D := by linarith
  have dp : 0<D := by linarith
  have ld := Real.log_nonneg d1
  by_cases cut0 : D ≤ 15000000
  · have z := Real.log_le_log dp (cut0.trans (by norm_num : (15000000:ℝ) ≤ 2^24))
    rw [Real.log_pow (2:ℝ) 24] at z; push_cast at z
    apply regular_range hs ht hl hn he rfl d1 (q:=0.4) (by norm_num : (0:ℝ)≤16.7)
      (z.trans (by linarith only [Real.log_two_lt_d9])) _ (by norm_num)
    exact shape (t:=10^7) (p:=3.11) (a:=3162) (k:=24) (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases cut1 : D ≤ 10^8
  · have z := Real.log_le_log dp (cut1.trans (by norm_num : (10^8:ℝ) ≤ 2^27))
    rw [Real.log_pow (2:ℝ) 27] at z; push_cast at z
    apply regular_range hs ht hl hn he rfl d1 (q:=0.335) (by norm_num : (0:ℝ)≤19)
      (z.trans (by linarith only [Real.log_two_lt_d9])) _ (by norm_num)
    exact shape (t:=15000000) (p:=3.2) (a:=3872) (k:=24) (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases cut2 : D ≤ 10^10
  · have z := Real.log_le_log dp (cut2.trans (by norm_num : (10^10:ℝ) ≤ 2^34))
    rw [Real.log_pow (2:ℝ) 34] at z; push_cast at z
    apply regular_range hs ht hl hn he rfl d1 (q:=0.2) (by norm_num : (0:ℝ)≤23.6)
      (z.trans (by linarith only [Real.log_two_lt_d9])) _ (by norm_num)
    exact shape (t:=10^8) (p:=3.7) (a:=10000) (k:=27) (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases cut3 : D ≤ 10^12
  · have z := Real.log_le_log dp (cut3.trans (by norm_num : (10^12:ℝ) ≤ 2^40))
    rw [Real.log_pow (2:ℝ) 40] at z; push_cast at z
    apply regular_range hs ht hl hn he rfl d1 (q:=0.04) (by norm_num : (0:ℝ)≤28)
      (z.trans (by linarith only [Real.log_two_lt_d9])) _ (by norm_num)
    exact shape (t:=10^10) (p:=5.1) (a:=100000) (k:=34) (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 : 10^12 ≤ D := le_of_not_ge cut3
  have mass : 1 < H n := GoldbachMass.kernel_mass_gt_one hn he
  have w := GoldbachAbsoluteMass.absolute_le_ten_margin n hn he
  have hj := moment_cutoff n hn he
  obtain ⟨loss1,loss2⟩ := large_losses h12 mass hj
  have e := convolution hs ht hl hn he (D:=D) rfl d1 (U:=2) (V:=Real.log D/(10.7*D^(1/4:ℝ))) (fun r hr => by
    have h := split_I d1 hr
    convert h using 1; ring)
  have jpos : 0 ≤ J n := tsum_nonneg (fun _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
  have comp : J n*((1+0.56*Real.log D)/Real.sqrt D) ≤
      0.4*(J n*((8+(3/2)*Real.log D)/Real.sqrt D)) := by
    have hx : 1+0.56*Real.log D ≤ 0.4*(8+(3/2)*Real.log D) := by linarith only [ld]
    have c := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hx (Real.sqrt_nonneg D)) jpos
    exact c.trans_eq (by ring)
  have extra : J n*(0.03*(Real.log D/(10.7*D^(1/4:ℝ)))) =
      (75/10.7)*(J n*(Real.log D/(2500*D^(1/4:ℝ)))) := by ring
  rw [extra] at e
  change _ ≤ 10*(H n-1) at w
  linarith only [loss1,loss2,mass,w,comp,e,neg_le_abs (mainTerm n-H n)]
theorem card_from_tables (hFinite : FiniteCutoffs) (hs : StrongA) (ht : SmallAB) (hl : LogBound) :
    ∀ n : ℕ, 50000 < n → Even n → 1 < mainTerm n := by
  intro n hn he
  by_cases h : cutoff n < 10^7
  · exact hFinite n hn he h
  · exact analytic hs ht hl (by omega) he (le_of_not_gt h)
end GoldbachDyadicCard
end

section
namespace GoldbachScalarEnvelope
open GoldbachConvolution GoldbachEulerKernel GoldbachDyadicMoment GoldbachLogOnly
open GoldbachAlternatingHarmonic GoldbachAlternatingConvolution MeasureTheory intervalIntegral
theorem A_bound_to (hs : StrongA) (ht : SmallAB) {cap : ℝ} (hl : LogBoundTo cap) {y : ℝ} (hy : 0 < y) (yc : y ≤ cap) :
    |A mobiusOverId y| ≤ 0.00281 + 0.56/Real.sqrt y + 1.72/y := by
  have sy := Real.sqrt_pos.mpr hy
  by_cases h : K ≤ y
  · have hlog := hl y ((by norm_num [K] : (11815:ℝ)≤K).trans h) yc
    have hh := (I_bound y).2
    rw [I,if_pos h,←one_div] at hh
    have b := mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤0.03)
    have v : 0.03/Real.log y ≤ 0.00281 := by
      rw [div_eq_mul_inv]; simpa only [one_div] using b.trans (by norm_num : 0.03*(1/10.7:ℝ) ≤ 0.00281)
    linarith only [hlog,v,show 0 ≤ 0.56/Real.sqrt y by positivity,show 0 ≤ 1.72/y by positivity]
  by_cases h4 : 4 ≤ y
  · have hb := hs y h4 (le_of_not_ge h)
    have h' : |A mobiusOverId y| ≤ 0.56/Real.sqrt y :=
      (le_div_iff₀ sy).mpr (by linarith only [hb])
    linarith only [h',show 0 ≤ 1.72/y by positivity]
  · have small := (ht y hy (le_of_not_ge h)).1
    have sy2 : Real.sqrt y ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    have sq2 : Real.sqrt 2 ≤ 1.42 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    have frac : 0.86/Real.sqrt y ≤ 1.72/y := by
      apply (div_le_div_iff₀ sy hy).mpr
      have k := mul_le_mul_of_nonneg_right sy2 sy.le
      nlinarith only [k,Real.sq_sqrt hy.le]
    have hp : |A mobiusOverId y| ≤ 1.42/Real.sqrt y :=
      (le_div_iff₀ sy).mpr (by linarith only [sq2,small])
    simp only [div_eq_mul_inv] at hp frac ⊢
    linarith only [hp,frac]
theorem A_bound (hs : StrongA) (ht : SmallAB) (hl : LogBound) {y : ℝ} (hy : 0 < y) :
    |A mobiusOverId y| ≤ 0.00281 + 0.56/Real.sqrt y + 1.72/y :=
  A_bound_to hs ht (cap := y) (fun z hz _ => hl z hz) hy le_rfl
namespace GoldbachBundlePrivate39
private theorem log_over_sqrt {x : ℝ} (hx : K ≤ x) : Real.log x / Real.sqrt x ≤ 0.051 := by
  have kp : (0:ℝ)<K := by norm_num [K]
  have lk := Real.log_le_log (by norm_num : (0:ℝ)<2^4) (by norm_num [K] : (2:ℝ)^4 ≤ K)
  rw [Real.log_pow] at lk
  norm_num at lk
  have e : Real.exp 2 ≤ K := (Real.le_log_iff_exp_le kp).mp (by linarith only [lk,Real.log_two_gt_d9])
  apply (Real.log_div_sqrt_antitoneOn (show K ∈ Set.Ici (Real.exp 2) from e) (e.trans hx) hx).trans
  have up := Real.log_le_log kp (by norm_num [K] : K ≤ (2:ℝ)^16)
  rw [Real.log_pow] at up
  have sq : 220 ≤ Real.sqrt K := (Real.le_sqrt (by norm_num) kp.le).mpr (by norm_num [K])
  norm_num at up lk
  exact (div_le_iff₀ (Real.sqrt_pos.mpr kp)).mpr (by linarith only [up,sq,Real.log_two_lt_d9])
end GoldbachBundlePrivate39
open GoldbachBundlePrivate39
theorem allB_to (hs : StrongA) (ht : SmallAB) {cap : ℝ} (hl : LogBoundTo cap) {x : ℝ} (xp : 0<x) (xc : x ≤ cap) :
    |B mobiusOverId x-1| ≤ 1/Real.sqrt x + 0.0035 := by
  have sx := Real.sqrt_pos.mpr xp
  by_cases hx : K ≤ x
  swap
  · have z := (ht x xp (le_of_not_ge hx)).2
    have a : |B mobiusOverId x-1| ≤ 1/Real.sqrt x := (le_div_iff₀ sx).mpr (by linarith only [z])
    linarith
  have x2 := (by norm_num [K] : (2:ℝ) ≤ K).trans hx
  have x1 : 1 ≤ x := by linarith
  have nz : (0:ℝ) ∉ Set.uIcc 1 x := by rw [Set.uIcc_of_le x1];simp
  let a : ℝ := 0.00281*(2/3)
  let b : ℝ := (0.56/Real.sqrt x)*(2/3)
  let c : ℝ := (1.72/x)*(2/3)
  have integr (j t : ℝ) : IntervalIntegrable (fun u : ℝ => j*u^t) volume 1 x := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.mul
    intro u hu
    rw [Set.uIcc_of_le x1] at hu
    exact (Real.continuousAt_rpow_const u _ (.inl (by linarith [hu.1]))).continuousWithinAt
  have ic : IntervalIntegrable (fun u : ℝ => c*u⁻¹) volume 1 x := by
    simpa only [Real.rpow_neg_one] using integr c (-1)
  have major := ((integr a (-2)).add (integr b (-(3/2)))).add ic
  have p : |∫ u in 1..x, A mobiusOverId (x/u)*(Real.log 2-S u)/u| ≤
      ∫ u : ℝ in 1..x, (a*u^(-2:ℝ)+b*u^(-(3/2):ℝ))+c*u⁻¹ := by
    rw [←Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le x1 _ major
    filter_upwards with u
    intro hu
    have up : 0 < u := by linarith [hu.1]
    have ab := A_bound_to hs ht hl (div_pos xp up) ((div_le_self xp.le hu.1.le).trans xc)
    rw [Real.sqrt_div xp.le] at ab
    rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos up]
    apply (div_le_div_of_nonneg_right (mul_le_mul ab (log_two_sub_S_sharp hu.1.le) (abs_nonneg _) (by positivity)) up.le).trans_eq
    have h2 : u^(-2:ℝ) = u⁻¹*u⁻¹ := by rw [←Real.rpow_neg_one,←Real.rpow_add up]; norm_num
    have h3 : u^(-(3/2):ℝ) = Real.sqrt u*u⁻¹*u⁻¹ := by
      rw [Real.sqrt_eq_rpow,←Real.rpow_neg_one,←Real.rpow_add up,←Real.rpow_add up];norm_num
    rw [h2,h3];dsimp only [a,b,c];field_simp
  rw [← alternating_identity x2,abs_mul,abs_of_pos (Real.log_pos (by norm_num)),
    intervalIntegral.integral_add ((integr a (-2)).add (integr b (-(3/2)))) ic,
    intervalIntegral.integral_add (integr a (-2)) (integr b (-(3/2))),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    integral_inv nz,div_one] at p
  have e2 : (∫ u : ℝ in 1..x,u^(-2:ℝ)) ≤ 1 := by
    rw [integral_rpow (Or.inr ⟨by norm_num,nz⟩)]
    norm_num; linarith only [Real.rpow_nonneg xp.le (-1)]
  have e3 : (∫ u : ℝ in 1..x,u^(-(3/2):ℝ)) ≤ 2 := by
    rw [integral_rpow (Or.inr ⟨by norm_num,nz⟩)]
    norm_num;nlinarith only [Real.rpow_nonneg xp.le (-(1/2):ℝ)]
  have m2 := mul_le_mul_of_nonneg_left e2 (show 0≤a by dsimp [a];positivity)
  have m3 := mul_le_mul_of_nonneg_left e3 (show 0≤b by dsimp [b];positivity)
  have log := (div_le_iff₀ sx).mp (log_over_sqrt hx)
  have l' : Real.log x / x ≤ 0.051/Real.sqrt x := by
    apply (div_le_div_iff₀ xp sx).mpr
    have h := mul_le_mul_of_nonneg_right log sx.le
    nlinarith only [h,Real.sq_sqrt xp.le]
  have ml := mul_le_mul_of_nonneg_left l' (by norm_num : (0:ℝ)≤1.72*(2/3))
  have sl : 220 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) xp.le).mpr (by dsimp [K] at hx;linarith)
  have ir : 1/Real.sqrt x ≤ 1/220 := (div_le_div_iff₀ sx (by norm_num)).mpr (by linarith)
  have trueL := mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le (show 0 ≤ 1/Real.sqrt x + 0.0035 by positivity)
  apply (mul_le_mul_iff_right₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp
  dsimp only [a,b,c] at m2 m3 p
  simp only [div_eq_mul_inv] at p m2 m3 ml ir trueL ⊢
  linarith only [p,m2,m3,ml,ir,trueL]
theorem allB (hs : StrongA) (ht : SmallAB) (hl : LogBound) {x : ℝ} (xp : 0<x) :
    |B mobiusOverId x-1| ≤ 1/Real.sqrt x + 0.0035 :=
  allB_to hs ht (cap := x) (fun z hz _ => hl z hz) xp le_rfl
end GoldbachScalarEnvelope
end

section
namespace GoldbachScalarBlock28672
open GoldbachFastScalar ArithmeticFunction
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
def at26624 : Box := ⟨474899204365273,474899205121381,999951160552083872,999951427725730578⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem prefix26624 : Prefix 26624 at26624 :=
  extendPrefix moebius 24576 2048 26624 GoldbachScalarBlock24576.at24576 at26624 (by decide) rfl
    GoldbachScalarBlock24576.prefix24576 (fun _ _ _ => rfl) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
def at28672 : Box := ⟨-324671737162498,-324671736405142,999952649735200969,999952916908938722⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem prefix28672 : Prefix 28672 at28672 :=
  extendPrefix moebius 26624 2048 28672 at26624 at28672 (by decide) rfl
    prefix26624 (fun _ _ _ => rfl) (by decide +kernel)
end GoldbachScalarBlock28672
end

section
namespace GoldbachScalarBlock32768
open GoldbachFastScalar ArithmeticFunction
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
def at30720 : Box := ⟨947665742638038,947665743396640,999966125185106853,999966392358944667⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem prefix30720 : Prefix 30720 at30720 :=
  extendPrefix moebius 28672 2048 30720 GoldbachScalarBlock28672.at28672 at30720 (by decide) rfl
    GoldbachScalarBlock28672.prefix28672 (fun _ _ _ => rfl) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
def at32768 : Box := ⟨921228817298976,921228818058818,1000063039354711053,1000063306528697316⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem prefix32768 : Prefix 32768 at32768 :=
  extendPrefix moebius 30720 2048 32768 at30720 at32768 (by decide) rfl
    prefix30720 (fun _ _ _ => rfl) (by decide +kernel)
end GoldbachScalarBlock32768
end

section
namespace GoldbachStrongScalar
open GoldbachFastScalar GoldbachConvolution GoldbachEulerKernel ArithmeticFunction
namespace GoldbachBundlePrivate42
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
private theorem part16384 : Bound 16384 18432 :=
  checkCells_sound (n:=16384) (k:=2048) (by decide) GoldbachScalar16384.prefix16384.1 (by decide) (by decide +kernel)
end GoldbachBundlePrivate42
open GoldbachBundlePrivate42
namespace GoldbachBundlePrivate42
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
private theorem part18432 : Bound 18432 20480 :=
  checkCells_sound (n:=18432) (k:=2048) (by decide) GoldbachScalarBlock20480.prefix18432.1 (by decide) (by decide +kernel)
end GoldbachBundlePrivate42
namespace GoldbachBundlePrivate42
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
private theorem part20480 : Bound 20480 22528 :=
  checkCells_sound (n:=20480) (k:=2048) (by decide) GoldbachScalarBlock20480.prefix20480.1 (by decide) (by decide +kernel)
end GoldbachBundlePrivate42
namespace GoldbachBundlePrivate42
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
private theorem part22528 : Bound 22528 24576 :=
  checkCells_sound (n:=22528) (k:=2048) (by decide) GoldbachScalarBlock24576.prefix22528.1 (by decide) (by decide +kernel)
end GoldbachBundlePrivate42
namespace GoldbachBundlePrivate42
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
private theorem part24576 : Bound 24576 26624 :=
  checkCells_sound (n:=24576) (k:=2048) (by decide) GoldbachScalarBlock24576.prefix24576.1 (by decide) (by decide +kernel)
end GoldbachBundlePrivate42
namespace GoldbachBundlePrivate42
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
private theorem part26624 : Bound 26624 28672 :=
  checkCells_sound (n:=26624) (k:=2048) (by decide) GoldbachScalarBlock28672.prefix26624.1 (by decide) (by decide +kernel)
end GoldbachBundlePrivate42
namespace GoldbachBundlePrivate42
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
private theorem part28672 : Bound 28672 30720 :=
  checkCells_sound (n:=28672) (k:=2048) (by decide) GoldbachScalarBlock28672.prefix28672.1 (by decide) (by decide +kernel)
end GoldbachBundlePrivate42
namespace GoldbachBundlePrivate42
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
private theorem part30720 : Bound 30720 32768 :=
  checkCells_sound (n:=30720) (k:=2048) (by decide) GoldbachScalarBlock32768.prefix30720.1 (by decide) (by decide +kernel)
end GoldbachBundlePrivate42
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem band32768 : Bound 16384 32768 :=
  join part16384 (join part18432 (join part20480 (join part22528 (join part24576 (join part26624 (join part28672 (part30720)))))))
end GoldbachStrongScalar
end

section
namespace GoldbachScalarBlock40960
open GoldbachFastScalar ArithmeticFunction
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
def at34816 : Box := ⟨-754475666743704,-754475665982618,1000050113370219869,1000050380544283113⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem prefix34816 : Prefix 34816 at34816 :=
  extendPrefix moebius 32768 2048 34816 GoldbachScalarBlock32768.at32768 at34816 (by decide) rfl
    GoldbachScalarBlock32768.prefix32768 (fun _ _ _ => rfl) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
def at36864 : Box := ⟨-102920156552305,-102920155789972,1000035241851669933,1000035509025793197⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem prefix36864 : Prefix 36864 at36864 :=
  extendPrefix moebius 34816 2048 36864 at34816 at36864 (by decide) rfl
    prefix34816 (fun _ _ _ => rfl) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
def at38912 : Box := ⟨-437648191760582,-437648190997013,1000002644585071958,1000002911759262238⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem prefix38912 : Prefix 38912 at38912 :=
  extendPrefix moebius 36864 2048 38912 at36864 at38912 (by decide) rfl
    prefix36864 (fun _ _ _ => rfl) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
def at40960 : Box := ⟨-108525214883356,-108525214118540,999992185688776603,999992452863016180⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem prefix40960 : Prefix 40960 at40960 :=
  extendPrefix moebius 38912 2048 40960 at38912 at40960 (by decide) rfl
    prefix38912 (fun _ _ _ => rfl) (by decide +kernel)
end GoldbachScalarBlock40960
end

section
namespace GoldbachScalarBlock49152
open GoldbachFastScalar ArithmeticFunction
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
def at43008 : Box := ⟨-1771650438946177,-1771650438180107,999950924954333570,999951192128636869⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem prefix43008 : Prefix 43008 at43008 :=
  extendPrefix moebius 40960 2048 43008 GoldbachScalarBlock40960.at40960 at43008 (by decide) rfl
    GoldbachScalarBlock40960.prefix40960 (fun _ _ _ => rfl) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
def at45056 : Box := ⟨17582209747795,17582210515111,999927614006486539,999927881180841719⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem prefix45056 : Prefix 45056 at45056 :=
  extendPrefix moebius 43008 2048 45056 at43008 at45056 (by decide) rfl
    prefix43008 (fun _ _ _ => rfl) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
def at47104 : Box := ⟨1033705014060626,1033705014829193,999946925381917825,999947192556320114⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem prefix47104 : Prefix 47104 at47104 :=
  extendPrefix moebius 45056 2048 47104 at45056 at47104 (by decide) rfl
    prefix45056 (fun _ _ _ => rfl) (by decide +kernel)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
def at49152 : Box := ⟨1642026006570999,1642026007340807,1000009528656236795,1000009795830701827⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem prefix49152 : Prefix 49152 at49152 :=
  extendPrefix moebius 47104 2048 49152 at47104 at49152 (by decide) rfl
    prefix47104 (fun _ _ _ => rfl) (by decide +kernel)
end GoldbachScalarBlock49152
end

section
namespace GoldbachStrongScalar
open GoldbachFastScalar GoldbachConvolution GoldbachEulerKernel GoldbachScalarBlock49152
open ArithmeticFunction
theorem joint {y : ℝ} (hy : 0 < y) (hu : y ≤ 49152) :
    Real.sqrt y * |A mobiusOverId y| ≤ Real.sqrt 2 ∧
    Real.sqrt y * |B mobiusOverId y - 1| ≤ 1 := by
  rcases hu.lt_or_eq with h | rfl
  · exact prefix49152.2 y hy h
  · let s := advance 49152 (moebius 49153) at49152
    exact cellOK_sound (n:=49152) (w:=s) (by decide) prefix49152.1
       (advance_valid _ (by decide) _ prefix49152.1) (by decide +kernel)
       (by norm_num) (by norm_num)
end GoldbachStrongScalar
end

section
namespace GoldbachStrongScalar
open GoldbachFastScalar GoldbachConvolution GoldbachEulerKernel ArithmeticFunction
namespace GoldbachBundlePrivate46
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
private theorem part32768 : Bound 32768 34816 :=
  checkCells_sound (n:=32768) (k:=2048) (by decide) GoldbachScalarBlock32768.prefix32768.1 (by decide) (by decide +kernel)
end GoldbachBundlePrivate46
open GoldbachBundlePrivate46
namespace GoldbachBundlePrivate46
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
private theorem part34816 : Bound 34816 36864 :=
  checkCells_sound (n:=34816) (k:=2048) (by decide) GoldbachScalarBlock40960.prefix34816.1 (by decide) (by decide +kernel)
end GoldbachBundlePrivate46
namespace GoldbachBundlePrivate46
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
private theorem part36864 : Bound 36864 38912 :=
  checkCells_sound (n:=36864) (k:=2048) (by decide) GoldbachScalarBlock40960.prefix36864.1 (by decide) (by decide +kernel)
end GoldbachBundlePrivate46
namespace GoldbachBundlePrivate46
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
private theorem part38912 : Bound 38912 40960 :=
  checkCells_sound (n:=38912) (k:=2048) (by decide) GoldbachScalarBlock40960.prefix38912.1 (by decide) (by decide +kernel)
end GoldbachBundlePrivate46
namespace GoldbachBundlePrivate46
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
private theorem part40960 : Bound 40960 43008 :=
  checkCells_sound (n:=40960) (k:=2048) (by decide) GoldbachScalarBlock40960.prefix40960.1 (by decide) (by decide +kernel)
end GoldbachBundlePrivate46
namespace GoldbachBundlePrivate46
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
private theorem part43008 : Bound 43008 45056 :=
  checkCells_sound (n:=43008) (k:=2048) (by decide) GoldbachScalarBlock49152.prefix43008.1 (by decide) (by decide +kernel)
end GoldbachBundlePrivate46
namespace GoldbachBundlePrivate46
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
private theorem part45056 : Bound 45056 47104 :=
  checkCells_sound (n:=45056) (k:=2048) (by decide) GoldbachScalarBlock49152.prefix45056.1 (by decide) (by decide +kernel)
end GoldbachBundlePrivate46
namespace GoldbachBundlePrivate46
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
private theorem part47104 : Bound 47104 49152 :=
  checkCells_sound (n:=47104) (k:=2048) (by decide) GoldbachScalarBlock49152.prefix47104.1 (by decide) (by decide +kernel)
end GoldbachBundlePrivate46
namespace GoldbachBundlePrivate46
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
private theorem part49152 : Bound 49152 49153 :=
  checkCells_sound (n:=49152) (k:=1) (by decide) GoldbachScalarBlock49152.prefix49152.1 (by decide) (by decide +kernel)
end GoldbachBundlePrivate46
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem band49153 : Bound 32768 49153 :=
  join part32768 (join part34816 (join part36864 (join part38912 (join part40960 (join part43008 (join part45056 (join part47104 (part49152))))))))
end GoldbachStrongScalar
end

section
namespace GoldbachStrongScalar
open GoldbachConvolution GoldbachEulerKernel
theorem strongA {y : ℝ} (hy : 4 ≤ y) (hu : y ≤ 49152) :
    Real.sqrt y * |A mobiusOverId y| ≤ 0.56 :=
  join band16384 (join band32768 band49153) y (by simpa using hy) (by norm_num; linarith)
end GoldbachStrongScalar
end

section
namespace GoldbachLogCard
open ArithmeticFunction Finset GoldbachCardReduction GoldbachLogOnly GoldbachDyadicMoment
theorem card_of_cutoffs_and_log (hc : FiniteCutoffs) (hl : LogBound) :
    ∀ n : ℕ, 50000 < n → Even n →
      (1:ℝ) < -(∑ d ∈ (Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter
        (fun d => Nat.Coprime d n), (moebius d : ℝ)*Real.log d/(Nat.totient d : ℝ)) := by
  apply GoldbachDyadicCard.card_from_tables hc _ _ hl
  · exact fun _ hy hu => GoldbachStrongScalar.strongA hy hu
  · exact fun _ hy hu => GoldbachStrongScalar.joint hy hu
end GoldbachLogCard
end

section
namespace GoldbachLowerCutoff
open GoldbachConvolution GoldbachEulerKernel GoldbachMiddle GoldbachCutoff
open GoldbachDyadicMoment GoldbachLogOnly GoldbachMomentProducts
theorem moment_cubic (n : ℕ) (hn : n ≠ 0) (he : Even n) :
    J n ≤ 4.35*(H n)^3*((cutoff n:ℝ)+1)^(4/57:ℝ) := by
  have lower : 1 < H n := GoldbachMass.kernel_mass_gt_one hn he
  have hp : 0 < H n := by linarith
  have hmass : (H n)⁻¹ ≤ U n := GoldbachMass.kernel_inverse_le_U hn he
  have c : (productCap 2 : ℝ) ≤ 87/20 := by
    simpa using (Rat.cast_le (K := ℝ)).mpr caps_checked.2.2
  have second := (mixed_bounds n 2).trans c
  have vh : V n ≤ 4.35 * (H n)^2 := by
    by_cases v : 0 ≤ V n
    · have hh := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hmass 2) v
      have mv := mul_le_mul_of_nonneg_right (hh.trans second) (sq_nonneg (H n))
      rw [inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hp.ne'), mul_one] at mv
      linarith only [mv]
    · exact (le_of_not_ge v).trans (by positivity)
  have raw : J n ≤ V n*(n:ℝ)^(1/38:ℝ)*H n := GoldbachNumerator.numerator n he hn
  have pow := weight_le_cutoff n hn
  calc
    _ ≤ _ := raw
    _ ≤ (4.35*(H n)^2)*(n:ℝ)^(1/38:ℝ)*H n := by gcongr
    _ = 4.35*(H n)^3*(n:ℝ)^(1/38:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left pow (by positivity)
namespace GoldbachBundlePrivate49
private theorem coupled {h q w : ℝ} (base : 1.31 ≤ h) (q0 : 0 ≤ q)
    (_w0 : 0 ≤ w) (small : q*(4.35/38)*1.31^3 + w*1.31 < 0.31)
    (slope : q*(4.35/38)*6.5+w ≤ 1)
    (big : q*(1.5-1)+w*1.5 < 1.5-1) (linear : q+w ≤ 1) :
    min (q*(h-1)) (q*(4.35/38)*h^3) + w*h < h-1 := by
  by_cases x : h ≤ 1.5
  · have fac : h^2 + 1.31*h + 1.31^2 ≤ 6.5 := by
      have sq := pow_le_pow_left₀ (by linarith : 0 ≤ h) x 2
      linarith only [sq,x]
    have grow := mul_le_mul_of_nonneg_right fac (sub_nonneg.mpr base)
    have diff : h^3-1.31^3 ≤ 6.5*(h-1.31) := by linarith only [grow]
    have cost := mul_le_mul_of_nonneg_left diff (show 0 ≤ q*(4.35/38) by positivity)
    have rise := mul_le_mul_of_nonneg_right slope (sub_nonneg.mpr base)
    linarith only [min_le_right (q*(h-1)) (q*(4.35/38)*h^3),small,cost,rise]
  · have rise := mul_le_mul_of_nonneg_right linear (show 0 ≤ h-1.5 by linarith)
    linarith only [min_le_left (q*(h-1)) (q*(4.35/38)*h^3),big,rise]
end GoldbachBundlePrivate49
open GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
private theorem regular {cap : ℝ} (hl : LogBoundTo cap) {n : ℕ} (hn : n ≠ 0) (he : Even n)
    {D : ℝ} (hd : D = (cutoff n:ℝ)) (h1 : 1 ≤ D) (hc : D ≤ cap)
    {L q w : ℝ} (hL : 0 ≤ L) (hlog : Real.log D ≤ L) (q0 : 0 ≤ q) (w0 : 0 ≤ w)
    (hw : 3.75*(0.0035+0.03*(L/10.7)) ≤ w*1.31^2)
    (shape : 38*(D+1)^(4/57:ℝ)*(1+0.56*Real.log D) < q*Real.sqrt D)
    (small : q*(4.35/38)*1.31^3 + w*1.31 < 0.31)
    (slope : q*(4.35/38)*6.5+w ≤ 1)
    (big : q*(1.5-1)+w*1.5 < 1.5-1) (linear : q+w ≤ 1) : 1 < mainTerm n := by
  have rawbase : 131/100 ≤ H n := GoldbachMass.kernel_mass_lower hn he
  have base : 1.31 ≤ H n := by linarith only [rawbase]
  have hp : 0 ≤ H n := by linarith
  have wa := GoldbachAbsoluteMass.absolute_scaled_le_fifteen_fourths n hn he
  change _ ≤ (15/4)*H n at wa
  have b0 : 0 ≤ 0.0035+0.03*(L/10.7) := by positivity
  have wraw := mul_le_mul_of_nonneg_right wa b0
  have wcap := mul_le_mul_of_nonneg_right hw hp
  have wb : (∑' k : ℕ,|kernel n (k+1)|)*(0.0035+0.03*(L/10.7)) ≤ w*H n := by
    linarith only [wraw,wcap]
  have hs : StrongA := fun _ a b => GoldbachStrongScalar.strongA a b
  have ht : SmallAB := fun _ a b => GoldbachStrongScalar.joint a b
  have ep := convolutionBoundTo (fun h hc => GoldbachScalarEnvelope.allB_to hs ht hl h hc) (fun _ a b => GoldbachStrongScalar.strongA a b)
    (fun _ a b => GoldbachStrongScalar.joint a b) hl hn he hd h1 hc (U:=L/10.7) (V:=0) (fun r _ => by
      rw [mul_zero,add_zero]
      exact (mul_le_mul hlog (I_bound (D/r)).2 (I_bound _).1 hL).trans_eq (by ring))
  simp only [mul_zero,add_zero] at ep
  have s := Real.sqrt_pos.mpr (show 0<D by linarith)
  have beta : 0 ≤ (1+0.56*Real.log D)/Real.sqrt D := by positivity [Real.log_nonneg h1]
  have s' : (D+1)^(4/57:ℝ)*((1+0.56*Real.log D)/Real.sqrt D) ≤ q/38 := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ s).mpr (by linarith only [shape])
  have j1 := moment_cutoff n hn he
  have j2 := moment_cubic n hn he
  rw [←hd] at j1 j2
  have a := mul_le_mul_of_nonneg_right j1 beta
  have b := mul_le_mul_of_nonneg_right j2 beta
  have c := mul_le_mul_of_nonneg_left s' (show 0 ≤ (H n-1)*38 by linarith)
  have e := mul_le_mul_of_nonneg_left s' (show 0 ≤ 4.35*(H n)^3 by positivity)
  have budget : J n*((1+0.56*Real.log D)/Real.sqrt D) ≤ min (q*(H n-1)) (q*(4.35/38)*(H n)^3) :=
    le_min (by linarith only [a,c]) (by linarith only [b,e])
  have chk := coupled base q0 w0 small slope big linear
  linarith only [chk,ep,wb,budget,neg_le_abs (mainTerm n-H n)]
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
private theorem log_bound {x : ℝ} {k : ℕ} (xp : 0 < x) (b : x^3 ≤ (2:ℝ)^k) :
    Real.log x ≤ k*0.694/3 := by
  have l := Real.log_le_log (pow_pos xp 3) b
  rw [Real.log_pow,Real.log_pow] at l
  push_cast at l
  have m := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 0.694 by linarith only [Real.log_two_lt_d9]) (Nat.cast_nonneg k : (0:ℝ)≤k)
  linarith only [l,m]
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
private theorem middle_range {n : ℕ} (hl : LogBoundTo (cutoff n : ℝ))
    (hn : n ≠ 0) (he : Even n) (lo : 4000000 ≤ cutoff n) (high : cutoff n < 10^7) :
    1 < mainTerm n := by
  let D : ℝ := cutoff n
  have lb : 4000000 ≤ D := by dsimp [D]; exact_mod_cast lo
  have ub : D ≤ 10^7 := by dsimp [D];exact_mod_cast high.le
  have pos : 0 < D := by linarith
  have one : 1 ≤ D := by linarith
  by_cases split : D ≤ 5000000
  · have log := log_bound (k:=67) pos ((pow_le_pow_left₀ pos.le split 3).trans (by norm_num))
    apply regular hl hn he (D:=D) rfl one le_rfl (L:=15.5) (q:=0.533) (w:=0.13165)
      (by norm_num) (by norm_num at log; linarith only [log]) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact GoldbachDyadicCard.shape (q:=0.533) (t:=4000000) (p:=2.907) (a:=2000) (k:=22) lb
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have log := log_bound (k:=70) pos ((pow_le_pow_left₀ pos.le ub 3).trans (by norm_num))
    apply regular hl hn he (D:=D) rfl one le_rfl (L:=16.2) (q:=0.504) (w:=0.1362)
      (by norm_num) (by norm_num at log; linarith only [log]) (by norm_num) (by norm_num) (by norm_num) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact GoldbachDyadicCard.shape (q:=0.504) (t:=5000000) (p:=2.952) (a:=2236) (k:=23) (le_of_not_ge split)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
private theorem lower_range {n : ℕ} (hl : LogBoundTo (cutoff n : ℝ))
    (hn : n ≠ 0) (he : Even n) (lo : 1900000 ≤ cutoff n) (high : cutoff n < 4000000) :
    1 < mainTerm n := by
  let D : ℝ := cutoff n
  have lb : 1900000 ≤ D := by dsimp [D];exact_mod_cast lo
  have ub : D ≤ 4000000 := by dsimp [D];exact_mod_cast high.le
  have pos : 0 < D := by linarith
  have one : 1 ≤ D := by linarith
  by_cases split : D ≤ 2^21
  · have log := log_bound (k:=63) pos ((pow_le_pow_left₀ pos.le split 3).trans (by norm_num))
    apply regular hl hn he (D:=D) rfl one le_rfl (L:=14.6) (q:=0.704) (w:=0.0971)
      (by norm_num) (by norm_num at log; linarith only [log]) (by norm_num) (by norm_num) (by norm_num)
      _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact GoldbachDyadicCard.shape (q:=0.704) (t:=1900000) (p:=2.759) (a:=1378) (k:=21) lb
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have log := log_bound (k:=66) pos ((pow_le_pow_left₀ pos.le ub 3).trans (by norm_num))
    apply regular hl hn he (D:=D) rfl one le_rfl (L:=15.3) (q:=0.675) (w:=0.1014)
      (by norm_num) (by norm_num at log; linarith only [log]) (by norm_num) (by norm_num) (by norm_num)
      _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact GoldbachDyadicCard.shape (q:=0.675) (t:=2^21) (p:=2.778) (a:=1448) (k:=21) (le_of_not_ge split)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
end GoldbachBundlePrivate49
theorem analytic (hl : LogBound) {n : ℕ} (hn : n ≠ 0) (he : Even n) (lo : 4000000 ≤ cutoff n) :
    1 < mainTerm n := by
  by_cases big : 10^7 ≤ cutoff n
  · exact GoldbachDyadicCard.analytic (fun _ a b => GoldbachStrongScalar.strongA a b)
      (fun _ a b => GoldbachStrongScalar.joint a b) hl hn he big
  · exact middle_range (fun y hy _ => hl y hy) hn he lo (lt_of_not_ge big)
theorem analytic1900k (hl : LogBound) {n : ℕ} (hn : n ≠ 0) (he : Even n) (lo : 1900000 ≤ cutoff n) :
    1 < mainTerm n := by
  by_cases big : 4000000 ≤ cutoff n
  · exact analytic hl hn he big
  · exact lower_range (fun y hy _ => hl y hy) hn he lo (lt_of_not_ge big)
theorem analytic_to_billion {n : ℕ} (hl : LogBoundTo (cutoff n : ℝ)) (hn : n ≠ 0) (he : Even n)
    (lo : 1900000 ≤ cutoff n) (hi : cutoff n ≤ 10^9) : 1 < mainTerm n := by
  by_cases m : cutoff n < 4000000
  · exact lower_range hl hn he lo m
  by_cases t : cutoff n < 10^7
  · exact middle_range hl hn he (le_of_not_gt m) t
  let D : ℝ := cutoff n
  have lb : 10^7 ≤ D := by dsimp [D]; exact_mod_cast le_of_not_gt t
  have ub : D ≤ 10^9 := by dsimp [D]; exact_mod_cast hi
  have pos : 0 < D := by linarith
  have one : 1 ≤ D := by linarith
  have log := log_bound (k:=90) pos ((pow_le_pow_left₀ pos.le ub 3).trans (by norm_num))
  apply regular hl hn he (D:=D) rfl one le_rfl (L:=21) (q:=0.4) (w:=0.14)
    (by norm_num) (by norm_num at log; linarith only [log]) (by norm_num) (by norm_num) (by norm_num)
    _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact GoldbachDyadicCard.shape (q:=0.4) (t:=10^7) (p:=3.11) (a:=3162) (k:=24) lb
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
def FiniteBelow (T : ℕ) : Prop := ∀ n : ℕ, 50000 < n → Even n → cutoff n < T → 1 < mainTerm n
open Finset ArithmeticFunction in
theorem card (hc : FiniteBelow 4000000) (hl : LogBound) :
    ∀ n : ℕ, 50000 < n → Even n →
      (1:ℝ) < -(∑ d ∈ (Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter
        (fun d => Nat.Coprime d n), (moebius d : ℝ)*Real.log d/(Nat.totient d : ℝ)) := by
  intro n hn he
  by_cases h : cutoff n < 4000000
  · exact hc n hn he h
  · exact analytic hl (by omega) he (le_of_not_gt h)
open Finset ArithmeticFunction in
theorem card1900k (hc : FiniteBelow 1900000) (hl : LogBound) :
    ∀ n : ℕ, 50000 < n → Even n →
      (1:ℝ) < -(∑ d ∈ (Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter
        (fun d => Nat.Coprime d n), (moebius d : ℝ)*Real.log d/(Nat.totient d : ℝ)) := by
  intro n hn he
  by_cases h : cutoff n < 1900000
  · exact hc n hn he h
  · exact analytic1900k hl (by omega) he (le_of_not_gt h)
end GoldbachLowerCutoff
end

section
namespace GoldbachMixedMoments
open GoldbachMiddle GoldbachCutoff GoldbachMomentProducts
theorem weight50_le_cutoff (n : ℕ) (hn : n ≠ 0) :
    (n:ℝ)^(1/50:ℝ) ≤ ((cutoff n:ℝ)+1)^(4/75:ℝ) := by
  have key : (n:ℝ)^3 ≤ ((cutoff n:ℝ)+1)^8 := by
    exact_mod_cast (cube_lt n (Nat.pos_of_ne_zero hn)).le
  have hm := Real.rpow_le_rpow (by positivity : 0 ≤ (n:ℝ)^3) key (by norm_num : 0 ≤ (1/150:ℝ))
  rw [← Real.rpow_natCast (n:ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg _),
      ← Real.rpow_natCast ((cutoff n:ℝ)+1) 8, ← Real.rpow_mul (by positivity)] at hm
  norm_num at hm ⊢
  exact hm
namespace GoldbachBundlePrivate50
private theorem convert_mixed {j v h g e c u : ℝ} (t : ℕ) (hp : 0 < h) (cg : 0 ≤ c)
    (gp : 0 ≤ g) (ge : g ≤ e) (inv : h⁻¹ ≤ u) (mixed : v*u^t ≤ c)
    (raw : j ≤ v*g*h) : j ≤ c*h^(t+1)*e := by
  have vu : v ≤ c*h^t := by
    by_cases v0 : 0 ≤ v
    · have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hp.le) inv t) v0
      have m := mul_le_mul_of_nonneg_right (b.trans mixed) (pow_nonneg hp.le t)
      rwa [inv_pow,mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hp.ne'),mul_one] at m
    · exact (le_of_not_ge v0).trans (by positivity)
  calc
    j ≤ v*g*h := raw
    _ ≤ c*h^t*g*h := by gcongr
    _ = c*h^(t+1)*g := by rw [pow_succ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ge (by positivity)
end GoldbachBundlePrivate50
open GoldbachBundlePrivate50
theorem moments (n : ℕ) (hn : n ≠ 0) (he : Even n) :
    J n ≤ 24.5*H n*((cutoff n:ℝ)+1)^(4/57:ℝ) ∧
    J n ≤ 8.3*(H n)^2*((cutoff n:ℝ)+1)^(4/57:ℝ) ∧
    J n ≤ 4.35*(H n)^3*((cutoff n:ℝ)+1)^(4/57:ℝ) ∧
    J n ≤ 3.35*(H n)^4*((cutoff n:ℝ)+1)^(4/75:ℝ) := by
  have hp : 0 < H n := lt_trans (by norm_num) (GoldbachMass.kernel_mass_gt_one hn he)
  have inv : (H n)⁻¹ ≤ U n := GoldbachMass.kernel_inverse_le_U hn he
  have raw : J n ≤ V n*(n:ℝ)^(1/38:ℝ)*H n := GoldbachNumerator.numerator n he hn
  have raw50 : J n ≤ GoldbachMoment50.V n*(n:ℝ)^(1/50:ℝ)*H n := GoldbachNumerator50.numerator n he hn
  have c0 : (productCap 0:ℝ) ≤ 24.5 := by
    have h : (productCap 0:ℝ) ≤ 49/2 := by simpa using (Rat.cast_le (K:=ℝ)).mpr caps_checked.1
    linarith only [h]
  have c1 : (productCap 1:ℝ) ≤ 8.3 := by
    have h : (productCap 1:ℝ) ≤ 83/10 := by simpa using (Rat.cast_le (K:=ℝ)).mpr caps_checked.2.1
    linarith only [h]
  have c3 : GoldbachMoment50.V n * U n ^ 3 ≤ 3.35 := by
    linarith only [GoldbachMoment50.mixed_three n]
  refine ⟨?_,?_,GoldbachLowerCutoff.moment_cubic n hn he,?_⟩
  · simpa using convert_mixed 0 hp (by norm_num : (0:ℝ) ≤ 24.5) (by positivity)
      (weight_le_cutoff n hn) inv ((mixed_bounds n 0).trans c0) raw
  · simpa using convert_mixed 1 hp (by norm_num : (0:ℝ) ≤ 8.3) (by positivity)
      (weight_le_cutoff n hn) inv ((mixed_bounds n 1).trans c1) raw
  · exact convert_mixed 3 hp (by norm_num : (0:ℝ) ≤ 3.35) (by positivity)
      (weight50_le_cutoff n hn) inv c3 raw50
end GoldbachMixedMoments
end

section
namespace GoldbachTenBillionCutoff
open GoldbachCutoff GoldbachMiddle GoldbachDyadicMoment GoldbachLargeError GoldbachEulerKernel
theorem analytic_at_cutoff {n : ℕ} (hl : LogBoundTo (cutoff n : ℝ)) (hn : n ≠ 0)
    (he : Even n) (lo : 1900000 ≤ cutoff n) : 1 < mainTerm n := by
  by_cases billion : cutoff n ≤ 10^9
  · exact GoldbachLowerCutoff.analytic_to_billion hl hn he lo billion
  let D : ℝ := cutoff n
  have h9 : 10^9 ≤ D := by dsimp [D]; exact_mod_cast (le_of_not_ge billion)
  have d1 : 1 ≤ D := by linarith
  have dp : 0 < D := by linarith
  have ld := Real.log_nonneg d1
  have hs : StrongA := fun _ a b => GoldbachStrongScalar.strongA a b
  have ht : SmallAB := fun _ a b => GoldbachStrongScalar.joint a b
  have mass : 1 < H n := GoldbachMass.kernel_mass_gt_one hn he
  have w := GoldbachAbsoluteMass.absolute_le_ten_margin n hn he
  change _ ≤ 10*(H n-1) at w
  have hj := moment_cutoff n hn he
  by_cases below : D ≤ 10^12
  · have z := Real.log_le_log dp (below.trans (by norm_num : (10^12:ℝ) ≤ 2^40))
    rw [Real.log_pow] at z
    norm_num at z
    have log28 : Real.log D ≤ 28 := by linarith only [z,Real.log_two_lt_d9]
    have s := GoldbachDyadicCard.shape (D:=D) (t:=10^9) (q:=0.15) (p:=4.3) (a:=31622) (k:=30) h9
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have ep := convolutionBoundTo (fun h hc => GoldbachScalarEnvelope.allB_to hs ht hl h hc) hs ht hl hn he
      (D:=D) rfl d1 le_rfl (U:=28/10.7) (V:=0) (fun r _ => by
        rw [mul_zero,add_zero]
        exact (mul_le_mul log28 (I_bound (D/r)).2 (I_bound _).1 (by norm_num)).trans_eq (by ring))
    simp only [mul_zero,add_zero] at ep
    have beta : 0 ≤ (1+0.56*Real.log D)/Real.sqrt D := by positivity
    have j := mul_le_mul_of_nonneg_right hj beta
    have cb := mul_le_mul_of_nonneg_left s.le (show 0 ≤ H n-1 by linarith)
    have shape : (H n-1)*38*(D+1)^(4/57:ℝ)*((1+0.56*Real.log D)/Real.sqrt D) ≤ 0.15*(H n-1) := by
      rw [←mul_div_assoc]
      exact (div_le_iff₀ (Real.sqrt_pos.mpr dp)).mpr (by linarith only [cb])
    change J n*_ ≤ (H n-1)*38*(D+1)^(4/57:ℝ)*_ at j
    linarith only [ep,j,shape,w,mass,neg_le_abs (mainTerm n-H n)]
  · have h12 : 10^12 ≤ D := le_of_not_ge below
    obtain ⟨loss1,loss2⟩ := large_losses h12 mass hj
    have e := convolutionBoundTo (fun h hc => GoldbachScalarEnvelope.allB_to hs ht hl h hc) hs ht hl hn he
      (D:=D) rfl d1 le_rfl (U:=2) (V:=Real.log D/(10.7*D^(1/4:ℝ))) (fun r hr => by
        have h := split_I d1 hr
        convert h using 1; ring)
    have jpos : 0 ≤ J n := tsum_nonneg (fun _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
    have comp : J n*((1+0.56*Real.log D)/Real.sqrt D) ≤
        0.4*(J n*((8+(3/2)*Real.log D)/Real.sqrt D)) := by
      have hx : 1+0.56*Real.log D ≤ 0.4*(8+(3/2)*Real.log D) := by linarith only [ld]
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hx (Real.sqrt_nonneg D)) jpos).trans_eq (by ring)
    have extra : J n*(0.03*(Real.log D/(10.7*D^(1/4:ℝ)))) =
        (75/10.7)*(J n*(Real.log D/(2500*D^(1/4:ℝ)))) := by ring
    rw [extra] at e
    linarith only [loss1,loss2,mass,w,comp,e,neg_le_abs (mainTerm n-H n)]
theorem analytic_to {cap : ℝ} (hl : LogBoundTo cap) {n : ℕ} (hn : n ≠ 0)
    (he : Even n) (lo : 1900000 ≤ cutoff n) (hi : (cutoff n:ℝ) ≤ cap) : 1 < mainTerm n :=
  analytic_at_cutoff (fun y hy h => hl y hy (h.trans hi)) hn he lo
end GoldbachTenBillionCutoff
end

section
namespace GoldbachCutoff1048576
open GoldbachConvolution GoldbachEulerKernel GoldbachMiddle GoldbachCutoff
open GoldbachDyadicMoment GoldbachLogOnly GoldbachMomentProducts
theorem middle {n : ℕ} (hl : LogBoundTo (cutoff n : ℝ)) (hn : n ≠ 0) (he : Even n)
    (lo : 1048576 ≤ cutoff n) (hi : cutoff n ≤ 1900000) : 1 < mainTerm n := by
  let D : ℝ := cutoff n
  have hd : D = (cutoff n:ℝ) := rfl
  have lb : 1048576 ≤ D := by dsimp [D]; exact_mod_cast lo
  have ub : D ≤ 1900000 := by dsimp [D]; exact_mod_cast hi
  have h1 : 1 ≤ D := by linarith
  have hc : D ≤ (cutoff n:ℝ) := le_rfl
  obtain ⟨hlog,g38,g50⟩ := GoldbachMomentShape.bounds lb ub
  have hw : 3.75*(0.0035+0.03*(14.5/10.7)) ≤ (0.0965:ℝ)*1.31^2 := by norm_num
  have rawbase : 131/100 ≤ H n := GoldbachMass.kernel_mass_lower hn he
  have base : 1.31 ≤ H n := by linarith only [rawbase]
  have hp : 0 ≤ H n := by linarith
  have wa := GoldbachAbsoluteMass.absolute_scaled_le_fifteen_fourths n hn he
  change _ ≤ (15/4)*H n at wa
  have b0 : (0:ℝ) ≤ 0.0035+0.03*(14.5/10.7) := by positivity
  have wraw := mul_le_mul_of_nonneg_right wa b0
  have wcap := mul_le_mul_of_nonneg_right hw hp
  have wb : (∑' k : ℕ,|kernel n (k+1)|)*(0.0035+0.03*(14.5/10.7)) ≤ 0.0965*H n := by
    linarith only [wraw,wcap]
  have hs : StrongA := fun _ a b => GoldbachStrongScalar.strongA a b
  have ht : SmallAB := fun _ a b => GoldbachStrongScalar.joint a b
  have ep := convolutionBoundTo (fun h hc => GoldbachScalarEnvelope.allB_to hs ht hl h hc) (fun _ a b => GoldbachStrongScalar.strongA a b)
    (fun _ a b => GoldbachStrongScalar.joint a b) hl hn he hd h1 hc (U:=14.5/10.7) (V:=0) (fun r _ => by
      rw [mul_zero,add_zero]
      exact (mul_le_mul hlog (I_bound (D/r)).2 (I_bound _).1 (by norm_num : (0:ℝ) ≤ 14.5)).trans_eq (by ring))
  simp only [mul_zero,add_zero] at ep
  let beta := (1+0.56*Real.log D)/Real.sqrt D
  have bpos : 0 ≤ beta := by dsimp [beta]; positivity [Real.log_nonneg h1]
  obtain ⟨j1,j2,j3,j4⟩ := GoldbachMixedMoments.moments n hn he
  rw [←hd] at j1 j2 j3 j4
  have amount {c g t : ℝ} (cp : 0 ≤ c) (a : J n ≤ c*g) (b : g*beta ≤ t) :
      J n*beta ≤ t*c := by
    have e := mul_le_mul_of_nonneg_right a bpos
    have f := mul_le_mul_of_nonneg_left b cp
    linarith only [e,f]
  have a := amount (c:=24.5*H n) (by positivity) j1 g38
  have b := amount (c:=8.3*(H n)^2) (by positivity) j2 g38
  have c := amount (c:=4.35*(H n)^3) (by positivity) j3 g38
  have e := amount (c:=3.35*(H n)^4) (by positivity) j4 g50
  have chk := GoldbachMixedBudget.positive (j:=J n*beta) base
    (by linarith only [e]) (by linarith only [c]) (by linarith only [b]) (by linarith only [a])
  dsimp [beta] at chk
  linarith only [chk,ep,wb,neg_le_abs (mainTerm n-H n)]
theorem analytic {n : ℕ} (hl : LogBound) (hn : n ≠ 0) (he : Even n)
    (cut : 1048576 ≤ cutoff n) : 1 < mainTerm n := by
  by_cases hi : 1900000 ≤ cutoff n
  · exact GoldbachLowerCutoff.analytic1900k hl hn he hi
  · exact middle (fun y hy _ => hl y hy) hn he cut (le_of_not_ge hi)
theorem analytic_to_billion {n : ℕ} (hl : LogBoundTo (cutoff n : ℝ)) (hn : n ≠ 0) (he : Even n)
    (cut : 1048576 ≤ cutoff n) (hi : cutoff n ≤ 10^9) : 1 < mainTerm n := by
  by_cases big : 1900000 ≤ cutoff n
  · exact GoldbachLowerCutoff.analytic_to_billion hl hn he big hi
  · exact middle hl hn he cut (le_of_not_ge big)
theorem card (hc : GoldbachLowerCutoff.FiniteBelow 1048576) (hl : LogBound) :
    ∀ n : ℕ, 50000 < n → Even n → 1 < mainTerm n := by
  intro n hn he
  by_cases h : cutoff n < 1048576
  · exact hc n hn he h
  · exact analytic hl (by omega) he (le_of_not_gt h)
end GoldbachCutoff1048576
end

section
namespace GoldbachLocalCutoff1048576
open GoldbachCutoff GoldbachMiddle GoldbachDyadicMoment
theorem analytic_to {cap : ℝ} (logBound : LogBoundTo cap) {n : ℕ} (hn : n ≠ 0)
    (he : Even n) (lo : 1048576 ≤ cutoff n) (hi : (cutoff n:ℝ) ≤ cap) : 1 < mainTerm n := by
  by_cases big : 1900000 ≤ cutoff n
  · exact GoldbachTenBillionCutoff.analytic_to logBound hn he big hi
  · exact GoldbachCutoff1048576.analytic_to_billion
      (fun y hy h => logBound y hy (h.trans hi)) hn he lo (by omega)
end GoldbachLocalCutoff1048576
end

section
open Finset ArithmeticFunction
theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3.H3 := by
  intro n hn he
  dsimp only
  intro lo scalar
  apply GoldbachLocalCutoff1048576.analytic_to (cap := (GoldbachCutoff.cutoff n : ℝ))
    _ (by omega) he lo le_rfl
  intro x hx hcap
  have interval : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by
    ext d
    simp only [mem_Icc, mem_Ioc]
    omega
  simpa only [interval, GoldbachConvolution.A, GoldbachEulerKernel.mobiusOverId_apply] using
    scalar x hx hcap
end
