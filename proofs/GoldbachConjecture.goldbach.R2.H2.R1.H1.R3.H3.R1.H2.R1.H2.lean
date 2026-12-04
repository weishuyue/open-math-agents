import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1_H2_R1
import Mathlib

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
def ratio (p : ℕ) : ℚ := ((p:ℚ)-2)/((p:ℚ)-1)
def oddPrimes := (Icc 3 1024).filter Nat.Prime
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
variable [eulerBound : Fact OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1_H2_R1.H1]
include eulerBound

section
namespace GoldbachMiddle
open Finset ArithmeticFunction GoldbachCutoff
noncomputable def mainTerm (n : ℕ) : ℝ :=
  -(∑ d ∈ (Icc 1 (cutoff n)).filter (fun d => d.Coprime n),
    (moebius d : ℝ)*Real.log d/(Nat.totient d : ℝ))
end GoldbachMiddle
namespace GoldbachCardReduction
open GoldbachCutoff GoldbachMiddle
def FiniteCutoffs : Prop :=
  ∀ n : ℕ, 50000 < n → Even n → cutoff n < 10^7 → 1 < mainTerm n
end GoldbachCardReduction
end

section
namespace GoldbachMomentProducts
open Finset
noncomputable def a (p : ℕ) : ℝ :=
  (1 + 1/(((p:ℝ)-1)*(Real.sqrt p-1))) / (1-1/((p:ℝ)-1)^2)
noncomputable def b (p : ℕ) : ℝ :=
  (1+1/Real.sqrt p)/(p:ℝ)^(1/38:ℝ)
noncomputable def selected (n p : ℕ) : ℝ := if p ∣ n then b p else a p
def massFactor (n p : ℕ) : ℚ := if p ∣ n then ratio p else 1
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
open GoldbachBundlePrivate15
theorem normalized_margin [eb : Fact OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1_H2_R1.H1] (n : ℕ) : V n < 38 * (1-U n) := by
  have u0 : (0:ℝ) ≤ U n := by
    apply mul_nonneg (by norm_num : (0:ℝ) ≤ 100/131)
    exact prod_nonneg (fun p hp => (mass_bounds n p hp).1)
  have u1 : U n ≤ 100/131 := by
    have h := Finset.prod_le_prod (fun p hp => (mass_bounds n p hp).1)
      (fun p hp => (mass_bounds n p hp).2)
    simpa [U] using mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 100/131)
  obtain ⟨h0,h1,h2,_⟩ := eb.out n
  exact three_moments u0 u1 h0 h1 h2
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
open GoldbachMomentProducts hiding b selected V
noncomputable def b (p : ℕ) : ℝ :=
  (1+1/Real.sqrt p)/(p:ℝ)^(1/50:ℝ)
noncomputable def selected (n p : ℕ) : ℝ := if p ∣ n then b p else a p
noncomputable def V (n : ℕ) : ℝ := (15/14) * b 2 * ∏ p ∈ oddPrimes, selected n p
theorem mixed_three [eb : Fact OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1_H2_R1.H1] (n : ℕ) : V n * U n ^ 3 ≤ 67/20 :=
  (eb.out n).2.2.2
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
variable [smallBounds : Fact OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1.H1]
include smallBounds

section
namespace GoldbachCardReduction
open ArithmeticFunction Finset GoldbachCutoff GoldbachConvolution GoldbachMiddle
open GoldbachEulerKernel GoldbachLargeError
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
  · have pair : Real.sqrt y * |A mobiusOverId y| ≤ Real.sqrt 2 ∧
        Real.sqrt y * |B mobiusOverId y-1| ≤ 1 :=
      (smallBounds.out y hy (by linarith)).1
    obtain ⟨a,b⟩ := pair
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


namespace GoldbachStrongScalar
open GoldbachConvolution GoldbachEulerKernel
theorem joint {y : ℝ} (hy : 0 < y) (hu : y ≤ 49152) :
    Real.sqrt y * |A mobiusOverId y| ≤ Real.sqrt 2 ∧
    Real.sqrt y * |B mobiusOverId y - 1| ≤ 1 :=
  (smallBounds.out y hy hu).1

theorem strongA {y : ℝ} (hy : 4 ≤ y) (hu : y ≤ 49152) :
    Real.sqrt y * |A mobiusOverId y| ≤ 0.56 :=
  (smallBounds.out y (by linarith) hu).2 hy
end GoldbachStrongScalar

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
  have second : V n * U n^2 ≤ 87/20 := (eulerBound.out n).2.2.1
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
  have c0 : V n ≤ 24.5 := by
    have h : V n ≤ 49/2 := (eulerBound.out n).1
    linarith only [h]
  have c1 : V n * U n ≤ 8.3 := by
    have h : V n * U n ≤ 83/10 := (eulerBound.out n).2.1
    linarith only [h]
  have c3 : GoldbachMoment50.V n * U n ^ 3 ≤ 3.35 := by
    linarith only [GoldbachMoment50.mixed_three n]
  refine ⟨?_,?_,GoldbachLowerCutoff.moment_cubic n hn he,?_⟩
  · simpa using convert_mixed 0 hp (by norm_num : (0:ℝ) ≤ 24.5) (by positivity)
      (weight_le_cutoff n hn) inv (by simpa using c0) raw
  · simpa using convert_mixed 1 hp (by norm_num : (0:ℝ) ≤ 8.3) (by positivity)
      (weight_le_cutoff n hn) inv (by simpa using c1) raw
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

end

end

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1_H2_R1.H2 := by
  intro euler small cap n hn he
  letI : Fact OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1_H2_R1.H1 := ⟨euler⟩
  letI : Fact OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1.H1 := ⟨small⟩
  dsimp only
  intro hd hi scalar
  exact GoldbachLocalCutoff1048576.analytic_to scalar hn he hd hi
