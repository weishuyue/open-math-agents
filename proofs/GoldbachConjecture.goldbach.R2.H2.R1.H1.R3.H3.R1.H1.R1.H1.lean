import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1_H1_R1
import Mathlib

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
end GoldbachBundlePrivate4
open GoldbachBundlePrivate4
namespace GoldbachBundlePrivate4
end GoldbachBundlePrivate4
namespace GoldbachBundlePrivate4
end GoldbachBundlePrivate4
end GoldbachMomentBridge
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
end GoldbachBundlePrivate9
namespace GoldbachBundlePrivate9
end GoldbachBundlePrivate9
def read (a : Array Entry) (i : ℕ) := a[i]?.getD default
def stamp (lo p : ℕ) : ℕ → Array Entry → Array Entry
  | 0, a => a
  | k+1, a =>
      let i := index lo p k
      stamp lo p k (a.setIfInBounds i (strip p (read a i)))
namespace GoldbachBundlePrivate9
end GoldbachBundlePrivate9
namespace GoldbachBundlePrivate9
end GoldbachBundlePrivate9
namespace GoldbachBundlePrivate9
end GoldbachBundlePrivate9
def table (lo len : ℕ) : ℕ → Array Entry
  | 0 => (Array.range len).map fun i => ⟨lo+1+i,1⟩
  | k+1 =>
    let a := table lo len k
    if (k+1).Prime then stamp lo (k+1) ((lo+len)/(k+1)-lo/(k+1)) a else a
namespace GoldbachBundlePrivate9
end GoldbachBundlePrivate9
namespace GoldbachBundlePrivate9
end GoldbachBundlePrivate9
def value (a : Array Entry) (lo n : ℕ) :=
  let e := read a (n-(lo+1))
  if e.remaining=1 then e.sign else -e.sign
def primesAfter : ℕ → ℕ → List ℕ
  | 0, _ => []
  | len+1, k =>
    let rest := primesAfter len (k+1)
    if (k+1).Prime then (k+1) :: rest else rest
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
end GoldbachConvolution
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
theorem firstRange {y : ℝ} (hy : 0<y) (hi : y<128) :
    Real.sqrt y * |A mobiusOverId y| ≤ Real.sqrt 2 ∧ Real.sqrt y * |B mobiusOverId y-1| ≤ 1 := by
  by_cases h : y<2
  · exact scalar_initial _ weight_one hy h
  · have cert : run 126 2 (state 1) = true := by decide +kernel
    exact run_sound 126 2 _ (by decide) (state_valid 1) cert (by push_cast; linarith) (by push_cast; linarith)
end GoldbachScalarCheck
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
def Prefix (n : ℕ) (s : Box) : Prop :=
  s.valid n ∧ ∀ y : ℝ, 0 < y → y < n →
    Real.sqrt y * |A mobiusOverId y| ≤ Real.sqrt 2 ∧ Real.sqrt y * |B mobiusOverId y-1| ≤ 1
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
open GoldbachBundlePrivate30

private def combined : ℕ → ℕ → Box → Option Box
  | 0, _, s => some s
  | k+1, n, s =>
    let w := advance n (mu (n+1)) s
    if cellOK n s w && strongCell n s then combined k (n+1) w else none

private theorem combined_sound {k n : ℕ} {s w : Box} (h : combined k n s = some w) :
    GoldbachFastScalar.run mu k n s = some w ∧ checkCells k n s = true := by
  induction k generalizing n s with
  | zero => exact ⟨h, rfl⟩
  | succ k ih =>
    simp only [combined] at h
    split at h
    next test =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp test
      obtain ⟨r,c⟩ := ih h
      exact ⟨by simpa [GoldbachFastScalar.run, a] using r, by simpa only [checkCells, b, Bool.true_and] using c⟩
    next => contradiction

private def JointPrefix (n : ℕ) (s : Box) : Prop := Prefix n s ∧ Bound 4 n

private theorem start128 : JointPrefix 128 seed128 :=
  ⟨⟨seed128_valid, fun _ hy hh => GoldbachScalarCheck.firstRange hy hh⟩, part4⟩

private theorem extend {n k finish : ℕ} {s w : Box} (hn : 0 < n)
    (e : n+k = finish) (hi : finish ≤ 49153)
    (h : JointPrefix n s) (ok : combined k n s = some w) : JointPrefix finish w := by
  subst finish
  obtain ⟨r,c⟩ := combined_sound ok
  exact ⟨extendPrefix mu n k _ s w hn rfl h.1
    (fun _ lo bound => mu_spec (by omega) (by omega)) r,
    join h.2 (checkCells_sound hn h.1.1 hi c)⟩
private def box512 : Box := ⟨-4563879899437350, -4563879898697114, 999349478027648067, 999349735590776583⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until512 : JointPrefix 512 box512 :=
  extend (n:=128) (k:=384) (s:=seed128) (by decide) rfl (by decide)
    start128 (by decide +kernel)
private def box1024 : Box := ⟨-1494973402451450, -1494973401710904, 1000463595680949866, 1000463861191266203⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until1024 : JointPrefix 1024 box1024 :=
  extend (n:=512) (k:=512) (s:=box512) (by decide) rfl (by decide)
    until512 (by decide +kernel)
private def box1536 : Box := ⟨1032894225124692, 1032894225865551, 1000378799159381635, 1000379065730273313⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until1536 : JointPrefix 1536 box1536 :=
  extend (n:=1024) (k:=512) (s:=box1024) (by decide) rfl (by decide)
    until1024 (by decide +kernel)
private def box2048 : Box := ⟨4274394040271142, 4274394041012309, 999865923668711330, 999866190525670693⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until2048 : JointPrefix 2048 box2048 :=
  extend (n:=1536) (k:=512) (s:=box1536) (by decide) rfl (by decide)
    until1536 (by decide +kernel)
private def box2560 : Box := ⟨-1106573949601919, -1106573948860440, 1000071113075705893, 1000071380037989620⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until2560 : JointPrefix 2560 box2560 :=
  extend (n:=2048) (k:=512) (s:=box2048) (by decide) rfl (by decide)
    until2048 (by decide +kernel)
private def box3072 : Box := ⟨-676817030101882, -676817029360091, 999647813767850647, 999648080824519951⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until3072 : JointPrefix 3072 box3072 :=
  extend (n:=2560) (k:=512) (s:=box2560) (by decide) rfl (by decide)
    until2560 (by decide +kernel)
private def box3584 : Box := ⟨1656272891862040, 1656272892604143, 1000250825180075412, 1000251092292374437⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until3584 : JointPrefix 3584 box3584 :=
  extend (n:=3072) (k:=512) (s:=box3072) (by decide) rfl (by decide)
    until3072 (by decide +kernel)
private def box4096 : Box := ⟨-4117006692432617, -4117006691690204, 1000047204649171219, 1000047471776394196⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until4096 : JointPrefix 4096 box4096 :=
  extend (n:=3584) (k:=512) (s:=box3584) (by decide) rfl (by decide)
    until3584 (by decide +kernel)
private def box4608 : Box := ⟨263321387186879, 263321387929603, 999831197450752877, 999831464589989137⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until4608 : JointPrefix 4608 box4608 :=
  extend (n:=4096) (k:=512) (s:=box4096) (by decide) rfl (by decide)
    until4096 (by decide +kernel)
private def box5120 : Box := ⟨173688875517530, 173688876260565, 999969628867928135, 999969896014274072⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until5120 : JointPrefix 5120 box5120 :=
  extend (n:=4608) (k:=512) (s:=box4608) (by decide) rfl (by decide)
    until4608 (by decide +kernel)
private def box5632 : Box := ⟨2930546719452706, 2930546720196050, 1000082133631041742, 1000082400781428618⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until5632 : JointPrefix 5632 box5632 :=
  extend (n:=5120) (k:=512) (s:=box5120) (by decide) rfl (by decide)
    until5120 (by decide +kernel)
private def box6144 : Box := ⟨-503612939287144, -503612938543486, 1000151840108737289, 1000152107261917700⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until6144 : JointPrefix 6144 box6144 :=
  extend (n:=5632) (k:=512) (s:=box5632) (by decide) rfl (by decide)
    until5632 (by decide +kernel)
private def box6656 : Box := ⟨-1809045599717664, -1809045598973696, 1000004807277193550, 1000005074434017903⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until6656 : JointPrefix 6656 box6656 :=
  extend (n:=6144) (k:=512) (s:=box6144) (by decide) rfl (by decide)
    until6144 (by decide +kernel)
private def box7168 : Box := ⟨-170891257009664, -170891256265386, 999833564829206200, 999833831989673843⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until7168 : JointPrefix 7168 box7168 :=
  extend (n:=6656) (k:=512) (s:=box6656) (by decide) rfl (by decide)
    until6656 (by decide +kernel)
private def box7680 : Box := ⟨558074140674256, 558074141418849, 999902235216115280, 999902502377957632⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until7680 : JointPrefix 7680 box7680 :=
  extend (n:=7168) (k:=512) (s:=box7168) (by decide) rfl (by decide)
    until7168 (by decide +kernel)
private def box8192 : Box := ⟨2874498430778666, 2874498431523570, 999934227878884218, 999934495041618910⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until8192 : JointPrefix 8192 box8192 :=
  extend (n:=7680) (k:=512) (s:=box7680) (by decide) rfl (by decide)
    until7680 (by decide +kernel)
private def box8704 : Box := ⟨2191316063244680, 2191316063989896, 1000114407227789874, 1000114674393087291⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until8704 : JointPrefix 8704 box8704 :=
  extend (n:=8192) (k:=512) (s:=box8192) (by decide) rfl (by decide)
    until8192 (by decide +kernel)
private def box9216 : Box := ⟨174939997145425, 174939997890955, 1000175024191462008, 1000175291357570112⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until9216 : JointPrefix 9216 box9216 :=
  extend (n:=8704) (k:=512) (s:=box8704) (by decide) rfl (by decide)
    until8704 (by decide +kernel)
private def box9728 : Box := ⟨-3075831153577295, -3075831152831454, 1000119321426940347, 1000119588593741532⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until9728 : JointPrefix 9728 box9728 :=
  extend (n:=9216) (k:=512) (s:=box9216) (by decide) rfl (by decide)
    until9216 (by decide +kernel)
private def box10240 : Box := ⟨-1387891069005395, -1387891068259243, 999989496769854803, 999989763938010223⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until10240 : JointPrefix 10240 box10240 :=
  extend (n:=9728) (k:=512) (s:=box9728) (by decide) rfl (by decide)
    until9728 (by decide +kernel)
private def box10752 : Box := ⟨-1702847471463011, -1702847470716552, 999884733083530323, 999885000252679076⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until10752 : JointPrefix 10752 box10752 :=
  extend (n:=10240) (k:=512) (s:=box10240) (by decide) rfl (by decide)
    until10240 (by decide +kernel)
private def box11264 : Box := ⟨-140675763674772, -140675762928004, 999859366962680431, 999859634132108012⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until11264 : JointPrefix 11264 box11264 :=
  extend (n:=10752) (k:=512) (s:=box10752) (by decide) rfl (by decide)
    until10752 (by decide +kernel)
private def box11776 : Box := ⟨3653792754855268, 3653792755602346, 999912035429477450, 999912302599341305⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until11776 : JointPrefix 11776 box11776 :=
  extend (n:=11264) (k:=512) (s:=box11264) (by decide) rfl (by decide)
    until11264 (by decide +kernel)
private def box12288 : Box := ⟨1875046563566783, 1875046564314174, 999996523739328705, 999996790909812629⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until12288 : JointPrefix 12288 box12288 :=
  extend (n:=11776) (k:=512) (s:=box11776) (by decide) rfl (by decide)
    until11776 (by decide +kernel)
theorem firstBand : box12288.valid 12288 ∧ ∀ y : ℝ, 0 < y → y < 12288 →
    (Real.sqrt y * |A mobiusOverId y| ≤ Real.sqrt 2 ∧ Real.sqrt y * |B mobiusOverId y-1| ≤ 1) ∧
    (4 ≤ y → Real.sqrt y * |A mobiusOverId y| ≤ 0.56) := by
  refine ⟨until12288.1.1, fun y hy upper => ?_⟩
  exact ⟨until12288.1.2 _ hy upper, fun lower => until12288.2 _ lower upper⟩
end GoldbachStrongScalar
end

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1_H1_R1.H1 := GoldbachStrongScalar.firstBand
