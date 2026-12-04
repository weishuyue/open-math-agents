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

private def Band (lo n : ℕ) (s : Box) : Prop :=
  s.valid n ∧ ∀ y : ℝ, lo ≤ y → y < n →
    (Real.sqrt y * |A mobiusOverId y| ≤ Real.sqrt 2 ∧ Real.sqrt y * |B mobiusOverId y-1| ≤ 1) ∧
    (4 ≤ y → Real.sqrt y * |A mobiusOverId y| ≤ 0.56)

private theorem band_self {lo : ℕ} {s : Box} (v : s.valid lo) : Band lo lo s :=
  ⟨v, fun _ h h' => False.elim (not_lt_of_ge h h')⟩

private theorem band_extend {lo n k finish : ℕ} {s w : Box} (hn : 0 < n)
    (e : n+k = finish) (hi : finish ≤ 49153)
    (prior : Band lo n s) (ok : combined k n s = some w) : Band lo finish w := by
  subst finish
  obtain ⟨r,c⟩ := combined_sound ok
  obtain ⟨hv, localBounds⟩ := GoldbachFastScalar.run_sound mu k n s w hn prior.1
    (fun _ hn' h' => mu_spec (by omega) (by omega)) r
  have strong := checkCells_sound hn prior.1 hi c
  refine ⟨hv, fun y hy remaining => ?_⟩
  by_cases left : y < (n:ℝ)
  · exact prior.2 y hy left
  · exact ⟨localBounds y (le_of_not_gt left) (by simpa only [Nat.cast_add] using remaining),
      fun _ => strong y (le_of_not_gt left) remaining⟩
private def box36864 : Box := ⟨-102920156552305, -102920155789972, 1000035241851669933, 1000035509025793197⟩
private def box37376 : Box := ⟨-775518692278972, -775518691516330, 1000030081957602072, 1000030349131740344⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until37376 (seed : box36864.valid 36864) : Band 36864 37376 box37376 :=
  band_extend (n:=36864) (k:=512) (s:=box36864) (by decide) rfl (by decide)
    (band_self seed) (by decide +kernel)
private def box37888 : Box := ⟨-855591775135859, -855591774372910, 1000018635409574568, 1000018902583732066⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until37888 (seed : box36864.valid 36864) : Band 36864 37888 box37888 :=
  band_extend (n:=37376) (k:=512) (s:=box37376) (by decide) rfl (by decide)
    (until37376 seed) (by decide +kernel)
private def box38400 : Box := ⟨-984138922162511, -984138921399247, 1000008825143786324, 1000009092317961583⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until38400 (seed : box36864.valid 36864) : Band 36864 38400 box38400 :=
  band_extend (n:=37888) (k:=512) (s:=box37888) (by decide) rfl (by decide)
    (until37888 seed) (by decide +kernel)
private def box38912 : Box := ⟨-437648191760582, -437648190997013, 1000002644585071958, 1000002911759262238⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until38912 (seed : box36864.valid 36864) : Band 36864 38912 box38912 :=
  band_extend (n:=38400) (k:=512) (s:=box38400) (by decide) rfl (by decide)
    (until38400 seed) (by decide +kernel)
private def box39424 : Box := ⟨-536569981777640, -536569981013755, 999999486112616175, 999999753286819456⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until39424 (seed : box36864.valid 36864) : Band 36864 39424 box39424 :=
  band_extend (n:=38912) (k:=512) (s:=box38912) (by decide) rfl (by decide)
    (until38912 seed) (by decide +kernel)
private def box39936 : Box := ⟨-233114482030321, -233114481266130, 999995549037263280, 999995816211479716⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until39936 (seed : box36864.valid 36864) : Band 36864 39936 box39936 :=
  band_extend (n:=39424) (k:=512) (s:=box39424) (by decide) rfl (by decide)
    (until39424 seed) (by decide +kernel)
private def box40448 : Box := ⟨-109343010491004, -109343009726498, 999992737878924549, 999993005053153255⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until40448 (seed : box36864.valid 36864) : Band 36864 40448 box40448 :=
  band_extend (n:=39936) (k:=512) (s:=box39936) (by decide) rfl (by decide)
    (until39936 seed) (by decide +kernel)
private def box40960 : Box := ⟨-108525214883356, -108525214118540, 999992185688776603, 999992452863016180⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until40960 (seed : box36864.valid 36864) : Band 36864 40960 box40960 :=
  band_extend (n:=40448) (k:=512) (s:=box40448) (by decide) rfl (by decide)
    (until40448 seed) (by decide +kernel)
private def box41472 : Box := ⟨-181084783479145, -181084782714016, 999990617057887695, 999990884232138792⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until41472 (seed : box36864.valid 36864) : Band 36864 41472 box41472 :=
  band_extend (n:=40960) (k:=512) (s:=box40960) (by decide) rfl (by decide)
    (until40960 seed) (by decide +kernel)
private def box41984 : Box := ⟨-875112624320918, -875112623555474, 999985093346685101, 999985360520949533⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until41984 (seed : box36864.valid 36864) : Band 36864 41984 box41984 :=
  band_extend (n:=41472) (k:=512) (s:=box41472) (by decide) rfl (by decide)
    (until41472 seed) (by decide +kernel)
private def box42496 : Box := ⟨-1419155957271885, -1419155956506130, 999971659479333746, 999971926653615750⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until42496 (seed : box36864.valid 36864) : Band 36864 42496 box42496 :=
  band_extend (n:=41984) (k:=512) (s:=box41984) (by decide) rfl (by decide)
    (until41984 seed) (by decide +kernel)
private def box43008 : Box := ⟨-1771650438946177, -1771650438180107, 999950924954333570, 999951192128636869⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until43008 (seed : box36864.valid 36864) : Band 36864 43008 box43008 :=
  band_extend (n:=42496) (k:=512) (s:=box42496) (by decide) rfl (by decide)
    (until42496 seed) (by decide +kernel)
private def box43520 : Box := ⟨-685395090806535, -685395090040152, 999936275826354796, 999936543000675785⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until43520 (seed : box36864.valid 36864) : Band 36864 43520 box43520 :=
  band_extend (n:=43008) (k:=512) (s:=box43008) (by decide) rfl (by decide)
    (until43008 seed) (by decide +kernel)
private def box44032 : Box := ⟨-593274126237254, -593274125470559, 999929539334806754, 999929806509140976⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until44032 (seed : box36864.valid 36864) : Band 36864 44032 box44032 :=
  band_extend (n:=43520) (k:=512) (s:=box43520) (by decide) rfl (by decide)
    (until43520 seed) (by decide +kernel)
private def box44544 : Box := ⟨107229056636439, 107229057403443, 999927260417181551, 999927527591526813⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until44544 (seed : box36864.valid 36864) : Band 36864 44544 box44544 :=
  band_extend (n:=44032) (k:=512) (s:=box44032) (by decide) rfl (by decide)
    (until44032 seed) (by decide +kernel)
private def box45056 : Box := ⟨17582209747795, 17582210515111, 999927614006486539, 999927881180841719⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until45056 (seed : box36864.valid 36864) : Band 36864 45056 box45056 :=
  band_extend (n:=44544) (k:=512) (s:=box44544) (by decide) rfl (by decide)
    (until44544 seed) (by decide +kernel)
private def box45568 : Box := ⟨-71180737928184, -71180737160554, 999926823546928809, 999927090721293913⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until45568 (seed : box36864.valid 36864) : Band 36864 45568 box45568 :=
  band_extend (n:=45056) (k:=512) (s:=box45056) (by decide) rfl (by decide)
    (until45056 seed) (by decide +kernel)
private def box46080 : Box := ⟨691753294563607, 691753295331548, 999929424408577386, 999929691582953221⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until46080 (seed : box36864.valid 36864) : Band 36864 46080 box46080 :=
  band_extend (n:=45568) (k:=512) (s:=box45568) (by decide) rfl (by decide)
    (until45568 seed) (by decide +kernel)
private def box46592 : Box := ⟨714088570772329, 714088571540583, 999937945108147689, 999938212282536745⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until46592 (seed : box36864.valid 36864) : Band 36864 46592 box46592 :=
  band_extend (n:=46080) (k:=512) (s:=box46080) (by decide) rfl (by decide)
    (until46080 seed) (by decide +kernel)
private def box47104 : Box := ⟨1033705014060626, 1033705014829193, 999946925381917825, 999947192556320114⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until47104 (seed : box36864.valid 36864) : Band 36864 47104 box47104 :=
  band_extend (n:=46592) (k:=512) (s:=box46592) (by decide) rfl (by decide)
    (until46592 seed) (by decide +kernel)
private def box47616 : Box := ⟨1203934546277502, 1203934547046383, 999960328906828641, 999960596081245994⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until47616 (seed : box36864.valid 36864) : Band 36864 47616 box47616 :=
  band_extend (n:=47104) (k:=512) (s:=box47104) (by decide) rfl (by decide)
    (until47104 seed) (by decide +kernel)
private def box48128 : Box := ⟨1495501182732840, 1495501183502029, 999973882549294598, 999974149723726844⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until48128 (seed : box36864.valid 36864) : Band 36864 48128 box48128 :=
  band_extend (n:=47616) (k:=512) (s:=box47616) (by decide) rfl (by decide)
    (until47616 seed) (by decide +kernel)
private def box48640 : Box := ⟨1703991737019368, 1703991737788867, 999992619798588840, 999992886973038003⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until48640 (seed : box36864.valid 36864) : Band 36864 48640 box48640 :=
  band_extend (n:=48128) (k:=512) (s:=box48128) (by decide) rfl (by decide)
    (until48128 seed) (by decide +kernel)
private def box49152 : Box := ⟨1642026006570999, 1642026007340807, 1000009528656236795, 1000009795830701827⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until49152 (seed : box36864.valid 36864) : Band 36864 49152 box49152 :=
  band_extend (n:=48640) (k:=512) (s:=box48640) (by decide) rfl (by decide)
    (until48640 seed) (by decide +kernel)
private def box49153 : Box := ⟨1621681368400388, 1621681369170197, 1000009562063001589, 1000009829237466652⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 30000000 in
private theorem until49153 (seed : box36864.valid 36864) : Band 36864 49153 box49153 :=
  band_extend (n:=49152) (k:=1) (s:=box49152) (by decide) rfl (by decide)
    (until49152 seed) (by decide +kernel)
theorem boundedBand (v : box36864.valid 36864) : Band 36864 49153 box49153 := until49153 v
end GoldbachStrongScalar
end

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1_H1_R1.H4 := GoldbachStrongScalar.boundedBand
