import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R2_H1_R1_H2_R1
import Mathlib

/-! Adapted from Gerald1/RSBounds 82d7a55f02e52cd071cd8ed800cc889a23ad3e61 and
calr3/ternary-goldbach 192ca57362fa3ee737cd83205cb9ea99526c4553 (Apache-2.0).
The endpoint argument includes code from gersh/attested-compute
028462066f8537e3b90fcd83c32194f1cd526e46. Copyright (c) 2026 Gershon Bialer.
Permission is hereby granted, free of charge, to any person obtaining a copy of this
software and associated documentation files (the Software), to deal in the Software
without restriction, including without limitation the rights to use, copy, modify, merge,
publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons
to whom the Software is furnished to do so, subject to the following conditions:
The above copyright notice and this permission notice shall be included in all copies
or substantial portions of the Software. THE SOFTWARE IS PROVIDED AS IS, WITHOUT WARRANTY
OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF
MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL
THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY,
WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION
WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE. -/

section
open Real Finset Filter Topology
namespace TernaryGoldbach.Prelim.RamPf
theorem hasSum_log {a : ℝ} (ha : 0 < a) :
    HasSum (fun k : ℕ => (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1))
      (Real.log (1 + a⁻¹)) := Real.hasSum_log_one_add_inv ha
theorem log_term_nonneg {a : ℝ} (ha : 0 < a) (k : ℕ) :
    0 ≤ (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1) := by positivity
theorem log_one_add_inv_ge {a : ℝ} (ha : 0 < a) : 2 / (2 * a + 1) ≤ Real.log (1 + a⁻¹) := by
  have := le_hasSum (hasSum_log ha) 0 (fun k _ => log_term_nonneg ha k)
  simp only [Nat.cast_zero, mul_zero, zero_add, div_one, mul_one, pow_one] at this
  rw [div_eq_mul_one_div]; exact this
theorem log_one_add_inv_bounds {a : ℝ} (ha : 0 < a) (K : ℕ) :
    ∑ k ∈ range K, (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1) ≤
        Real.log (1 + a⁻¹) ∧
      Real.log (1 + a⁻¹) ≤ ∑ k ∈ range K, (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1) +
        2 / (2 * K + 1) * (1 / (2 * a + 1)) ^ (2 * K + 1) / (1 - (1 / (2 * a + 1)) ^ 2) := by
  have h := hasSum_log ha
  refine ⟨sum_le_hasSum _ (fun k _ => log_term_nonneg ha k) h, ?_⟩
  set y : ℝ := 1 / (2 * a + 1) with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y < 1 := by rw [hy, div_lt_one (by linarith)]; linarith
  have hy2 : y ^ 2 < 1 := by nlinarith
  set f : ℕ → ℝ := fun k => (2 : ℝ) * (1 / (2 * k + 1)) * y ^ (2 * k + 1) with hf
  have htail := (hasSum_nat_add_iff' K).2 h
  have hg : HasSum (fun k : ℕ => 2 / (2 * K + 1) * y ^ (2 * K + 1) * (y ^ 2) ^ k)
      (2 / (2 * K + 1) * y ^ (2 * K + 1) / (1 - y ^ 2)) := by
    have := (hasSum_geometric_of_lt_one (by positivity) hy2).mul_left (2 / (2 * K + 1) * y ^ (2 * K + 1))
    rwa [← div_eq_mul_inv] at this
  have hle : ∀ k, f (k + K) ≤ 2 / (2 * K + 1) * y ^ (2 * K + 1) * (y ^ 2) ^ k := by
    intro k
    simp only [hf]
    have e : y ^ (2 * (↑(k + K) : ℕ) + 1) = y ^ (2 * K + 1) * (y ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [show (2 : ℝ) * ((k + K : ℕ) : ℝ) + 1 = 2 * (k + K : ℕ) + 1 from rfl]
    have e2 : y ^ (2 * (k + K) + 1) = y ^ (2 * K + 1) * (y ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    rw [e2]
    have hk : (2 : ℝ) * (1 / (2 * ((k + K : ℕ) : ℝ) + 1)) ≤ 2 / (2 * K + 1) := by
      rw [mul_one_div]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hp : 0 ≤ y ^ (2 * K + 1) * (y ^ 2) ^ k := by positivity
    calc (2 : ℝ) * (1 / (2 * ((k + K : ℕ) : ℝ) + 1)) * (y ^ (2 * K + 1) * (y ^ 2) ^ k)
        ≤ 2 / (2 * K + 1) * (y ^ (2 * K + 1) * (y ^ 2) ^ k) := mul_le_mul_of_nonneg_right hk hp
      _ = _ := by ring
  have hT := hasSum_le hle htail hg
  linarith
end TernaryGoldbach.Prelim.RamPf
end

section
open Finset Real
namespace TernaryGoldbach.Prelim.LogWalk
open TernaryGoldbach.Prelim.RamPf (log_one_add_inv_bounds)
def incrAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => incrAux k n + 2 * 10 ^ 30 / ((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1))
def incrLo (n : ℕ) : ℕ := incrAux 12 n
def incrHi (n : ℕ) : ℕ := incrAux 12 n + 12 + 3 * 10 ^ 30 / (25 * (2 * n + 1) ^ 25) + 1
theorem incrAux_le (n : ℕ) : ∀ k, (incrAux k n : ℝ) ≤
    10 ^ 30 * ∑ j ∈ range k, (2 : ℝ) * (1 / (2 * j + 1)) * (1 / (2 * (n : ℝ) + 1)) ^ (2 * j + 1)
  | 0 => by simp [incrAux]
  | k + 1 => by
    rw [incrAux, sum_range_succ, mul_add, Nat.cast_add]
    refine add_le_add (incrAux_le n k) ?_
    have := Nat.cast_div_le (α := ℝ) (m := 2 * 10 ^ 30) (n := (2 * k + 1) * (2 * n + 1) ^ (2 * k + 1))
    refine this.trans (le_of_eq ?_)
    rw [one_div_pow]
    push_cast
    field_simp
    norm_num
theorem le_incrAux (n : ℕ) : ∀ k, 10 ^ 30 * ∑ j ∈ range k,
    (2 : ℝ) * (1 / (2 * j + 1)) * (1 / (2 * (n : ℝ) + 1)) ^ (2 * j + 1) ≤ (incrAux k n : ℝ) + k
  | 0 => by simp [incrAux]
  | k + 1 => by
    rw [incrAux, sum_range_succ, mul_add, Nat.cast_add, Nat.cast_succ]
    have h1 := le_incrAux n k
    have hpos : 0 < (2 * k + 1) * (2 * n + 1) ^ (2 * k + 1) := by positivity
    have h2 := Nat.lt_div_mul_add (a := 2 * 10 ^ 30) hpos
    have h3 : ((2 * 10 ^ 30 : ℕ) : ℝ) < ((2 * 10 ^ 30 / ((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1)) : ℕ) : ℝ) *
        (((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1) : ℕ) : ℝ) + (((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1) : ℕ) : ℝ) := by
      exact_mod_cast h2
    have hq : (0 : ℝ) < (((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1) : ℕ) : ℝ) := by exact_mod_cast hpos
    have h4 : (10 : ℝ) ^ 30 * (2 * (1 / (2 * (k : ℝ) + 1)) * (1 / (2 * (n : ℝ) + 1)) ^ (2 * k + 1)) ≤
        ((2 * 10 ^ 30 / ((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1)) : ℕ) : ℝ) + 1 := by
      have e : (10 : ℝ) ^ 30 * (2 * (1 / (2 * (k : ℝ) + 1)) * (1 / (2 * (n : ℝ) + 1)) ^ (2 * k + 1)) =
          ((2 * 10 ^ 30 : ℕ) : ℝ) / (((2 * k + 1) * (2 * n + 1) ^ (2 * k + 1) : ℕ) : ℝ) := by
        rw [one_div_pow]; push_cast; field_simp; norm_num
      rw [e, div_le_iff₀ hq]; linarith
    linarith
theorem incr_bounds {n : ℕ} (hn : 1 ≤ n) :
    (incrLo n : ℝ) ≤ 10 ^ 30 * Real.log (1 + (n : ℝ)⁻¹) ∧
      10 ^ 30 * Real.log (1 + (n : ℝ)⁻¹) ≤ (incrHi n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := log_one_add_inv_bounds hn0 12
  refine ⟨(incrAux_le n 12).trans (by nlinarith), ?_⟩
  have h3 := le_incrAux n 12
  set y : ℝ := 1 / (2 * (n : ℝ) + 1) with hy
  have hy0 : 0 < y := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hy3 : y ≤ 1 / 3 := by
    rw [hy, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have htail : 2 / (2 * ((12 : ℕ) : ℝ) + 1) * y ^ (2 * 12 + 1) / (1 - y ^ 2) ≤ 3 / 25 * y ^ 25 := by
    have h1y : 8 / 9 ≤ 1 - y ^ 2 := by nlinarith
    rw [div_le_iff₀ (by linarith)]
    push_cast
    have : 0 ≤ y ^ 25 := by positivity
    nlinarith
  have hfl : (10 : ℝ) ^ 30 * (3 / 25 * y ^ 25) ≤ ((3 * 10 ^ 30 / (25 * (2 * n + 1) ^ 25) : ℕ) : ℝ) + 1 := by
    have hpos : 0 < 25 * (2 * n + 1) ^ 25 := by positivity
    have h2 := Nat.lt_div_mul_add (a := 3 * 10 ^ 30) hpos
    have hq : (0 : ℝ) < ((25 * (2 * n + 1) ^ 25 : ℕ) : ℝ) := by exact_mod_cast hpos
    have h3' : ((3 * 10 ^ 30 : ℕ) : ℝ) < ((3 * 10 ^ 30 / (25 * (2 * n + 1) ^ 25) : ℕ) : ℝ) *
        ((25 * (2 * n + 1) ^ 25 : ℕ) : ℝ) + ((25 * (2 * n + 1) ^ 25 : ℕ) : ℝ) := by exact_mod_cast h2
    have e : (10 : ℝ) ^ 30 * (3 / 25 * y ^ 25) = ((3 * 10 ^ 30 : ℕ) : ℝ) / ((25 * (2 * n + 1) ^ 25 : ℕ) : ℝ) := by
      rw [hy, one_div_pow]; push_cast; field_simp; norm_num
    rw [e, div_le_iff₀ hq]; linarith
  unfold incrHi
  push_cast
  push_cast at h3
  nlinarith
def isPr (p : ℕ) : Bool :=
  2 ≤ p && (List.range' 2 146).all (fun d => p < d * d || p % d != 0)
theorem isPr_iff {p : ℕ} (hp : p < 21609) : isPr p = true ↔ p.Prime := by
  unfold isPr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · intro h
    rw [Nat.prime_def_le_sqrt]
    refine ⟨h.1, fun m hm2 hms hdvd => ?_⟩
    have hmm : m * m ≤ p := Nat.le_sqrt.1 hms
    have hm : m ≤ 147 := by nlinarith
    rcases h.2 m ⟨hm2, by omega⟩ with h1 | h1
    · omega
    · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)
  · intro h
    refine ⟨h.two_le, fun d hd => ?_⟩
    by_cases hdd : p < d * d
    · exact Or.inl hdd
    · right
      intro hmod
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases h.eq_one_or_self_of_dvd d hdvd with h1 | h1
      · omega
      · subst h1; nlinarith
theorem floor_div_bounds (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b ∧ (a : ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1 := by
  refine ⟨Nat.cast_div_le, ?_⟩
  have h2 := Nat.lt_div_mul_add (a := a) hb
  have hq : (0 : ℝ) < b := by exact_mod_cast hb
  have : (a : ℝ) < ((a / b : ℕ) : ℝ) * b + b := by exact_mod_cast h2
  rw [div_le_iff₀ hq]; linarith
end TernaryGoldbach.Prelim.LogWalk
end

section
open Finset Real
open scoped ArithmeticFunction.vonMangoldt
namespace TernaryGoldbach.Prelim.MertWalk
open TernaryGoldbach.Prelim.LogWalk
def PPL : List (ℕ × ℕ × ℕ) := [(4, 2, 2), (8, 2, 3), (9, 3, 2), (16, 2, 4), (25, 5, 2), (27, 3, 3), (32, 2, 5), (49, 7, 2), (64, 2, 6), (81, 3, 4), (121, 11, 2), (125, 5, 3), (128, 2, 7), (169, 13, 2), (243, 3, 5), (256, 2, 8), (289, 17, 2), (343, 7, 3), (361, 19, 2), (512, 2, 9), (529, 23, 2), (625, 5, 4), (729, 3, 6), (841, 29, 2), (961, 31, 2), (1024, 2, 10), (1331, 11, 3), (1369, 37, 2), (1681, 41, 2), (1849, 43, 2), (2048, 2, 11), (2187, 3, 7), (2197, 13, 3), (2209, 47, 2), (2401, 7, 4), (2809, 53, 2), (3125, 5, 5), (3481, 59, 2), (3721, 61, 2), (4096, 2, 12), (4489, 67, 2), (4913, 17, 3), (5041, 71, 2), (5329, 73, 2), (6241, 79, 2), (6561, 3, 8), (6859, 19, 3), (6889, 83, 2), (7921, 89, 2), (8192, 2, 13), (9409, 97, 2)]
def ppFind : List (ℕ × ℕ × ℕ) → ℕ → Option (ℕ × ℕ)
  | [], _ => none
  | (m', p, k) :: l, m => if m' = m then some (p, k) else ppFind l m
theorem ppFind_mem : ∀ {l : List (ℕ × ℕ × ℕ)} {m p k : ℕ}, ppFind l m = some (p, k) → (m, p, k) ∈ l
  | [], _, _, _, h => by simp [ppFind] at h
  | (m', p', k') :: l, m, p, k, h => by
    unfold ppFind at h
    split_ifs at h with hm
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      subst hm
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ppFind_mem h)
theorem PPL_ok : PPL.all (fun e => isPr e.2.1 && e.2.1 ^ e.2.2 == e.1 && decide (2 ≤ e.2.2) &&
    decide (e.1 ≤ 10002)) = true := by
  decide +kernel
theorem PPL_complete_b : (List.range 101).all (fun p => (List.range 14).all (fun k =>
    !(isPr p && decide (2 ≤ k) && decide (p ^ k ≤ 10002)) || ppFind PPL (p ^ k) == some (p, k))) = true := by
  decide +kernel
theorem PPL_complete {p k : ℕ} (hp : p < 101) (hk : k < 14) (h1 : isPr p = true) (h2 : 2 ≤ k)
    (h3 : p ^ k ≤ 10002) : ppFind PPL (p ^ k) = some (p, k) := by
  have := List.all_eq_true.1 (List.all_eq_true.1 PPL_complete_b p (List.mem_range.2 hp)) k
    (List.mem_range.2 hk)
  simp only [h1, decide_eq_true h2, decide_eq_true h3, Bool.and_self, Bool.not_true,
    Bool.false_or, beq_iff_eq] at this
  exact this
theorem vM_of_mem {m p k : ℕ} (h : (m, p, k) ∈ PPL) :
    Λ m = Real.log m / k ∧ 2 ≤ k := by
  have h1 := List.all_eq_true.1 PPL_ok _ h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
  obtain ⟨⟨⟨hp, hpk⟩, hk⟩, hm⟩ := h1
  have hp' : p.Prime := (isPr_iff (by
    have : p ≤ p ^ k := Nat.le_self_pow (by omega) p
    omega)).1 hp
  subst hpk
  refine ⟨?_, hk⟩
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
    ArithmeticFunction.vonMangoldt_apply_prime hp', Nat.cast_pow, Real.log_pow]
  have : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  field_simp
theorem vM_zero {m : ℕ} (hm : m ≤ 10002) (h1 : isPr m = false) (h2 : ppFind PPL m = none) :
    Λ m = 0 := by
  by_contra hne
  obtain ⟨p, k, hp, hk, rfl⟩ :=
    (isPrimePow_nat_iff _).1 (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hne)
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have : k = 1 := by omega
    subst this
    rw [pow_one] at h1 hm
    have := (isPr_iff (by omega)).2 hp
    rw [h1] at this; exact Bool.false_ne_true this
  · have hp2 := hp.two_le
    have hpp : p * p ≤ 10002 := by
      have : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk2
      nlinarith
    have hp101 : p < 101 := by nlinarith
    have hk14 : k < 14 := by
      by_contra hk'
      have : 2 ^ 14 ≤ p ^ k :=
        (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.pow_le_pow_left hp2 k)
      omega
    have := PPL_complete hp101 hk14 ((isPr_iff (by omega)).2 hp) hk2 hm
    rw [h2] at this; cases this
def lamB (m Lo Hi : ℕ) : ℕ × ℕ :=
  if isPr m then (Lo, Hi) else
    match ppFind PPL m with
    | some (_, k) => (Lo / k, Hi / k + 1)
    | none => (0, 0)
theorem lamB_spec {m Lo Hi : ℕ} (hm : m ≤ 10002) (h1 : (Lo : ℝ) ≤ 10 ^ 30 * Real.log m)
    (h2 : 10 ^ 30 * Real.log m ≤ Hi) :
    ((lamB m Lo Hi).1 : ℝ) ≤ 10 ^ 30 * Λ m ∧ 10 ^ 30 * Λ m ≤ (lamB m Lo Hi).2 := by
  unfold lamB
  split_ifs with hp
  · rw [ArithmeticFunction.vonMangoldt_apply_prime ((isPr_iff (by omega)).1 hp)]
    exact ⟨h1, h2⟩
  · split
    · rename_i p k hf
      obtain ⟨hΛ, hk⟩ := vM_of_mem (ppFind_mem hf)
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      obtain ⟨a1, -⟩ := floor_div_bounds Lo k (by omega)
      obtain ⟨-, b2⟩ := floor_div_bounds Hi k (by omega)
      rw [hΛ]
      have e : (10 : ℝ) ^ 30 * (Real.log m / k) = 10 ^ 30 * Real.log m / k := by ring
      rw [e]
      constructor
      · exact a1.trans (div_le_div_of_nonneg_right h1 hk0.le)
      · push_cast
        exact (div_le_div_of_nonneg_right h2 hk0.le).trans b2
    · rename_i hf
      rw [vM_zero hm (by simpa using hp) hf]
      simp
end TernaryGoldbach.Prelim.MertWalk
end

section
namespace TernaryGoldbach.RSBounds.PsiSieveEndpointReduction
open Set
def SignedEndpointSafe (point scaleN numerator denominator : ℕ)
    (difference : ℤ) : Prop :=
  difference ≤ 0 ∨ difference.natAbs ^ 2 * denominator ^ 2 ≤
    numerator ^ 2 * point * scaleN ^ 2
theorem signedEndpointSafe_real_generic
    {point scaleN numerator denominator : ℕ} {difference : ℤ}
    (hscaleNat : 0 < scaleN) (hnumNat : 0 < numerator)
    (hdenNat : 0 < denominator)
    (hsafe : SignedEndpointSafe point scaleN numerator denominator difference) :
    (difference : ℝ) / scaleN ≤
      ((numerator : ℝ) / denominator) * Real.sqrt point := by
  change difference ≤ 0 ∨
      difference.natAbs ^ 2 * denominator ^ 2 ≤
        numerator ^ 2 * point * scaleN ^ 2 at hsafe
  have hscale : (0 : Real) < scaleN := by exact_mod_cast hscaleNat
  have hnum : (0 : Real) < numerator := by exact_mod_cast hnumNat
  have hden : (0 : Real) < denominator := by exact_mod_cast hdenNat
  by_cases hdNonpos : difference ≤ 0
  · have hdNonposReal : (difference : Real) ≤ 0 := by
      exact_mod_cast hdNonpos
    have hpoint : (difference : Real) / scaleN ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hdNonposReal hscale.le
    exact hpoint.trans (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  · have hsquare := hsafe.resolve_left hdNonpos
    have hdPos : 0 < difference := lt_of_not_ge hdNonpos
    have habsInt : (difference.natAbs : Int) = difference :=
      Int.natAbs_of_nonneg hdPos.le
    have habsReal : (difference.natAbs : Real) = (difference : Real) := by
      calc
        (difference.natAbs : Real) = ((difference.natAbs : Int) : Real) := by
          norm_num
        _ = (difference : Real) :=
          congrArg (fun value : Int ↦ (value : Real)) habsInt
    have hsquareReal :
        (difference.natAbs : Real) ^ 2 * (denominator : Real) ^ 2 ≤
          (numerator : Real) ^ 2 * (point : Real) * (scaleN : Real) ^ 2 := by
      have hcast :
          ((difference.natAbs ^ 2 * denominator ^ 2 : Nat) : Real) ≤
            ((numerator ^ 2 * point * scaleN ^ 2 : Nat) : Real) :=
        (Nat.cast_le (α := Real)).2 hsquare
      norm_num only [Nat.cast_mul, Nat.cast_pow] at hcast
      exact hcast
    rw [habsReal] at hsquareReal
    have hdiff : 0 ≤ (difference : Real) := by exact_mod_cast hdPos.le
    let normalized : Real :=
      (difference : Real) / scaleN * denominator / numerator
    have hnormalized : 0 ≤ normalized := by
      dsimp [normalized]
      positivity
    have hnormalizedSq : normalized ^ 2 ≤ (point : Real) := by
      have hdenominator :
          0 < (scaleN : Real) ^ 2 * (numerator : Real) ^ 2 :=
        mul_pos (sq_pos_of_pos hscale) (sq_pos_of_pos hnum)
      have hdiv :
          (difference : Real) ^ 2 * (denominator : Real) ^ 2 /
                ((scaleN : Real) ^ 2 * (numerator : Real) ^ 2) ≤
              (point : Real) := by
        apply (div_le_iff₀ hdenominator).2
        calc
          (difference : Real) ^ 2 * (denominator : Real) ^ 2 ≤
              (numerator : Real) ^ 2 * (point : Real) *
                (scaleN : Real) ^ 2 := hsquareReal
          _ = (point : Real) *
              ((scaleN : Real) ^ 2 * (numerator : Real) ^ 2) := by ring
      calc
        normalized ^ 2 =
            (difference : Real) ^ 2 * (denominator : Real) ^ 2 /
              ((scaleN : Real) ^ 2 * (numerator : Real) ^ 2) := by
                dsimp [normalized]
                field_simp
        _ ≤ (point : Real) := hdiv
    have hnormalizedLe : normalized ≤ Real.sqrt point :=
      (Real.le_sqrt hnormalized (by positivity)).2 hnormalizedSq
    calc
      (difference : Real) / scaleN =
          ((numerator : Real) / denominator) * normalized := by
            dsimp [normalized]
            field_simp
      _ ≤ ((numerator : Real) / denominator) * Real.sqrt point :=
        mul_le_mul_of_nonneg_left hnormalizedLe (by positivity)
theorem upperEndpointSafe_real_generic
    {point upper scaleN numerator denominator : ℕ}
    (hscale : 0 < scaleN) (hnum : 0 < numerator) (hden : 0 < denominator)
    (hsafe : SignedEndpointSafe point scaleN numerator denominator
      ((upper : ℤ) - (point : ℤ) * scaleN)) :
    (upper : ℝ) / scaleN - point ≤
      ((numerator : ℝ) / denominator) * Real.sqrt point := by
  have h := signedEndpointSafe_real_generic hscale hnum hden hsafe
  have hd : (0 : ℝ) < scaleN := by exact_mod_cast hscale
  convert h using 1 <;> push_cast <;> field_simp [hd.ne'] <;> ring
theorem lowerEndpointSafe_real_generic
    {point lower scaleN numerator denominator : ℕ}
    (hscale : 0 < scaleN) (hnum : 0 < numerator) (hden : 0 < denominator)
    (hsafe : SignedEndpointSafe point scaleN numerator denominator
      ((point : ℤ) * scaleN - lower)) :
    (point : ℝ) - (lower : ℝ) / scaleN ≤
      ((numerator : ℝ) / denominator) * Real.sqrt point := by
  have h := signedEndpointSafe_real_generic hscale hnum hden hsafe
  have hd : (0 : ℝ) < scaleN := by exact_mod_cast hscale
  convert h using 1 <;> push_cast <;> field_simp [hd.ne'] <;> ring
theorem normalized_error_antitone {C : ℝ} (hC : 0 ≤ C) :
    AntitoneOn (fun x : ℝ => (C - x) / Real.sqrt x) (Ioi 0) := by
  intro a ha b hb hab
  have hs := Real.sqrt_le_sqrt hab
  have hd := div_le_div_of_nonneg_left hC (Real.sqrt_pos.mpr ha) hs
  simpa only [sub_div, Real.div_sqrt] using sub_le_sub hd hs
theorem constant_gap_abs_le {a b x C k : ℝ}
    (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) (hC : 0 ≤ C)
    (hupper : C - a ≤ k * Real.sqrt a)
    (hlower : b - C ≤ k * Real.sqrt b) :
    |C - x| ≤ k * Real.sqrt x := by
  have hx : 0 < x := ha.trans_le hax
  have hb : 0 < b := hx.trans_le hxb
  have hmono := normalized_error_antitone hC
  have hu : (C - a) / Real.sqrt a ≤ k :=
    (div_le_iff₀ (Real.sqrt_pos.mpr ha)).mpr hupper
  have hl : -k ≤ (C - b) / Real.sqrt b := by
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hb)).mpr
    linarith
  apply abs_le.mpr
  constructor
  · have hh := (le_div_iff₀ (Real.sqrt_pos.mpr hx)).mp
      (hl.trans (hmono hx hb hxb))
    simpa only [neg_mul] using hh
  · exact (div_le_iff₀ (Real.sqrt_pos.mpr hx)).mp ((hmono ha hx hax).trans hu)
theorem psi_eq_of_no_prime_powers {a x : ℝ} (hax : a ≤ x)
    (hgap : ∀ n : ℕ, a < (n : ℝ) → (n : ℝ) ≤ x → ¬ IsPrimePow n) :
    Chebyshev.psi x = Chebyshev.psi a := by
  unfold Chebyshev.psi
  symm
  apply Finset.sum_subset (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hax))
  intro n hnx hna
  rcases Finset.mem_Ioc.mp hnx with ⟨hnpos, hnle⟩
  have han : a < (n : ℝ) := Nat.lt_of_floor_lt (Nat.lt_of_not_ge (by
    intro hn
    exact hna (Finset.mem_Ioc.mpr ⟨hnpos, hn⟩)))
  have hreal : (n : ℝ) ≤ x := (Nat.le_floor_iff' hnpos.ne').mp hnle
  exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr (hgap n han hreal)
theorem psi_gap_abs_le {a b x k : ℝ}
    (ha : 0 < a) (hax : a ≤ x) (hxb : x < b)
    (hgap : ∀ n : ℕ, a < (n : ℝ) → (n : ℝ) < b → ¬ IsPrimePow n)
    (hupper : Chebyshev.psi a - a ≤ k * Real.sqrt a)
    (hlower : b - Chebyshev.psi a ≤ k * Real.sqrt b) :
    |Chebyshev.psi x - x| ≤ k * Real.sqrt x := by
  have he := psi_eq_of_no_prime_powers hax
    (fun n han hnx => hgap n han (hnx.trans_lt hxb))
  rw [he]
  exact constant_gap_abs_le ha hax hxb.le (Chebyshev.psi_nonneg a) hupper hlower
theorem psi_gap_abs_le_four_fifths_of_guards
    {a b lower upper scaleN : ℕ} {x : ℝ}
    (ha : 0 < a) (hscale : 0 < scaleN)
    (hax : (a : ℝ) ≤ x) (hxb : x < (b : ℝ))
    (hgap : ∀ n : ℕ, (a : ℝ) < n → (n : ℝ) < b → ¬ IsPrimePow n)
    (henclosure : (lower : ℝ) / scaleN ≤ Chebyshev.psi a ∧
      Chebyshev.psi a ≤ (upper : ℝ) / scaleN)
    (hupper : SignedEndpointSafe a scaleN 4 5
      ((upper : ℤ) - (a : ℤ) * scaleN))
    (hlower : SignedEndpointSafe b scaleN 4 5
      ((b : ℤ) * scaleN - lower)) :
    |Chebyshev.psi x - x| ≤ (4 / 5 : ℝ) * Real.sqrt x := by
  have hu := upperEndpointSafe_real_generic hscale (by norm_num : 0 < (4 : ℕ))
    (by norm_num : 0 < (5 : ℕ)) hupper
  have hl := lowerEndpointSafe_real_generic hscale (by norm_num : 0 < (4 : ℕ))
    (by norm_num : 0 < (5 : ℕ)) hlower
  norm_num only [Nat.cast_ofNat] at hu hl
  apply psi_gap_abs_le (by exact_mod_cast ha) hax hxb hgap
  · exact (sub_le_sub_right henclosure.2 (a : ℝ)).trans hu
  · exact (sub_le_sub_left henclosure.1 (b : ℝ)).trans hl
theorem psi_prejump_state {a b : ℕ} (hab : a < b)
    (hgap : ∀ n : ℕ, a < n → n < b → ¬ IsPrimePow n) :
    Chebyshev.psi ((b - 1 : ℕ) : ℝ) = Chebyshev.psi a := by
  have hpred : a ≤ b - 1 := by omega
  apply psi_eq_of_no_prime_powers (by exact_mod_cast hpred)
  intro n han hnb
  apply hgap n (by exact_mod_cast han)
  have hn : n ≤ b - 1 := by exact_mod_cast hnb
  omega
theorem psi_interval_abs_le_of_gap_cover {L R : ℕ} {k : ℝ}
    (hL : 0 < L)
    (hterminal : |Chebyshev.psi R - R| ≤ k * Real.sqrt R)
    (hcover : ∀ n : ℕ, L ≤ n → n < R → ∃ a b : ℕ,
      0 < a ∧ a ≤ n ∧ n < b ∧
      (∀ m : ℕ, a < m → m < b → ¬ IsPrimePow m) ∧
      Chebyshev.psi a - a ≤ k * Real.sqrt a ∧
      (b : ℝ) - Chebyshev.psi a ≤ k * Real.sqrt b)
    {x : ℝ} (hLx : (L : ℝ) ≤ x) (hxR : x ≤ (R : ℝ)) :
    |Chebyshev.psi x - x| ≤ k * Real.sqrt x := by
  by_cases hx : x = (R : ℝ)
  · simpa only [hx] using hterminal
  have hxlt : x < (R : ℝ) := lt_of_le_of_ne hxR hx
  have hxpos : 0 < x := (by exact_mod_cast hL : (0 : ℝ) < L).trans_le hLx
  have hfloorL : L ≤ ⌊x⌋₊ := (Nat.le_floor_iff hxpos.le).mpr hLx
  have hfloorR : ⌊x⌋₊ < R := (Nat.floor_lt hxpos.le).mpr hxlt
  obtain ⟨a, b, ha, han, hnb, hgap, hu, hl⟩ := hcover ⌊x⌋₊ hfloorL hfloorR
  have hax : (a : ℝ) ≤ x :=
    (by exact_mod_cast han : (a : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hxpos.le)
  have hxb : x < (b : ℝ) := (Nat.floor_lt hxpos.le).mp hnb
  apply psi_gap_abs_le (by exact_mod_cast ha) hax hxb
  · intro m ham hmb
    exact hgap m (by exact_mod_cast ham) (by exact_mod_cast hmb)
  · exact hu
  · exact hl
end TernaryGoldbach.RSBounds.PsiSieveEndpointReduction
end

section
namespace PsiFinite
open Real Finset
open scoped ArithmeticFunction.vonMangoldt
universe u
def brk {α : Sort u} (x : α) : α := x
def D : Nat := 1000000000000000000000000000000
def guardUp (num den point up : Nat) : Bool :=
  Nat.ble up (point * D) ||
    Nat.ble ((up - point * D) * (up - point * D) * (den * den))
      (num * num * point * (D * D))
def guardLow (num den point low : Nat) : Bool :=
  Nat.ble (point * D) low ||
    Nat.ble ((point * D - low) * (point * D - low) * (den * den))
      (num * num * point * (D * D))
theorem psi_natCast (n : ℕ) : Chebyshev.psi n = ∑ m ∈ Ioc 0 n, (Λ m : ℝ) := by
  simp [Chebyshev.psi]
theorem psi_add_nat (A n : ℕ) :
    Chebyshev.psi ((A + n : ℕ) : ℝ) = Chebyshev.psi A + ∑ m ∈ Ioc A (A + n), (Λ m : ℝ) := by
  rw [psi_natCast, psi_natCast, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le A) (Nat.le_add_right A n)]
theorem guardUp_safe {num den point up : ℕ} (h : guardUp num den point up = true) :
    TernaryGoldbach.RSBounds.PsiSieveEndpointReduction.SignedEndpointSafe point D num den ((up : ℤ) - (point : ℤ) * D) := by
  unfold guardUp at h
  unfold TernaryGoldbach.RSBounds.PsiSieveEndpointReduction.SignedEndpointSafe
  rcases Bool.or_eq_true_iff.mp h with h | h
  · left; have := Nat.le_of_ble_eq_true h; omega
  · by_cases hle : up ≤ point * D
    · left; omega
    · right
      have h' := Nat.le_of_ble_eq_true h
      have habs : ((up : ℤ) - (point : ℤ) * D).natAbs = up - point * D := by omega
      rw [habs]
      calc (up - point * D) ^ 2 * den ^ 2 = (up - point * D) * (up - point * D) * (den * den) := by ring
        _ ≤ num * num * point * (D * D) := h'
        _ = num ^ 2 * point * D ^ 2 := by ring
theorem guardLow_safe {num den point low : ℕ} (h : guardLow num den point low = true) :
    TernaryGoldbach.RSBounds.PsiSieveEndpointReduction.SignedEndpointSafe point D num den ((point : ℤ) * D - low) := by
  unfold guardLow at h
  unfold TernaryGoldbach.RSBounds.PsiSieveEndpointReduction.SignedEndpointSafe
  rcases Bool.or_eq_true_iff.mp h with h | h
  · left; have := Nat.le_of_ble_eq_true h; omega
  · by_cases hle : point * D ≤ low
    · left; omega
    · right
      have h' := Nat.le_of_ble_eq_true h
      have habs : ((point : ℤ) * D - low).natAbs = point * D - low := by omega
      rw [habs]
      calc (point * D - low) ^ 2 * den ^ 2 = (point * D - low) * (point * D - low) * (den * den) := by
            ring
        _ ≤ num * num * point * (D * D) := h'
        _ = num ^ 2 * point * D ^ 2 := by ring
theorem D_pos : (0 : ℝ) < (D : ℝ) := by norm_num [D]
end PsiFinite
end

section
namespace PsiFinite
open Real Finset
open TernaryGoldbach.Prelim.LogWalk (incrLo incrHi incr_bounds)
open TernaryGoldbach.Prelim.MertWalk (lamB lamB_spec)
structure WS where
  Llo : ℕ
  Lhi : ℕ
  Plo : ℕ
  Phi : ℕ
deriving DecidableEq
def pstep (n : ℕ) (s : WS) : WS :=
  let Llo := s.Llo + incrLo n
  let Lhi := s.Lhi + incrHi n
  let b := lamB (n + 1) Llo Lhi
  ⟨Llo, Lhi, s.Plo + b.1, s.Phi + b.2⟩
def kNum (n : ℕ) : ℕ := if n < 1500 then 1 else 4
def kDen (n : ℕ) : ℕ := if n < 1500 then 1 else 5
def wcheck (n : ℕ) (s : WS) : Bool :=
  Nat.blt n 8 || (guardUp (kNum n) (kDen n) n s.Phi && guardLow (kNum n) (kDen n) (n + 1) s.Plo)
noncomputable def walkK (len : ℕ) : ℕ → WS → Option WS :=
  Nat.rec (motive := fun _ => ℕ → WS → Option WS) (fun _ s => some s)
    (fun _ ih n s => Bool.rec none (brk (ih (n + 1) (pstep n s))) (wcheck n s)) len
def WInv (n : ℕ) (s : WS) : Prop :=
  (s.Llo : ℝ) ≤ D * Real.log n ∧ D * Real.log n ≤ s.Lhi ∧
    (s.Plo : ℝ) ≤ D * Chebyshev.psi n ∧ D * Chebyshev.psi n ≤ s.Phi
theorem D_eq : (D : ℝ) = 10 ^ 30 := by norm_num [D]
theorem pstep_inv {n : ℕ} (hn : 1 ≤ n) (hn' : n + 1 ≤ 10002) {s : WS} (h : WInv n s) :
    WInv (n + 1) (pstep n s) := by
  obtain ⟨l1, l2, p1, p2⟩ := h
  unfold WInv
  rw [D_eq] at l1 l2 p1 p2 ⊢
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨i1, i2⟩ := incr_bounds hn
  have hlog : Real.log ((n + 1 : ℕ) : ℝ) = Real.log n + Real.log (1 + (n : ℝ)⁻¹) := by
    rw [← Real.log_mul hn0.ne' (by positivity)]; congr 1; push_cast; field_simp
  set Lo := s.Llo + incrLo n
  set Hi := s.Lhi + incrHi n
  have hL1 : (Lo : ℝ) ≤ 10 ^ 30 * Real.log ((n + 1 : ℕ) : ℝ) := by
    rw [hlog]; simp only [Lo]; push_cast; linarith
  have hL2 : 10 ^ 30 * Real.log ((n + 1 : ℕ) : ℝ) ≤ (Hi : ℝ) := by
    rw [hlog]; simp only [Hi]; push_cast; linarith
  obtain ⟨b1, b2⟩ := lamB_spec hn' hL1 hL2
  have hP : Chebyshev.psi ((n + 1 : ℕ) : ℝ) = Chebyshev.psi n +
      (ArithmeticFunction.vonMangoldt (n + 1) : ℝ) := by
    rw [psi_add_nat n 1, Nat.Ioc_succ_singleton, Finset.sum_singleton]
  refine ⟨hL1, hL2, ?_, ?_⟩
  · show ((s.Plo + (lamB (n + 1) Lo Hi).1 : ℕ) : ℝ) ≤ _
    rw [hP, Nat.cast_add]; linarith
  · show _ ≤ ((s.Phi + (lamB (n + 1) Lo Hi).2 : ℕ) : ℝ)
    rw [hP, Nat.cast_add]; linarith
theorem wcheck_bound {n : ℕ} {s : WS} (h : WInv n s) (hc : wcheck n s = true) (hn : 8 ≤ n)
    {x : ℝ} (hx1 : (n : ℝ) ≤ x) (hx2 : x < n + 1) :
    |Chebyshev.psi x - x| ≤ ((kNum n : ℝ) / kDen n) * Real.sqrt x := by
  unfold wcheck at hc
  have h8 : Nat.blt n 8 = false := by rw [Bool.eq_false_iff]; intro h'; simp at h'; omega
  rw [h8, Bool.false_or, Bool.and_eq_true] at hc
  obtain ⟨hu, hl⟩ := hc
  have hnum : 0 < kNum n := by unfold kNum; split_ifs <;> norm_num
  have hden : 0 < kDen n := by unfold kDen; split_ifs <;> norm_num
  have hD := D_pos
  have hU := TernaryGoldbach.RSBounds.PsiSieveEndpointReduction.upperEndpointSafe_real_generic
    (by norm_num [D]) hnum hden (guardUp_safe hu)
  have hL := TernaryGoldbach.RSBounds.PsiSieveEndpointReduction.lowerEndpointSafe_real_generic
    (by norm_num [D]) hnum hden (guardLow_safe hl)
  obtain ⟨-, -, p1, p2⟩ := h
  apply TernaryGoldbach.RSBounds.PsiSieveEndpointReduction.psi_gap_abs_le (a := n) (b := n + 1)
    (by positivity) hx1 hx2
  · intro m hm1 hm2
    exfalso
    have : n < m := by exact_mod_cast hm1
    have : m < n + 1 := by exact_mod_cast hm2
    omega
  · have : Chebyshev.psi n ≤ s.Phi / D := by rw [le_div_iff₀ hD]; linarith
    linarith
  · have : (s.Plo : ℝ) / D ≤ Chebyshev.psi n := by rw [div_le_iff₀ hD]; linarith
    push_cast at hL
    linarith
theorem walkK_zero (n : ℕ) (s : WS) : walkK 0 n s = some s := rfl
theorem walkK_succ (len n : ℕ) (s : WS) :
    walkK (len + 1) n s = if wcheck n s then walkK len (n + 1) (pstep n s) else none := by
  show Bool.rec (motive := fun _ => Option WS) none _ (wcheck n s) = _
  cases wcheck n s <;> rfl
def GapsOK (a b : ℕ) : Prop :=
  ∀ m, a ≤ m → m < b → 8 ≤ m → ∀ x : ℝ, (m : ℝ) ≤ x → x < m + 1 →
    |Chebyshev.psi x - x| ≤ ((kNum m : ℝ) / kDen m) * Real.sqrt x
theorem walkK_sound : ∀ (len n : ℕ) (s s' : WS), 1 ≤ n → n + len ≤ 10002 → WInv n s →
    walkK len n s = some s' → WInv (n + len) s' ∧ GapsOK n (n + len) := by
  intro len
  induction len with
  | zero =>
    intro n s s' _ _ h hw
    rw [walkK_zero] at hw; cases hw
    exact ⟨by simpa using h, fun m h1 h2 => by omega⟩
  | succ len ih =>
    intro n s s' hn hl h hw
    rw [walkK_succ] at hw
    split_ifs at hw with hc
    obtain ⟨h1, h2⟩ := ih (n + 1) _ _ (by omega) (by omega) (pstep_inv hn (by omega) h) hw
    refine ⟨by rwa [show n + (len + 1) = n + 1 + len by ring], ?_⟩
    intro m hm1 hm2 hm8 x hx1 hx2
    rcases eq_or_lt_of_le hm1 with rfl | hlt
    · exact wcheck_bound h hc hm8 hx1 hx2
    · exact h2 m (by omega) (by omega) hm8 x hx1 hx2
theorem winv_one : WInv 1 ⟨0, 0, 0, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Chebyshev.psi_one]
end PsiFinite
end

section
namespace PsiFinite.SmallWalkData
open PsiFinite
theorem wk_0 : walkK 999 1 ⟨0, 0, 0, 0⟩ = some ⟨6907755278982031797560645885971, 6907755278982173426209847618105, 996680912247156642253773724806936, 996680912247181667417464542895705⟩ := by
  decide +kernel
theorem wk_1 : walkK 1000 1000 ⟨6907755278982031797560645885971, 6907755278982173426209847618105, 996680912247156642253773724806936, 996680912247181667417464542895705⟩ = some ⟨7600902459541977106977878005395, 7600902459542118735627079750529, 1994451579978044801951795348274352, 1994451579978089220798516857754149⟩ := by
  decide +kernel
theorem wk_2 : walkK 1000 2000 ⟨7600902459541977106977878005395, 7600902459542118735627079750529, 1994451579978044801951795348274352, 1994451579978089220798516857754149⟩ = some ⟨8006367567650141488955891118828, 8006367567650283117605092876962, 3001094650045204119243658439914020, 3001094650045266782282185725238601⟩ := by
  decide +kernel
theorem wk_3 : walkK 1000 3000 ⟨8006367567650141488955891118828, 8006367567650283117605092876962, 3001094650045204119243658439914020, 3001094650045266782282185725238601⟩ = some ⟨8294049640101922416395110122829, 8294049640102064045044311893963, 3989678686968181797387321606889622, 3989678686968261625818132146084076⟩ := by
  decide +kernel
theorem wk_4 : walkK 1000 4000 ⟨8294049640101922416395110122829, 8294049640102064045044311893963, 3989678686968181797387321606889622, 3989678686968261625818132146084076⟩ = some ⟨8517193191416132172161405211175, 8517193191416273800810606995309, 4997959692237835723214400668158651, 4997959692237932535280727987177676⟩ := by
  decide +kernel
theorem wk_5 : walkK 1000 5000 ⟨8517193191416132172161405211175, 8517193191416273800810606995309, 4997959692237835723214400668158651, 4997959692237932535280727987177676⟩ = some ⟨8699514748210086798373123234359, 8699514748210228427022325031493, 5988114937097214731009734924780468, 5988114937097327830370720449713085⟩ := by
  decide +kernel
theorem wk_6 : walkK 1000 6000 ⟨8699514748210086798373123234359, 8699514748210228427022325031493, 5988114937097214731009734924780468, 5988114937097327830370720449713085⟩ = some ⟨8853665428037345102665998617383, 8853665428037486731315200427517, 7028069849520908904967332825859590, 7028069849521038781422055047786603⟩ := by
  decide +kernel
theorem wk_7 : walkK 1000 7000 ⟨8853665428037345102665998617383, 8853665428037486731315200427517, 7028069849520908904967332825859590, 7028069849521038781422055047786603⟩ = some ⟨8987196820661867725812342236424, 8987196820662009354461544059558, 7987287840744381140151313808315402, 7987287840744526241685825225541043⟩ := by
  decide +kernel
theorem wk_8 : walkK 1000 8000 ⟨8987196820661867725812342236424, 8987196820662009354461544059558, 7987287840744381140151313808315402, 7987287840744526241685825225541043⟩ = some ⟨9104979856318251180351136343753, 9104979856318392809000338179887, 8983205595785325312195521769869841, 8983205595785486003775956865421645⟩ := by
  decide +kernel
theorem wk_9 : walkK 1000 9000 ⟨9104979856318251180351136343753, 9104979856318392809000338179887, 8983205595785325312195521769869841, 8983205595785486003775956865421645⟩ = some ⟨9210340371976077481578637322766, 9210340371976219110227839171900, 10013396693262983521053440538486993, 10013396693263160145856910841316409⟩ := by
  decide +kernel
end PsiFinite.SmallWalkData
end

section
namespace PsiFinite
open Real
open PsiFinite.SmallWalkData
theorem GapsOK.trans {a b c : ℕ} (h1 : GapsOK a b) (h2 : GapsOK b c) : GapsOK a c := by
  intro m hm1 hm2 hm8 x hx1 hx2
  by_cases h : m < b
  · exact h1 m hm1 h hm8 x hx1 hx2
  · exact h2 m (by omega) hm2 hm8 x hx1 hx2
def wsTenK : WS := ⟨9210340371976077481578637322766, 9210340371976219110227839171900,
  10013396693262983521053440538486993, 10013396693263160145856910841316409⟩
theorem small_walk : WInv 10000 wsTenK ∧ GapsOK 1 10000 := by
  have c0 := walkK_sound _ _ _ _ (by norm_num) (by norm_num) winv_one wk_0
  have c1 := walkK_sound _ _ _ _ (by norm_num) (by norm_num) c0.1 wk_1
  have c2 := walkK_sound _ _ _ _ (by norm_num) (by norm_num) c1.1 wk_2
  have c3 := walkK_sound _ _ _ _ (by norm_num) (by norm_num) c2.1 wk_3
  have c4 := walkK_sound _ _ _ _ (by norm_num) (by norm_num) c3.1 wk_4
  have c5 := walkK_sound _ _ _ _ (by norm_num) (by norm_num) c4.1 wk_5
  have c6 := walkK_sound _ _ _ _ (by norm_num) (by norm_num) c5.1 wk_6
  have c7 := walkK_sound _ _ _ _ (by norm_num) (by norm_num) c6.1 wk_7
  have c8 := walkK_sound _ _ _ _ (by norm_num) (by norm_num) c7.1 wk_8
  have c9 := walkK_sound _ _ _ _ (by norm_num) (by norm_num) c8.1 wk_9
  exact ⟨c9.1, c0.2.trans (c1.2.trans (c2.2.trans (c3.2.trans (c4.2.trans (c5.2.trans
    (c6.2.trans (c7.2.trans (c8.2.trans c9.2))))))))⟩
theorem gap_bound {x : ℝ} (h8 : 8 ≤ x) (h2 : x < 10000) :
    |Chebyshev.psi x - x| ≤ ((kNum ⌊x⌋₊ : ℝ) / kDen ⌊x⌋₊) * Real.sqrt x := by
  have hx0 : 0 ≤ x := by linarith
  have hm8 : 8 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast h8)
  have hm : ⌊x⌋₊ < 10000 := (Nat.floor_lt hx0).mpr (by exact_mod_cast h2)
  exact small_walk.2 ⌊x⌋₊ (by omega) hm hm8 x (Nat.floor_le hx0) (Nat.lt_floor_add_one x)
theorem small_four_fifths {x : ℝ} (h1 : 1500 ≤ x) (h2 : x < 10000) :
    |Chebyshev.psi x - x| ≤ (4 / 5 : ℝ) * Real.sqrt x := by
  have h := gap_bound (by linarith) h2
  have hm : 1500 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast h1)
  have hk : ((kNum ⌊x⌋₊ : ℝ) / kDen ⌊x⌋₊) = 4 / 5 := by
    unfold kNum kDen; rw [if_neg (by omega), if_neg (by omega)]; norm_num
  rwa [hk] at h
end PsiFinite
end

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R2_H1_R1_H2_R1.H1 := by
  constructor
  · obtain ⟨⟨l1,l2,p1,p2⟩, -⟩ := PsiFinite.small_walk
    exact ⟨p1,p2,l1,l2⟩
  · intro x low high
    exact PsiFinite.small_four_fifths low high
