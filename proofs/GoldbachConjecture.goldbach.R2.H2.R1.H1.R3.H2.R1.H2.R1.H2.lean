import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H2_R1
import Mathlib

/-! El Marraki's bound from the local Mertens estimate.
Adapted from RSBounds by Harald Andrés Helfgott and Claude, Apache-2.0,
Gerald1/RSBounds at 82d7a55f02e52cd071cd8ed800cc889a23ad3e61. -/

section
namespace TernaryGoldbach.RSBounds.Moebius003
open ArithmeticFunction Finset Real
open scoped ArithmeticFunction.Moebius
noncomputable def M (x : ℕ) : ℝ := ∑ n ∈ Icc 1 x, (μ n : ℝ)
noncomputable def N (x : ℕ) : ℝ := ∑ n ∈ Icc 1 x, (μ n : ℝ) * Real.log n
noncomputable def msum (x : ℕ) : ℝ := ∑ n ∈ Icc 1 x, (μ n : ℝ) / n
noncomputable def ρ (x : ℕ) : ℝ := ∑ k ∈ Icc 1 x, (Λ k - 1)
noncomputable def Q (x : ℕ) : ℝ := ∑ n ∈ Icc 1 x, (μ n : ℝ) ^ 2
noncomputable def Q1 (x : ℕ) : ℝ := ∑ n ∈ Icc 1 x, (μ n : ℝ) ^ 2 / n
noncomputable def κ : ℝ := 6 / π ^ 2
noncomputable def S (x : ℕ) : ℝ := ∑ t ∈ Ico 1 x, |M t| * Real.log (1 + 1 / (t : ℝ))
noncomputable def Iint (a b : ℕ) : ℝ :=
  ∑ n ∈ Ico a b, |N n| * (1 / Real.log n - 1 / Real.log (n + 1))
def X0 : ℕ := 10 ^ 9
noncomputable def C0 : ℝ := M X0 - N X0 / Real.log X0
theorem M_zero : M 0 = 0 := by simp [M]
theorem N_zero : N 0 = 0 := by simp [N]
theorem msum_zero : msum 0 = 0 := by simp [msum]
theorem ρ_zero : ρ 0 = 0 := by simp [ρ]
theorem Q_zero : Q 0 = 0 := by simp [Q]
theorem Q1_zero : Q1 0 = 0 := by simp [Q1]
theorem S_zero : S 0 = 0 := by simp [S]
theorem M_succ (x : ℕ) : M (x + 1) = M x + μ (x + 1) := by
  simp [M, sum_Icc_succ_top (by omega : 1 ≤ x + 1)]
theorem N_succ (x : ℕ) : N (x + 1) = N x + μ (x + 1) * Real.log (x + 1) := by
  simp [N, sum_Icc_succ_top (by omega : 1 ≤ x + 1)]
theorem msum_succ (x : ℕ) : msum (x + 1) = msum x + μ (x + 1) / (x + 1) := by
  simp [msum, sum_Icc_succ_top (by omega : 1 ≤ x + 1)]
theorem ρ_succ (x : ℕ) : ρ (x + 1) = ρ x + (Λ (x + 1) - 1) := by
  simp [ρ, sum_Icc_succ_top (by omega : 1 ≤ x + 1)]
theorem Q_succ (x : ℕ) : Q (x + 1) = Q x + (μ (x + 1) : ℝ) ^ 2 := by
  simp [Q, sum_Icc_succ_top (by omega : 1 ≤ x + 1)]
theorem Q1_succ (x : ℕ) : Q1 (x + 1) = Q1 x + (μ (x + 1) : ℝ) ^ 2 / (x + 1) := by
  simp [Q1, sum_Icc_succ_top (by omega : 1 ≤ x + 1)]
theorem S_succ {x : ℕ} (hx : 1 ≤ x) :
    S (x + 1) = S x + |M x| * Real.log (1 + 1 / (x : ℝ)) := by
  simp [S, sum_Ico_succ_top hx]
theorem moebius_sq_le_one (n : ℕ) : (μ n : ℝ) ^ 2 ≤ 1 := by
  have h := abs_moebius_le_one (n := n)
  have : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast h
  nlinarith [abs_nonneg (μ n : ℝ), sq_abs (μ n : ℝ)]
theorem abs_moebius_le_one' (n : ℕ) : |(μ n : ℝ)| ≤ 1 := by
  exact_mod_cast abs_moebius_le_one (n := n)
theorem abs_M_le (x : ℕ) : |M x| ≤ x := by
  unfold M
  calc |∑ n ∈ Icc 1 x, (μ n : ℝ)| ≤ ∑ n ∈ Icc 1 x, |(μ n : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Icc 1 x, (1 : ℝ) := sum_le_sum fun n _ => abs_moebius_le_one' n
    _ = x := by simp
theorem ρ_eq_psi (n : ℕ) : ρ n = Chebyshev.psi n - n := by
  induction n with
  | zero => simp [ρ, Chebyshev.psi]
  | succ n ih =>
    rw [ρ_succ, ih]
    have h1 : Chebyshev.psi ((n + 1 : ℕ) : ℝ) = Chebyshev.psi (n : ℝ) + Λ (n + 1) := by
      simp only [Chebyshev.psi, Nat.floor_natCast]
      rw [sum_Ioc_succ_top (by omega)]
    rw [h1]; push_cast; ring
end TernaryGoldbach.RSBounds.Moebius003
end

section
namespace TernaryGoldbach.RSBounds.Moebius003
open Finset
theorem sum_mul_eq_abel (f g : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Icc 1 K, f k * g k =
      (∑ k ∈ Icc 1 K, f k) * g K - ∑ i ∈ Ico 1 K, (∑ k ∈ Icc 1 i, f k) * (g (i + 1) - g i) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), ih]
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp
    · rw [sum_Ico_succ_top hK]
      ring
theorem sum_mul_sub_eq (f g : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Icc 1 K, f k * (g (K + 1) - g k) =
      ∑ i ∈ Icc 1 K, (∑ k ∈ Icc 1 i, f k) * (g (i + 1) - g i) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), ← ih, sum_Icc_succ_top (by omega)]
    have : ∑ k ∈ Icc 1 K, f k * (g (K + 1 + 1) - g k) =
        ∑ k ∈ Icc 1 K, f k * (g (K + 1) - g k) + (∑ k ∈ Icc 1 K, f k) * (g (K + 1 + 1) - g (K + 1)) := by
      rw [sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [this]; ring
theorem sum_Icc_sub_telescope (g : ℕ → ℝ) (K : ℕ) :
    ∑ i ∈ Icc 1 K, (g (i + 1) - g i) = g (K + 1) - g 1 := by
  induction K with
  | zero => simp
  | succ K ih => rw [sum_Icc_succ_top (by omega), ih]; ring
theorem sum_Ico_sub_telescope (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Ico a b, (g (i + 1) - g i) = g b - g a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih => rw [sum_Ico_succ_top hab, ih]; ring
theorem Icc_one_eq_Ioc_zero (x : ℕ) : Icc 1 x = Ioc 0 x := by
  ext n; simp only [mem_Icc, mem_Ioc]; omega
theorem abel_compare (f f' g : ℕ → ℝ) (K : ℕ)
    (hF : ∀ i, 1 ≤ i → i ≤ K → ∑ k ∈ Icc 1 i, f k ≤ ∑ k ∈ Icc 1 i, f' k)
    (hg : ∀ i, 1 ≤ i → i < K → g (i + 1) ≤ g i) (hgK : 0 ≤ g K) :
    ∑ k ∈ Icc 1 K, f k * g k ≤ ∑ k ∈ Icc 1 K, f' k * g k := by
  rw [sum_mul_eq_abel f g K, sum_mul_eq_abel f' g K]
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  have h1 : (∑ k ∈ Icc 1 K, f k) * g K ≤ (∑ k ∈ Icc 1 K, f' k) * g K :=
    mul_le_mul_of_nonneg_right (hF K hK le_rfl) hgK
  have h2 : ∑ i ∈ Ico 1 K, (∑ k ∈ Icc 1 i, f' k) * (g (i + 1) - g i) ≤
      ∑ i ∈ Ico 1 K, (∑ k ∈ Icc 1 i, f k) * (g (i + 1) - g i) := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := mem_Ico.1 hi
    have := hF i hi1 hi2.le
    have := hg i hi1 hi2
    nlinarith
  linarith
end TernaryGoldbach.RSBounds.Moebius003
end

section
namespace TernaryGoldbach.RSBounds.Moebius003
open ArithmeticFunction Finset Real
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
theorem vonMangoldt_mul_moebius_apply (n : ℕ) :
    ((Λ : ArithmeticFunction ℝ) * (μ : ArithmeticFunction ℝ)) n = -((μ n : ℝ) * Real.log n) := by
  have h1 : (pmul (μ : ArithmeticFunction ℝ) log) * (ζ : ArithmeticFunction ℝ) = -Λ := by
    ext k
    rw [coe_mul_zeta_apply]
    simp only [pmul_apply, intCoe_apply, log_apply, ArithmeticFunction.neg_apply]
    exact sum_moebius_mul_log_eq
  have h2 : pmul (μ : ArithmeticFunction ℝ) log = -(Λ * (μ : ArithmeticFunction ℝ)) := by
    have := congrArg (· * (μ : ArithmeticFunction ℝ)) h1
    simpa only [mul_assoc, coe_zeta_mul_coe_moebius, mul_one, neg_mul] using this
  have := congrArg (fun f : ArithmeticFunction ℝ => f n) h2
  simp only [pmul_apply, intCoe_apply, log_apply, ArithmeticFunction.neg_apply] at this
  linarith
theorem sum_M_div (x : ℕ) (hx : 1 ≤ x) : ∑ k ∈ Icc 1 x, M (x / k) = 1 := by
  have h := sum_Ioc_mul_eq_sum_sum (ζ : ArithmeticFunction ℝ) (μ : ArithmeticFunction ℝ) x
  rw [coe_zeta_mul_coe_moebius] at h
  have hl : ∑ n ∈ Ioc 0 x, (1 : ArithmeticFunction ℝ) n = 1 := by
    rw [sum_eq_single 1]
    · simp
    · intro b _ hb; simp [one_apply_ne hb]
    · intro h1; simp at h1; omega
  rw [hl] at h
  rw [Icc_one_eq_Ioc_zero, h]
  refine sum_congr rfl fun k hk => ?_
  simp only [mem_Ioc] at hk
  rw [natCoe_apply, zeta_apply, ite_eq_right_iff.mpr (fun h => absurd h (by omega)), M, Icc_one_eq_Ioc_zero]
  simp
theorem N_eq_neg_sum (x : ℕ) : N x = -∑ k ∈ Icc 1 x, Λ k * M (x / k) := by
  have h := sum_Ioc_mul_eq_sum_sum (Λ : ArithmeticFunction ℝ) (μ : ArithmeticFunction ℝ) x
  simp only [vonMangoldt_mul_moebius_apply, sum_neg_distrib] at h
  simp only [N, Icc_one_eq_Ioc_zero]
  have : ∑ n ∈ Ioc 0 x, (μ n : ℝ) * Real.log n = -∑ n ∈ Ioc 0 x, Λ n * ∑ m ∈ Ioc 0 (x / n), ((μ : ArithmeticFunction ℝ) m) := by
    linarith
  rw [this]
  congr 1
theorem N_add_one_eq (x : ℕ) (hx : 1 ≤ x) :
    N x + 1 = -∑ k ∈ Icc 1 x, (Λ k - 1) * M (x / k) := by
  have h1 := sum_M_div x hx
  rw [N_eq_neg_sum]
  simp only [sub_mul, one_mul, sum_sub_distrib]
  linarith
theorem sum_Ioc_swap (x y : ℕ) (hy : 1 ≤ y) (f g : ℕ → ℝ) :
    ∑ k ∈ Ioc y x, f k * ∑ m ∈ Icc 1 (x / k), g m =
      ∑ m ∈ Icc 1 (x / y), g m * ∑ k ∈ Ioc y (x / m), f k := by
  simp only [mul_sum]
  rw [sum_comm' (t' := Icc 1 (x / y)) (s' := fun m => Ioc y (x / m))]
  · exact sum_congr rfl fun m _ => sum_congr rfl fun k _ => by ring
  · intro k m
    simp only [mem_Ioc, mem_Icc]
    constructor
    · rintro ⟨⟨hk1, hk2⟩, hm1, hm2⟩
      have hkpos : 0 < k := by omega
      have h1 : m * k ≤ x := (Nat.le_div_iff_mul_le hkpos).1 hm2
      refine ⟨⟨hk1, ?_⟩, hm1, ?_⟩
      · exact (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
      · exact (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
    · rintro ⟨⟨hk1, hk2⟩, hm1, hm2⟩
      have h1 : k * m ≤ x := (Nat.le_div_iff_mul_le (by omega)).1 hk2
      refine ⟨⟨hk1, ?_⟩, hm1, ?_⟩
      · nlinarith
      · exact (Nat.le_div_iff_mul_le (by omega)).2 (by nlinarith)
theorem schoenfeld_identity {x y : ℕ} (hy : 1 ≤ y) (hyx : y ≤ x) :
    N x + 1 = M x - ∑ k ∈ Icc 2 y, (Λ k - 1) * M (x / k)
      - ∑ j ∈ Icc 1 (x / y), (μ j : ℝ) * ρ (x / j) + ρ y * M (x / y) := by
  rw [N_add_one_eq x (by omega)]
  have hsplit : ∑ k ∈ Icc 1 x, (Λ k - 1) * M (x / k) =
      ∑ k ∈ Icc 1 y, (Λ k - 1) * M (x / k) + ∑ k ∈ Ioc y x, (Λ k - 1) * M (x / k) := by
    rw [Icc_one_eq_Ioc_zero, Icc_one_eq_Ioc_zero, sum_Ioc_consecutive _ (by omega) hyx]
  have hone : ∑ k ∈ Icc 1 y, (Λ k - 1) * M (x / k) =
      -M x + ∑ k ∈ Icc 2 y, (Λ k - 1) * M (x / k) := by
    rw [← insert_Icc_add_one_left_eq_Icc (by omega : 1 ≤ y), sum_insert (by simp)]
    simp [M]
  have hswap : ∑ k ∈ Ioc y x, (Λ k - 1) * M (x / k) =
      ∑ j ∈ Icc 1 (x / y), (μ j : ℝ) * (ρ (x / j) - ρ y) := by
    have := sum_Ioc_swap x y hy (fun k => Λ k - 1) (fun m => (μ m : ℝ))
    rw [show (∑ k ∈ Ioc y x, (Λ k - 1) * M (x / k)) =
      ∑ k ∈ Ioc y x, (Λ k - 1) * ∑ m ∈ Icc 1 (x / k), (μ m : ℝ) from rfl, this]
    refine sum_congr rfl fun j hj => ?_
    simp only [mem_Icc] at hj
    congr 1
    have hyj : y ≤ x / j := (Nat.le_div_iff_mul_le (by omega)).2
      (by have := (Nat.le_div_iff_mul_le (by omega)).1 hj.2; linarith [mul_comm j y])
    have hc := sum_Ioc_consecutive (fun k => Λ k - 1) (Nat.zero_le y) hyj
    simp only [ρ, Icc_one_eq_Ioc_zero]
    linarith
  rw [hsplit, hone, hswap]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  rw [show ∑ j ∈ Icc 1 (x / y), (μ j : ℝ) = M (x / y) from rfl]
  ring
end TernaryGoldbach.RSBounds.Moebius003
end

section
namespace TernaryGoldbach.RSBounds.Moebius003
open ArithmeticFunction Finset Real
open scoped ArithmeticFunction.Moebius
theorem log_nat_pos {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log n :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < n))
theorem M_eq_of_N {X x : ℕ} (hX : 2 ≤ X) (hx : X ≤ x) :
    M x = (M X - N X / Real.log X) + N x / Real.log x +
      ∑ n ∈ Ico X x, N n * (1 / Real.log n - 1 / Real.log (n + 1)) := by
  induction x, hx using Nat.le_induction with
  | base => simp
  | succ x hx ih =>
    rw [sum_Ico_succ_top hx, M_succ, N_succ, ih]
    have h1 : 0 < Real.log ((x : ℝ) + 1) := by
      have := log_nat_pos (n := x + 1) (by omega); push_cast at this; exact this
    have h2 : 0 < Real.log (x : ℝ) := log_nat_pos (by omega)
    push_cast
    field_simp
    ring
theorem M_mul_log_sub_N (x : ℕ) :
    M x * Real.log x - N x = ∑ n ∈ Ico 1 x, M n * (Real.log (n + 1) - Real.log n) := by
  induction x with
  | zero => simp [M, N]
  | succ x ih =>
    rw [M_succ, N_succ]
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp [M, N]
    · rw [sum_Ico_succ_top hx, ← ih]; push_cast; ring
theorem M_sub_N_div_log {X : ℕ} (hX : 2 ≤ X) :
    M X - N X / Real.log X =
      (∑ n ∈ Ico 1 X, M n * (Real.log (n + 1) - Real.log n)) / Real.log X := by
  rw [← M_mul_log_sub_N]
  have := log_nat_pos hX
  field_simp
theorem log_succ_sub_log {n : ℕ} (hn : 1 ≤ n) :
    Real.log ((n : ℝ) + 1) - Real.log n = Real.log (1 + 1 / (n : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.log_div (by positivity) hn'.ne']
  congr 1; field_simp
theorem abs_M_sub_N_div_log_le {X : ℕ} (hX : 2 ≤ X) :
    |M X - N X / Real.log X| ≤ S X / Real.log X := by
  rw [M_sub_N_div_log hX, abs_div, abs_of_pos (log_nat_pos hX)]
  gcongr
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (mem_Ico.1 hn).1
  have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  rw [abs_mul, log_succ_sub_log hn1, abs_of_nonneg (Real.log_nonneg (by linarith))]
theorem abs_C0_le : |C0| ≤ S X0 / Real.log X0 :=
  abs_M_sub_N_div_log_le (by norm_num [X0])
theorem inv_log_sub_nonneg {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ 1 / Real.log n - 1 / Real.log (n + 1) := by
  have h1 := log_nat_pos hn
  have h2 : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [sub_nonneg]
  exact one_div_le_one_div_of_le h1 h2
theorem mul_inv_log_sub_le {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * (1 / Real.log n - 1 / Real.log (n + 1)) ≤ 1 / Real.log n ^ 2 := by
  have h1 := log_nat_pos hn
  have hn' : (0 : ℝ) < n := by positivity
  have h2 : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have h3 : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / n := by
    rw [log_succ_sub_log (by omega)]
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (n : ℝ) by positivity)
    linarith
  have h4 : 0 < Real.log ((n : ℝ) + 1) := by linarith
  rw [div_sub_div _ _ h1.ne' h4.ne', one_mul, mul_one, mul_div_assoc']
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (n : ℝ) * (Real.log (↑n + 1) - Real.log ↑n) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h3 hn'.le
    rwa [mul_one_div_cancel hn'.ne'] at this
  nlinarith [mul_le_mul_of_nonneg_left h2 h1.le]
theorem abs_M_le_of_N {x : ℕ} (hx : X0 ≤ x) :
    |M x| ≤ |C0| + |N x| / Real.log x + Iint X0 x := by
  have hX : 2 ≤ X0 := by norm_num [X0]
  rw [M_eq_of_N hX hx]
  have hlog : 0 < Real.log x := log_nat_pos (by omega)
  calc |C0 + N x / Real.log x + ∑ n ∈ Ico X0 x, N n * (1 / Real.log n - 1 / Real.log (n + 1))|
      ≤ |C0| + |N x / Real.log x| +
          |∑ n ∈ Ico X0 x, N n * (1 / Real.log n - 1 / Real.log (n + 1))| := abs_add_three _ _ _
    _ ≤ |C0| + |N x| / Real.log x + Iint X0 x := by
      rw [abs_div, abs_of_pos hlog]
      gcongr
      refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      refine sum_congr rfl fun n hn => ?_
      rw [abs_mul, abs_of_nonneg (inv_log_sub_nonneg (by have := (mem_Ico.1 hn).1; omega))]
theorem Iint_add {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    Iint a c = Iint a b + Iint b c := by
  unfold Iint; rw [sum_Ico_consecutive _ hab hbc]
theorem Iint_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) {ν La : ℝ} (hν : 0 ≤ ν)
    (hLa : 0 < La) (hLa' : La ≤ Real.log a)
    (hN : ∀ n, a ≤ n → n < b → |N n| ≤ ν * n) :
    Iint a b ≤ ν * ((b : ℝ) - a) / La ^ 2 := by
  unfold Iint
  have hcard : ((b : ℝ) - a) = ∑ n ∈ Ico a b, (1 : ℝ) := by
    simp [Nat.cast_sub hab]
  rw [hcard, mul_sum, sum_div]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨h1, h2⟩ := mem_Ico.1 hn
  have hn2 : 2 ≤ n := by omega
  have hd := inv_log_sub_nonneg hn2
  have hlog : La ≤ Real.log n :=
    hLa'.trans (Real.log_le_log (by positivity) (by exact_mod_cast h1))
  calc |N n| * (1 / Real.log n - 1 / Real.log (n + 1))
      ≤ ν * n * (1 / Real.log n - 1 / Real.log (n + 1)) := by gcongr; exact hN n h1 h2
    _ = ν * (n * (1 / Real.log n - 1 / Real.log (n + 1))) := by ring
    _ ≤ ν * (1 / Real.log n ^ 2) := by gcongr; exact mul_inv_log_sub_le hn2
    _ ≤ ν * (1 / La ^ 2) := by gcongr
    _ = ν * 1 / La ^ 2 := by ring
end TernaryGoldbach.RSBounds.Moebius003
end

section
namespace TernaryGoldbach.RSBounds.Moebius003
open ArithmeticFunction Finset Real
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable def φ (u : ℝ) (i : ℕ) : ℝ := Real.log (max (i : ℝ) (min u (i + 1))) - Real.log i
theorem sum_moebius_log_div (x j : ℕ) (hj : 1 ≤ j) :
    ∑ k ∈ Icc 1 (x / j), (μ k : ℝ) * Real.log (((x : ℝ) / j) / k) =
      ∑ i ∈ Icc 1 (x / j), M i * φ ((x : ℝ) / j) i := by
  set u : ℝ := (x : ℝ) / j with hu
  set K := x / j with hK
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hKu : (K : ℝ) ≤ u := by
    rw [hu, le_div_iff₀ hj']; exact_mod_cast Nat.div_mul_le_self x j
  have huK : u < K + 1 := by
    rw [hu, div_lt_iff₀ hj']
    have := Nat.lt_div_mul_add (a := x) hj
    have h2 : x < (K + 1) * j := by rw [hK]; nlinarith [Nat.div_add_mod x j, Nat.mod_lt x hj]
    exact_mod_cast h2
  have key := sum_mul_sub_eq (fun k => (μ k : ℝ)) (fun i => Real.log (min (i : ℝ) u)) K
  have hl : ∀ k ∈ Icc 1 K, (μ k : ℝ) * Real.log (u / k) =
      (μ k : ℝ) * (Real.log (min ((K + 1 : ℕ) : ℝ) u) - Real.log (min (k : ℝ) u)) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
    have hk' : (k : ℝ) ≤ u := (by exact_mod_cast hk2 : (k : ℝ) ≤ K).trans hKu
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    rw [min_eq_left hk', min_eq_right (by push_cast; linarith),
      Real.log_div (by linarith) hkpos.ne']
  have hr : ∀ i ∈ Icc 1 K, M i * φ u i =
      (∑ k ∈ Icc 1 i, (μ k : ℝ)) * (Real.log (min ((i + 1 : ℕ) : ℝ) u) - Real.log (min (i : ℝ) u)) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := mem_Icc.1 hi
    have hi' : (i : ℝ) ≤ u := (by exact_mod_cast hi2 : (i : ℝ) ≤ K).trans hKu
    rw [φ, M, min_eq_left hi', max_eq_right (le_min hi' (by linarith))]
    push_cast
    rw [min_comm]
  rw [sum_congr rfl hl, sum_congr rfl hr, key]
theorem sum_sum_moebius_log (x : ℕ) (hx : 1 ≤ x) :
    ∑ j ∈ Icc 1 x, ∑ k ∈ Icc 1 (x / j), (μ k : ℝ) * Real.log (((x : ℝ) / j) / k) = Real.log x := by
  have hexp : ∀ j ∈ Icc 1 x, ∑ k ∈ Icc 1 (x / j), (μ k : ℝ) * Real.log (((x : ℝ) / j) / k) =
      Real.log x * M (x / j) - Real.log j * M (x / j) - N (x / j) := by
    intro j hj
    have hj1 : 1 ≤ j := (mem_Icc.1 hj).1
    rw [M, N, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (mem_Icc.1 hk).1
    have hjpos : (0 : ℝ) < j := by exact_mod_cast hj1
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hxpos : (0 : ℝ) < x := by exact_mod_cast hx
    rw [Real.log_div (by positivity) hkpos.ne', Real.log_div hxpos.ne' hjpos.ne']
    ring
  rw [sum_congr rfl hexp, sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_M_div x hx, mul_one]
  have h1 := sum_Ioc_mul_eq_sum_sum (log : ArithmeticFunction ℝ) (μ : ArithmeticFunction ℝ) x
  have h2 := sum_Ioc_mul_eq_sum_sum (ζ : ArithmeticFunction ℝ)
    (pmul (μ : ArithmeticFunction ℝ) log) x
  have hz : (ζ : ArithmeticFunction ℝ) * pmul (μ : ArithmeticFunction ℝ) log = -Λ := by
    rw [mul_comm]; ext k
    rw [coe_mul_zeta_apply]
    simp only [pmul_apply, intCoe_apply, log_apply, ArithmeticFunction.neg_apply]
    exact sum_moebius_mul_log_eq
  rw [log_mul_moebius_eq_vonMangoldt] at h1
  rw [hz] at h2
  have e1 : ∑ j ∈ Icc 1 x, Real.log j * M (x / j) = ∑ n ∈ Ioc 0 x, Λ n := by
    rw [h1, Icc_one_eq_Ioc_zero]
    refine sum_congr rfl fun j _ => ?_
    simp [M, Icc_one_eq_Ioc_zero, log_apply, intCoe_apply]
  have e2 : ∑ j ∈ Icc 1 x, N (x / j) = -∑ n ∈ Ioc 0 x, Λ n := by
    have : ∑ n ∈ Ioc 0 x, (-Λ : ArithmeticFunction ℝ) n = -∑ n ∈ Ioc 0 x, Λ n := by
      simp [ArithmeticFunction.neg_apply]
    rw [← this, h2, Icc_one_eq_Ioc_zero]
    refine sum_congr rfl fun j hj => ?_
    have hj1 : 0 < j := (mem_Ioc.1 hj).1
    rw [natCoe_apply, zeta_apply, ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
    simp [N, Icc_one_eq_Ioc_zero, pmul_apply, intCoe_apply, log_apply]
  rw [e1, e2]; ring
theorem φ_nonneg (u : ℝ) (i : ℕ) (hi : 1 ≤ i) : 0 ≤ φ u i := by
  rw [φ, sub_nonneg]
  have : (0 : ℝ) < i := by exact_mod_cast hi
  exact Real.log_le_log this (le_max_left _ _)
theorem φ_eq_zero {u : ℝ} {i : ℕ} (hu : u ≤ i) : φ u i = 0 := by
  rw [φ]
  have : min u ((i : ℝ) + 1) ≤ i := (min_le_left _ _).trans hu
  rw [max_eq_left this, sub_self]
theorem sum_Icc_eq_sum_Ico_add (f : ℕ → ℝ) {x : ℕ} (hx : 1 ≤ x) :
    ∑ i ∈ Icc 1 x, f i = ∑ i ∈ Ico 1 x, f i + f x := by
  rw [← Ico_insert_right hx, sum_insert (by simp), add_comm]
theorem log_eq_sum_M_mul_w (x : ℕ) (hx : 1 ≤ x) :
    Real.log x = ∑ i ∈ Ico 1 x, M i * ∑ j ∈ Icc 1 x, φ ((x : ℝ) / j) i := by
  rw [← sum_sum_moebius_log x hx]
  rw [sum_congr rfl fun j hj => sum_moebius_log_div x j (mem_Icc.1 hj).1]
  have hswap : ∑ j ∈ Icc 1 x, ∑ i ∈ Icc 1 (x / j), M i * φ ((x : ℝ) / j) i =
      ∑ i ∈ Icc 1 x, ∑ j ∈ Icc 1 (x / i), M i * φ ((x : ℝ) / j) i := by
    rw [sum_comm' (t' := Icc 1 x) (s' := fun i => Icc 1 (x / i))]
    intro j i
    simp only [mem_Icc]
    constructor
    · rintro ⟨⟨hj1, hj2⟩, hi1, hi2⟩
      have := (Nat.le_div_iff_mul_le (by omega)).1 hi2
      refine ⟨⟨hj1, (Nat.le_div_iff_mul_le (by omega)).2 (by linarith [mul_comm i j])⟩, hi1, ?_⟩
      nlinarith
    · rintro ⟨⟨hj1, hj2⟩, hi1, hi2⟩
      have := (Nat.le_div_iff_mul_le (by omega)).1 hj2
      refine ⟨⟨hj1, ?_⟩, hi1, (Nat.le_div_iff_mul_le (by omega)).2 (by linarith [mul_comm i j])⟩
      nlinarith
  rw [hswap]
  have hext : ∀ i ∈ Icc 1 x, ∑ j ∈ Icc 1 (x / i), M i * φ ((x : ℝ) / j) i =
      M i * ∑ j ∈ Icc 1 x, φ ((x : ℝ) / j) i := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := mem_Icc.1 hi
    rw [← mul_sum]
    congr 1
    have hsub : Icc 1 (x / i) ⊆ Icc 1 x := Icc_subset_Icc le_rfl (Nat.div_le_self x i)
    rw [← sum_subset hsub]
    intro j hj hjn
    simp only [mem_Icc, not_and, not_le] at hj hjn
    have hlt : x / i < j := hjn hj.1
    apply φ_eq_zero
    have hjpos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    rw [div_le_iff₀ hjpos]
    have : x < j * i := by
      have := (Nat.div_lt_iff_lt_mul (by omega)).1 hlt; linarith
    exact_mod_cast (by nlinarith : x ≤ i * j)
  rw [sum_congr rfl hext]
  rw [sum_Icc_eq_sum_Ico_add (fun i => M i * ∑ j ∈ Icc 1 x, φ ((x : ℝ) / j) i) hx]
  have hlast : ∑ j ∈ Icc 1 x, φ ((x : ℝ) / j) x = 0 := by
    refine sum_eq_zero fun j hj => ?_
    obtain ⟨hj1, _⟩ := mem_Icc.1 hj
    apply φ_eq_zero
    have hjpos : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hx0 : (0 : ℝ) ≤ x := by positivity
    calc (x : ℝ) / j ≤ x / 1 := by gcongr
      _ = x := div_one _
  rw [hlast, mul_zero, add_zero]
theorem mul_msum_eq (x : ℕ) :
    (x : ℝ) * msum x = M x + ∑ i ∈ Ico 1 x, M i * ((x : ℝ) / i - x / (i + 1)) := by
  have key := sum_mul_sub_eq (fun k => (μ k : ℝ)) (fun k => -((x : ℝ) / k)) x
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [msum, M]
  have hl : ∑ k ∈ Icc 1 x, (μ k : ℝ) * (-((x : ℝ) / ((x + 1 : ℕ) : ℝ)) - -((x : ℝ) / k)) =
      x * msum x - ((x : ℝ) / (x + 1)) * M x := by
    rw [msum, M, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    push_cast; ring
  rw [hl, sum_Icc_eq_sum_Ico_add _ hx] at key
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hx
  have : ∀ i ∈ Ico 1 x, (∑ k ∈ Icc 1 i, (μ k : ℝ)) * (-((x : ℝ) / ((i + 1 : ℕ) : ℝ)) - -((x : ℝ) / i)) =
      M i * ((x : ℝ) / i - x / (i + 1)) := by
    intro i _; rw [M]; push_cast; ring
  rw [sum_congr rfl this] at key
  rw [show (∑ k ∈ Icc 1 x, (μ k : ℝ)) = M x from rfl] at key
  have h2 : M x * (-((x : ℝ) / ((x + 1 : ℕ) : ℝ)) - -((x : ℝ) / x)) = M x - (x / (x + 1)) * M x := by
    rw [div_self hxpos.ne']; push_cast; ring
  rw [h2] at key
  linarith
theorem term_bounds {x : ℝ} {i : ℕ} {l : ℕ} (hx : 0 < x) (hi : 1 ≤ i) (hl : 1 ≤ l) :
    0 ≤ x / max (i : ℝ) (min (x / (l + 1)) (i + 1)) - x / max (i : ℝ) (min (x / l) (i + 1))
        - l * (Real.log (max (i : ℝ) (min (x / l) (i + 1))) -
          Real.log (max (i : ℝ) (min (x / (l + 1)) (i + 1)))) ∧
    x / max (i : ℝ) (min (x / (l + 1)) (i + 1)) - x / max (i : ℝ) (min (x / l) (i + 1))
        - l * (Real.log (max (i : ℝ) (min (x / l) (i + 1))) -
          Real.log (max (i : ℝ) (min (x / (l + 1)) (i + 1)))) ≤
      Real.log (max (i : ℝ) (min (x / l) (i + 1))) -
        Real.log (max (i : ℝ) (min (x / (l + 1)) (i + 1))) := by
  set q := max (i : ℝ) (min (x / l) (i + 1)) with hq
  set p := max (i : ℝ) (min (x / (l + 1)) (i + 1)) with hp
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hp1 : (i : ℝ) ≤ p := le_max_left _ _
  have hq1 : (i : ℝ) ≤ q := le_max_left _ _
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hdiv : x / (l + 1) ≤ x / l := div_le_div_of_nonneg_left hx.le (by linarith) (by linarith)
  have hpq : p ≤ q := max_le_max le_rfl (min_le_min hdiv le_rfl)
  rcases hpq.lt_or_eq with hlt | heq
  ·
    have hql : q ≤ x / l := by
      by_contra hcon
      push Not at hcon
      have : q = i := by
        rw [hq]; apply max_eq_left
        by_contra h2; push Not at h2
        have : min (x / l) ((i : ℝ) + 1) ≤ x / l := min_le_left _ _
        have : q = min (x / l) ((i : ℝ) + 1) := max_eq_right h2.le
        linarith
      linarith
    have hpl : x / (l + 1) ≤ p := by
      by_contra hcon
      push Not at hcon
      have h1 : min (x / (l + 1)) ((i : ℝ) + 1) = i + 1 := by
        apply min_eq_right
        by_contra h2; push Not at h2
        have : min (x / (l + 1)) ((i : ℝ) + 1) = x / (l + 1) := min_eq_left h2.le
        have : x / (l + 1) ≤ p := by rw [hp]; exact le_max_of_le_right (le_of_eq this.symm)
        linarith
      have : p = i + 1 := by rw [hp, h1]; exact max_eq_right (by linarith)
      have : q ≤ i + 1 := max_le (by linarith) (min_le_right _ _)
      linarith
    have hlq : (l : ℝ) ≤ x / q := by rw [le_div_iff₀ hq0]; rwa [le_div_iff₀ (by linarith), mul_comm] at hql
    have hpl' : x / p ≤ l + 1 := by rw [div_le_iff₀ hp0]; rwa [div_le_iff₀ (by linarith), mul_comm] at hpl
    have hlog1 : Real.log q - Real.log p ≤ (q - p) / p := by
      rw [← Real.log_div hq0.ne' hp0.ne']
      have := Real.log_le_sub_one_of_pos (div_pos hq0 hp0)
      rw [sub_div, div_self hp0.ne'] at *; linarith
    have hlog2 : (q - p) / q ≤ Real.log q - Real.log p := by
      rw [← Real.log_div hq0.ne' hp0.ne']
      have := Real.one_sub_inv_le_log_of_pos (div_pos hq0 hp0)
      rw [inv_div] at this
      rw [sub_div, div_self hq0.ne']; linarith
    have hxpq : x / p - x / q = (x / q) * ((q - p) / p) := by field_simp
    have hxpq' : x / p - x / q = (x / p) * ((q - p) / q) := by field_simp
    have hqp : 0 ≤ (q - p) / p := div_nonneg (by linarith) hp0.le
    have hqp' : 0 ≤ (q - p) / q := div_nonneg (by linarith) hq0.le
    have hlpos : 0 ≤ Real.log q - Real.log p := le_trans hqp' hlog2
    constructor
    · rw [hxpq]
      have : (l : ℝ) * (Real.log q - Real.log p) ≤ (x / q) * ((q - p) / p) :=
        mul_le_mul hlq hlog1 hlpos (le_trans (by linarith) hlq)
      linarith
    · rw [hxpq']
      have : (x / p) * ((q - p) / q) ≤ ((l : ℝ) + 1) * (Real.log q - Real.log p) :=
        mul_le_mul hpl' hlog2 hqp' (by linarith)
      linarith
  · rw [heq]; simp
theorem weight_bounds (x i : ℕ) (hi : 1 ≤ i) (hix : i < x) :
    0 ≤ ((x : ℝ) / i - x / (i + 1)) - ∑ j ∈ Icc 1 x, φ ((x : ℝ) / j) i ∧
    ((x : ℝ) / i - x / (i + 1)) - ∑ j ∈ Icc 1 x, φ ((x : ℝ) / j) i ≤ Real.log (1 + 1 / (i : ℝ)) := by
  set u : ℕ → ℝ := fun l => max (i : ℝ) (min ((x : ℝ) / l) (i + 1)) with hu
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hu1 : u 1 = i + 1 := by
    simp only [hu, Nat.cast_one, div_one]
    rw [min_eq_right (by exact_mod_cast hix), max_eq_right (by linarith)]
  have hux : u (x + 1) = i := by
    simp only [hu]
    apply max_eq_left
    refine (min_le_left _ _).trans ?_
    rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith
  have hupos : ∀ l, 0 < u l := fun l => by simp only [hu]; exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hw : ∑ j ∈ Icc 1 x, φ ((x : ℝ) / j) i =
      ∑ l ∈ Icc 1 x, (l : ℝ) * (Real.log (u l) - Real.log (u (l + 1))) := by
    have key := sum_mul_sub_eq (fun _ => (1 : ℝ)) (fun l => -Real.log (u l)) x
    simp only [one_mul, sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one] at key
    rw [hux] at key
    have : ∀ j ∈ Icc 1 x, φ ((x : ℝ) / j) i = -Real.log (i : ℝ) - -Real.log (u j) := by
      intro j _; simp only [φ, hu]; ring
    rw [sum_congr rfl this, key]
    refine sum_congr rfl fun l _ => ?_
    ring
  have hd : ((x : ℝ) / i - x / (i + 1)) = ∑ l ∈ Icc 1 x, ((x : ℝ) / u (l + 1) - x / u l) := by
    rw [sum_Icc_sub_telescope (fun l => (x : ℝ) / u l) x, hux, hu1]
  have hlogsum : Real.log (1 + 1 / (i : ℝ)) = ∑ l ∈ Icc 1 x, (Real.log (u l) - Real.log (u (l + 1))) := by
    have := sum_Icc_sub_telescope (fun l => -Real.log (u l)) x
    rw [show ∑ l ∈ Icc 1 x, (Real.log (u l) - Real.log (u (l + 1))) =
      ∑ l ∈ Icc 1 x, (-Real.log (u (l + 1)) - -Real.log (u l)) from sum_congr rfl fun _ _ => by ring,
      this, hux, hu1, ← log_succ_sub_log hi]
    ring
  rw [hw, hd, hlogsum, ← sum_sub_distrib]
  constructor
  · refine sum_nonneg fun l hl => ?_
    have hl1 : 1 ≤ l := (mem_Icc.1 hl).1
    have := (term_bounds (x := (x : ℝ)) (i := i) hxpos hi hl1).1
    simp only [hu]; push_cast at this ⊢; linarith
  · refine sum_le_sum fun l hl => ?_
    have hl1 : 1 ≤ l := (mem_Icc.1 hl).1
    have := (term_bounds (x := (x : ℝ)) (i := i) hxpos hi hl1).2
    simp only [hu]; push_cast at this ⊢; linarith
theorem el_marraki {x : ℕ} (hx : 1 ≤ x) :
    |msum x| ≤ |M x| / x + S x / x + Real.log x / x := by
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hx
  have hid : (x : ℝ) * msum x - M x - Real.log x =
      ∑ i ∈ Ico 1 x, M i * (((x : ℝ) / i - x / (i + 1)) - ∑ j ∈ Icc 1 x, φ ((x : ℝ) / j) i) := by
    rw [mul_msum_eq, log_eq_sum_M_mul_w x hx]
    simp only [mul_sub, sum_sub_distrib]; ring
  have hbound : |(x : ℝ) * msum x - M x - Real.log x| ≤ S x := by
    rw [hid, S]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    obtain ⟨hi1, hi2⟩ := mem_Ico.1 hi
    obtain ⟨h0, h1⟩ := weight_bounds x i hi1 hi2
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
  have : |(x : ℝ) * msum x| ≤ |M x| + S x + Real.log x := by
    have := abs_add_three (x * msum x - M x - Real.log x) (M x) (Real.log x)
    rw [abs_of_nonneg hlog] at this
    calc |(x : ℝ) * msum x| = |((x : ℝ) * msum x - M x - Real.log x) + M x + Real.log x| := by ring_nf
      _ ≤ _ := this
      _ ≤ _ := by linarith
  rw [abs_mul, abs_of_pos hxpos] at this
  rw [← add_div, ← add_div, le_div_iff₀ hxpos]
  linarith
end TernaryGoldbach.RSBounds.Moebius003
end

section
namespace TernaryGoldbach.RSBounds.Moebius003
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega
theorem mu_eval (n : ℕ) (hn : n ≠ 0) :
    μ n = if (Nat.primeFactorsList n).Nodup then (-1) ^ (Nat.primeFactorsList n).length else 0 := by
  split_ifs with h
  · rw [moebius_apply_of_squarefree ((Nat.squarefree_iff_nodup_primeFactorsList hn).2 h),
      cardFactors_apply]
  · exact moebius_eq_zero_of_not_squarefree
      (fun hs => h ((Nat.squarefree_iff_nodup_primeFactorsList hn).1 hs))
theorem mu_1 : μ 1 = 1 := by rw [mu_eval 1 (by norm_num)]; simp
theorem mu_2 : μ 2 = -1 := by rw [mu_eval 2 (by norm_num)]; simp
theorem mu_3 : μ 3 = -1 := by rw [mu_eval 3 (by norm_num)]; simp
theorem mu_4 : μ 4 = 0 := by rw [mu_eval 4 (by norm_num)]; simp
theorem mu_5 : μ 5 = -1 := by rw [mu_eval 5 (by norm_num)]; simp
theorem mu_6 : μ 6 = 1 := by rw [mu_eval 6 (by norm_num)]; simp
theorem mu_7 : μ 7 = -1 := by rw [mu_eval 7 (by norm_num)]; simp
theorem mu_8 : μ 8 = 0 := by rw [mu_eval 8 (by norm_num)]; simp
theorem mu_9 : μ 9 = 0 := by rw [mu_eval 9 (by norm_num)]; simp
theorem mu_10 : μ 10 = 1 := by rw [mu_eval 10 (by norm_num)]; simp
theorem mu_11 : μ 11 = -1 := by rw [mu_eval 11 (by norm_num)]; simp
theorem mu_12 : μ 12 = 0 := by rw [mu_eval 12 (by norm_num)]; simp
theorem mu_13 : μ 13 = -1 := by rw [mu_eval 13 (by norm_num)]; simp
theorem mu_14 : μ 14 = 1 := by rw [mu_eval 14 (by norm_num)]; simp
theorem mu_15 : μ 15 = 1 := by rw [mu_eval 15 (by norm_num)]; simp
theorem mu_16 : μ 16 = 0 := by rw [mu_eval 16 (by norm_num)]; simp
theorem mu_17 : μ 17 = -1 := by rw [mu_eval 17 (by norm_num)]; simp
theorem mu_18 : μ 18 = 0 := by rw [mu_eval 18 (by norm_num)]; simp
theorem mu_19 : μ 19 = -1 := by rw [mu_eval 19 (by norm_num)]; simp
theorem mu_20 : μ 20 = 0 := by rw [mu_eval 20 (by norm_num)]; simp
theorem mu_21 : μ 21 = 1 := by rw [mu_eval 21 (by norm_num)]; simp
theorem mu_22 : μ 22 = 1 := by rw [mu_eval 22 (by norm_num)]; simp
theorem mu_23 : μ 23 = -1 := by rw [mu_eval 23 (by norm_num)]; simp
theorem mu_24 : μ 24 = 0 := by rw [mu_eval 24 (by norm_num)]; simp
theorem mu_25 : μ 25 = 0 := by rw [mu_eval 25 (by norm_num)]; simp
theorem mu_26 : μ 26 = 1 := by rw [mu_eval 26 (by norm_num)]; simp
theorem mu_27 : μ 27 = 0 := by rw [mu_eval 27 (by norm_num)]; simp
theorem mu_28 : μ 28 = 0 := by rw [mu_eval 28 (by norm_num)]; simp
theorem mu_29 : μ 29 = -1 := by rw [mu_eval 29 (by norm_num)]; simp
theorem mu_30 : μ 30 = -1 := by rw [mu_eval 30 (by norm_num)]; simp
theorem mu_31 : μ 31 = -1 := by rw [mu_eval 31 (by norm_num)]; simp
theorem mu_32 : μ 32 = 0 := by rw [mu_eval 32 (by norm_num)]; simp
theorem M_val_0 : M 0 = 0 := M_zero
theorem M_val_1 : M 1 = 1 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, M_succ, M_val_0, show (0 + 1 : ℕ) = 1 from rfl, mu_1]; norm_num
theorem M_val_2 : M 2 = 0 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, M_succ, M_val_1, show (1 + 1 : ℕ) = 2 from rfl, mu_2]; norm_num
theorem M_val_3 : M 3 = -1 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, M_succ, M_val_2, show (2 + 1 : ℕ) = 3 from rfl, mu_3]; norm_num
theorem M_val_4 : M 4 = -1 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, M_succ, M_val_3, show (3 + 1 : ℕ) = 4 from rfl, mu_4]; norm_num
theorem M_val_5 : M 5 = -2 := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, M_succ, M_val_4, show (4 + 1 : ℕ) = 5 from rfl, mu_5]; norm_num
theorem M_val_6 : M 6 = -1 := by
  rw [show (6 : ℕ) = 5 + 1 from rfl, M_succ, M_val_5, show (5 + 1 : ℕ) = 6 from rfl, mu_6]; norm_num
theorem M_val_7 : M 7 = -2 := by
  rw [show (7 : ℕ) = 6 + 1 from rfl, M_succ, M_val_6, show (6 + 1 : ℕ) = 7 from rfl, mu_7]; norm_num
theorem M_val_8 : M 8 = -2 := by
  rw [show (8 : ℕ) = 7 + 1 from rfl, M_succ, M_val_7, show (7 + 1 : ℕ) = 8 from rfl, mu_8]; norm_num
theorem M_val_9 : M 9 = -2 := by
  rw [show (9 : ℕ) = 8 + 1 from rfl, M_succ, M_val_8, show (8 + 1 : ℕ) = 9 from rfl, mu_9]; norm_num
theorem M_val_10 : M 10 = -1 := by
  rw [show (10 : ℕ) = 9 + 1 from rfl, M_succ, M_val_9, show (9 + 1 : ℕ) = 10 from rfl, mu_10]; norm_num
theorem M_val_11 : M 11 = -2 := by
  rw [show (11 : ℕ) = 10 + 1 from rfl, M_succ, M_val_10, show (10 + 1 : ℕ) = 11 from rfl, mu_11]; norm_num
theorem M_val_12 : M 12 = -2 := by
  rw [show (12 : ℕ) = 11 + 1 from rfl, M_succ, M_val_11, show (11 + 1 : ℕ) = 12 from rfl, mu_12]; norm_num
theorem M_val_13 : M 13 = -3 := by
  rw [show (13 : ℕ) = 12 + 1 from rfl, M_succ, M_val_12, show (12 + 1 : ℕ) = 13 from rfl, mu_13]; norm_num
theorem M_val_14 : M 14 = -2 := by
  rw [show (14 : ℕ) = 13 + 1 from rfl, M_succ, M_val_13, show (13 + 1 : ℕ) = 14 from rfl, mu_14]; norm_num
theorem M_val_15 : M 15 = -1 := by
  rw [show (15 : ℕ) = 14 + 1 from rfl, M_succ, M_val_14, show (14 + 1 : ℕ) = 15 from rfl, mu_15]; norm_num
theorem M_val_16 : M 16 = -1 := by
  rw [show (16 : ℕ) = 15 + 1 from rfl, M_succ, M_val_15, show (15 + 1 : ℕ) = 16 from rfl, mu_16]; norm_num
theorem M_val_17 : M 17 = -2 := by
  rw [show (17 : ℕ) = 16 + 1 from rfl, M_succ, M_val_16, show (16 + 1 : ℕ) = 17 from rfl, mu_17]; norm_num
theorem M_val_18 : M 18 = -2 := by
  rw [show (18 : ℕ) = 17 + 1 from rfl, M_succ, M_val_17, show (17 + 1 : ℕ) = 18 from rfl, mu_18]; norm_num
theorem M_val_19 : M 19 = -3 := by
  rw [show (19 : ℕ) = 18 + 1 from rfl, M_succ, M_val_18, show (18 + 1 : ℕ) = 19 from rfl, mu_19]; norm_num
theorem M_val_20 : M 20 = -3 := by
  rw [show (20 : ℕ) = 19 + 1 from rfl, M_succ, M_val_19, show (19 + 1 : ℕ) = 20 from rfl, mu_20]; norm_num
theorem M_val_21 : M 21 = -2 := by
  rw [show (21 : ℕ) = 20 + 1 from rfl, M_succ, M_val_20, show (20 + 1 : ℕ) = 21 from rfl, mu_21]; norm_num
theorem M_val_22 : M 22 = -1 := by
  rw [show (22 : ℕ) = 21 + 1 from rfl, M_succ, M_val_21, show (21 + 1 : ℕ) = 22 from rfl, mu_22]; norm_num
theorem M_val_23 : M 23 = -2 := by
  rw [show (23 : ℕ) = 22 + 1 from rfl, M_succ, M_val_22, show (22 + 1 : ℕ) = 23 from rfl, mu_23]; norm_num
theorem M_val_24 : M 24 = -2 := by
  rw [show (24 : ℕ) = 23 + 1 from rfl, M_succ, M_val_23, show (23 + 1 : ℕ) = 24 from rfl, mu_24]; norm_num
theorem M_val_25 : M 25 = -2 := by
  rw [show (25 : ℕ) = 24 + 1 from rfl, M_succ, M_val_24, show (24 + 1 : ℕ) = 25 from rfl, mu_25]; norm_num
theorem M_val_26 : M 26 = -1 := by
  rw [show (26 : ℕ) = 25 + 1 from rfl, M_succ, M_val_25, show (25 + 1 : ℕ) = 26 from rfl, mu_26]; norm_num
theorem M_val_27 : M 27 = -1 := by
  rw [show (27 : ℕ) = 26 + 1 from rfl, M_succ, M_val_26, show (26 + 1 : ℕ) = 27 from rfl, mu_27]; norm_num
theorem M_val_28 : M 28 = -1 := by
  rw [show (28 : ℕ) = 27 + 1 from rfl, M_succ, M_val_27, show (27 + 1 : ℕ) = 28 from rfl, mu_28]; norm_num
theorem M_val_29 : M 29 = -2 := by
  rw [show (29 : ℕ) = 28 + 1 from rfl, M_succ, M_val_28, show (28 + 1 : ℕ) = 29 from rfl, mu_29]; norm_num
theorem M_val_30 : M 30 = -3 := by
  rw [show (30 : ℕ) = 29 + 1 from rfl, M_succ, M_val_29, show (29 + 1 : ℕ) = 30 from rfl, mu_30]; norm_num
theorem M_val_31 : M 31 = -4 := by
  rw [show (31 : ℕ) = 30 + 1 from rfl, M_succ, M_val_30, show (30 + 1 : ℕ) = 31 from rfl, mu_31]; norm_num
theorem M_val_32 : M 32 = -4 := by
  rw [show (32 : ℕ) = 31 + 1 from rfl, M_succ, M_val_31, show (31 + 1 : ℕ) = 32 from rfl, mu_32]; norm_num
end TernaryGoldbach.RSBounds.Moebius003
end

section
namespace GoldbachPrefixMertens
open TernaryGoldbach.RSBounds.Moebius003 Finset Real ArithmeticFunction
open scoped ArithmeticFunction.Moebius
def Prefix (limit : ℕ) : Prop :=
  ∀ j : ℕ, 33 ≤ j → j ≤ limit →
    10^6 * (∑ k ∈ Icc 1 j, moebius k)^2 ≤ 326041 * (j : ℤ)
noncomputable def cM : ℝ := 0.571
theorem log_one_add_inv_le (t : ℕ) (ht : 1 ≤ t) : Real.log (1 + 1 / (t : ℝ)) ≤ 1 / t := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (t : ℝ) by positivity)
  linarith
theorem S33_le : S 33 ≤ 5.33 := by
  have h1 : S 33 ≤ ∑ t ∈ Ico 1 33, |M t| * (1 / (t : ℝ)) := by
    refine sum_le_sum fun t ht => ?_
    exact mul_le_mul_of_nonneg_left (log_one_add_inv_le t (mem_Ico.1 ht).1) (abs_nonneg _)
  refine h1.trans (le_of_eq_of_le ?_ (show (384190016043739 / 72201776446800 : ℝ) ≤ 5.33 by norm_num))
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, Nat.cast_ofNat, M_val_1, M_val_2, M_val_3, M_val_4, M_val_5, M_val_6, M_val_7, M_val_8, M_val_9, M_val_10, M_val_11, M_val_12, M_val_13, M_val_14, M_val_15, M_val_16, M_val_17, M_val_18, M_val_19, M_val_20, M_val_21, M_val_22, M_val_23, M_val_24, M_val_25, M_val_26, M_val_27, M_val_28, M_val_29, M_val_30, M_val_31, M_val_32]
  norm_num
theorem inv_sqrt_le_two_mul_sub {k : ℕ} (hk : 1 ≤ k) :
    1 / Real.sqrt (k + 1 : ℕ) ≤ 2 * (Real.sqrt (k + 1 : ℕ) - Real.sqrt k) := by
  have h1 : 0 < Real.sqrt (k + 1 : ℕ) := Real.sqrt_pos.2 (by positivity)
  have h2 : Real.sqrt k ≤ Real.sqrt (k + 1 : ℕ) := Real.sqrt_le_sqrt (by push_cast; linarith)
  have h3 : Real.sqrt (k + 1 : ℕ) ^ 2 - Real.sqrt k ^ 2 = 1 := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; push_cast; ring
  rw [div_le_iff₀ h1]
  nlinarith [Real.sqrt_nonneg (k : ℝ)]
theorem mertens_bound {limit : ℕ} (cert : Prefix limit) {n : ℕ} (h1 : 33 ≤ n) (h2 : n ≤ limit) :
    |M n| ≤ cM * Real.sqrt n := by
  have hM := cert n h1 h2
  have hcast : M n = ((∑ k ∈ Icc 1 n, μ k : ℤ) : ℝ) := by rw [M]; push_cast; rfl
  have hR : (10 : ℝ) ^ 6 * M n ^ 2 ≤ 326041 * n := by
    rw [hcast]; exact_mod_cast hM
  have hsq : M n ^ 2 ≤ (cM * Real.sqrt n) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; simp only [cM]; nlinarith
  exact abs_le_of_sq_le_sq' hsq (by unfold cM; positivity) |> fun h => abs_le.2 h
theorem sum_bound {limit : ℕ} (cert : Prefix limit) {x : ℕ} (h1 : 33 ≤ x) (h2 : x ≤ limit + 1) :
    S x ≤ S 33 + 2 * cM * (Real.sqrt (x - 1 : ℕ) - Real.sqrt 32) := by
  induction x, h1 using Nat.le_induction with
  | base => norm_num
  | succ x hx ih =>
    rw [S_succ (by omega)]
    have ih' := ih (by omega)
    have hM := mertens_bound cert hx (by omega)
    have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hxpos
    have hl := log_one_add_inv_le x (by omega)
    have hcM : (0 : ℝ) ≤ cM := by unfold cM; norm_num
    have hlog0 : 0 ≤ Real.log (1 + 1 / (x : ℝ)) := by
      have : 0 ≤ 1 / (x : ℝ) := by positivity
      exact Real.log_nonneg (by linarith)
    have hterm : |M x| * Real.log (1 + 1 / (x : ℝ)) ≤ cM * (1 / Real.sqrt x) := by
      have hsq : Real.sqrt (x : ℝ) * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
      have e : (cM * Real.sqrt x) * (1 / (x : ℝ)) = cM * (1 / Real.sqrt x) := by
        have h1 : Real.sqrt (x : ℝ) / x = 1 / Real.sqrt x := by
          rw [div_eq_div_iff hxpos.ne' hsx.ne', one_mul, hsq]
        rw [mul_assoc, mul_one_div, h1]
      calc |M x| * Real.log (1 + 1 / (x : ℝ)) ≤ (cM * Real.sqrt x) * (1 / x) :=
            mul_le_mul hM hl hlog0 (by positivity)
        _ = cM * (1 / Real.sqrt x) := e
    have h3 : 1 / Real.sqrt x ≤ 2 * (Real.sqrt x - Real.sqrt (x - 1 : ℕ)) := by
      have := inv_sqrt_le_two_mul_sub (k := x - 1) (by omega)
      rw [show x - 1 + 1 = x by omega] at this
      exact this
    rw [show x + 1 - 1 = x by omega]
    nlinarith
theorem weighted_bound {limit : ℕ} (cert : Prefix limit) {n : ℕ} (h1 : 33 ≤ n) (h2 : n ≤ limit) :
    |msum n| ≤ 3 * cM / Real.sqrt n + Real.log n / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt n = n := Real.mul_self_sqrt hn.le
  have hEM := el_marraki (x := n) (by omega)
  have hM := mertens_bound cert h1 h2
  have hS := sum_bound cert h1 (by omega)
  have h33 := S33_le
  have hs32 : (5.656 : ℝ) ≤ Real.sqrt 32 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsn1 : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt n := Real.sqrt_le_sqrt (by
    exact_mod_cast Nat.sub_le n 1)
  have hS' : S n ≤ 2 * cM * Real.sqrt n := by unfold cM at *; nlinarith
  have e1 : cM * Real.sqrt n / n = cM / Real.sqrt n := by
    rw [div_eq_div_iff hn.ne' hs.ne', mul_assoc, hsq]
  have e2 : 2 * cM * Real.sqrt n / n = 2 * cM / Real.sqrt n := by
    rw [div_eq_div_iff hn.ne' hs.ne', mul_assoc, hsq]
  calc |msum n| ≤ |M n| / n + S n / n + Real.log n / n := hEM
    _ ≤ cM * Real.sqrt n / n + 2 * cM * Real.sqrt n / n + Real.log n / n := by gcongr
    _ = 3 * cM / Real.sqrt n + Real.log n / n := by rw [e1, e2]; ring
end GoldbachPrefixMertens
theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H2_R1.H2 := by
  intro n lo _ cert
  have h := GoldbachPrefixMertens.weighted_bound (limit := n) cert (by omega) le_rfl
  rw [show 3 * GoldbachPrefixMertens.cM = 1.713 by norm_num [GoldbachPrefixMertens.cM]] at h
  exact h
end
