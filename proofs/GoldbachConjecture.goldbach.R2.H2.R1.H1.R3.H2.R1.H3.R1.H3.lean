import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1
import Mathlib

/-! El Marraki interpolation on Helfgott's large finite cells, from the seed bound at one billion.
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
namespace TernaryGoldbach.RSBounds.Goals
def FiniteRH (A : ℝ) : Prop :=
  ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
    |ρ.im| ≤ A → ρ.re = 1 / 2
theorem FiniteRH.mono {A B : ℝ} (hAB : A ≤ B) (hB : FiniteRH B) : FiniteRH A :=
  fun ρ hz h0 h1 hA => hB ρ hz h0 h1 (hA.trans hAB)
def ZeroFreeRegion1975 : Prop :=
  FiniteRH 1894438.5122 → ∀ s : ℂ, 21 ≤ |s.im| →
    1 - 1 / (9.645908801 * Real.log (|s.im| / 17)) ≤ s.re →
    riemannZeta s ≠ 0
def PsiTable1975 : Prop :=
  FiniteRH 1894438.5122 → ∀ x : ℝ, Real.exp 23 ≤ x →
    |Chebyshev.psi x - x| < 0.00020211 * x
def PsiTable1976 : Prop :=
  FiniteRH 1894438.5122 → ∀ x : ℝ, Real.exp 23 ≤ x →
    |Chebyshev.psi x - x| < 0.00020171 * x
def ThetaLogBound (c x₀ : ℝ) : Prop :=
  FiniteRH 1894438.5122 → ∀ x : ℝ, x₀ ≤ x →
    |Chebyshev.theta x - x| ≤ c * x / Real.log x
noncomputable def mertensE : ℝ :=
  -Real.eulerMascheroniConstant -
    ∑' p : ℕ, if p.Prime then Real.log p / ((p : ℝ) * (p - 1)) else 0
def MertensLower : Prop :=
  ∀ x : ℝ, 1 < x → Real.log x + mertensE - 1 / (2 * Real.log x) <
    ∑ p ∈ (Finset.Icc 0 ⌊x⌋₊).filter Nat.Prime, Real.log p / p
def TotientBound : Prop :=
  ∀ q : ℕ, 3 ≤ q → (q : ℝ) / Nat.totient q <
    Real.exp Real.eulerMascheroniConstant * Real.log (Real.log q) +
      2.50637 / Real.log (Real.log q)
end TernaryGoldbach.RSBounds.Goals
end

section
namespace TernaryGoldbach.RSBounds.Goals.Schoenfeld1976
noncomputable def X (x : ℝ) : ℝ := Real.sqrt (Real.log x / 9.645908801)
noncomputable def epsilon0 (x : ℝ) : ℝ :=
  Real.sqrt (8 / (17 * Real.pi)) * Real.sqrt (X x) * Real.exp (-X x)
def PsiTheorem11 : Prop :=
  FiniteRH 1894438.5122 → ∀ x : ℝ, 17 ≤ x →
    |Chebyshev.psi x - x| < x * epsilon0 x
def ThetaTheorem11 : Prop :=
  FiniteRH 1894438.5122 → ∀ x : ℝ, 101 ≤ x →
    |Chebyshev.theta x - x| < x * epsilon0 x
def PsiUpperTheorem11 : Prop :=
  FiniteRH 1894438.5122 → ∀ x : ℝ, 1 ≤ x →
    Chebyshev.theta x - x ≤ Chebyshev.psi x - x ∧
      Chebyshev.psi x - x < x * epsilon0 x
def ThetaLog : Prop :=
  FiniteRH 1894438.5122 → ∀ x : ℝ, 758711 ≤ x →
    |Chebyshev.theta x - x| < 0.0239922 * x / Real.log x
def PsiThetaLog : Prop :=
  FiniteRH 1894438.5122 → ∀ x : ℝ, Real.exp 22 ≤ x →
    |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x ∧
    |Chebyshev.theta x - x| < 0.0077629 * x / Real.log x
end TernaryGoldbach.RSBounds.Goals.Schoenfeld1976
end

section
namespace TernaryGoldbach.RSBounds.Goals.Schoenfeld1976
def PsiCert : Prop :=
  ∀ x : ℝ, 1500 ≤ x → x ≤ 10 ^ 10 → |Chebyshev.psi x - x| ≤ 4 / 5 * Real.sqrt x
def PsiLog : Prop :=
  FiniteRH 1894438.5122 → ∀ x : ℝ, 161971 ≤ x →
    |Chebyshev.psi x - x| < 0.0220646 * x / Real.log x
def PsiLogLower : Prop :=
  FiniteRH 1894438.5122 → ∀ x : ℝ, 89909 ≤ x →
    -(0.0220646 * x / Real.log x) < Chebyshev.psi x - x
def ThetaLogUpper : Prop :=
  FiniteRH 1894438.5122 → ∀ x : ℝ, 1 < x →
    Chebyshev.theta x - x < 0.0201384 * x / Real.log x
end TernaryGoldbach.RSBounds.Goals.Schoenfeld1976
end

section
namespace TernaryGoldbach.RSBounds.MoebiusInputs
def MertensSqrt : Prop :=
  ∀ n : ℕ, 33 ≤ n → n ≤ 10 ^ 9 →
    10 ^ 6 * (∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.moebius k) ^ 2 ≤ 326041 * (n : ℤ)
def SmallMoebiusSum : Prop :=
  ∀ n : ℕ, 11815 ≤ n → n ≤ 6 * 10 ^ 5 →
    |∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ) / k| * Real.log ((n : ℝ) + 1) ≤ 0.03
end TernaryGoldbach.RSBounds.MoebiusInputs
end

section
open scoped ArithmeticFunction.vonMangoldt
namespace TernaryGoldbach.RSBounds.LambdaInputs
def WeightSumBound : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 2 ^ 20 → ∑ k ∈ Finset.Icc 2 n, |Λ k - 1| ≤ 2 * ((n : ℝ) - 1)
noncomputable def G (N : ℕ) : ℝ := ∑ k ∈ Finset.Icc 2 N, |Λ k - 1| / k
noncomputable def H (N : ℕ) : ℝ := ∑ k ∈ Finset.Icc 2 N, |Λ k - 1| / Real.sqrt k
structure GHRow where
  N : ℕ
  gLo : ℕ
  gHi : ℕ
  hLo : ℕ
  hHi : ℕ
def ghTable : List GHRow := [
  ⟨2, 153425, 153428, 216976, 216979⟩,
  ⟨4, 263009, 263012, 427336, 427339⟩,
  ⟨8, 725050, 725053, 1574143, 1574146⟩,
  ⟨16, 1324076, 1324079, 3669610, 3669613⟩,
  ⟨32, 2172669, 2172672, 7739983, 7739986⟩,
  ⟨64, 3118778, 3118781, 14188447, 14188450⟩,
  ⟨128, 4149121, 4149124, 24045638, 24045641⟩,
  ⟨256, 5238840, 5238843, 38780708, 38780711⟩,
  ⟨512, 6389670, 6389673, 60808676, 60808679⟩,
  ⟨1000, 7507601, 7507604, 90909167, 90909170⟩,
  ⟨1024, 7550021, 7550024, 92259731, 92259734⟩,
  ⟨1333, 8007966, 8007969, 107938956, 107938959⟩,
  ⟨1778, 8497603, 8497606, 127197814, 127197817⟩,
  ⟨2048, 8738324, 8738327, 137718575, 137718578⟩,
  ⟨2371, 8993873, 8993876, 149720420, 149720423⟩,
  ⟨3162, 9487995, 9487998, 175568650, 175568653⟩,
  ⟨4096, 9950515, 9950518, 203325610, 203325613⟩,
  ⟨4216, 9997696, 9997699, 206366300, 206366303⟩,
  ⟨5623, 10504193, 10504196, 241729197, 241729200⟩,
  ⟨7498, 11012091, 11012094, 282656723, 282656726⟩,
  ⟨8192, 11171202, 11171205, 296735705, 296735708⟩,
  ⟨10000, 11528567, 11528570, 330751461, 330751464⟩,
  ⟨13335, 12042119, 12042122, 386007655, 386007658⟩,
  ⟨16384, 12410780, 12410783, 430861784, 430861787⟩,
  ⟨17782, 12555859, 12555862, 449819226, 449819229⟩,
  ⟨23713, 13074384, 13074387, 524199820, 524199823⟩,
  ⟨31622, 13591481, 13591484, 609838851, 609838854⟩,
  ⟨32768, 13656141, 13656144, 621440932, 621440935⟩,
  ⟨42169, 14113583, 14113586, 709686470, 709686473⟩,
  ⟨56234, 14635127, 14635130, 824882839, 824882842⟩,
  ⟨65536, 14912994, 14912997, 893339724, 893339727⟩,
  ⟨74989, 15159062, 15159065, 958503775, 958503778⟩,
  ⟨100000, 15684394, 15684397, 1113239457, 1113239460⟩,
  ⟨131072, 16178630, 16178633, 1280618735, 1280618738⟩,
  ⟨133352, 16210387, 16210390, 1292166914, 1292166917⟩,
  ⟨177827, 16736609, 16736612, 1498830996, 1498830999⟩,
  ⟨237137, 17265676, 17265679, 1738754846, 1738754849⟩,
  ⟨262144, 17449982, 17449985, 1830786392, 1830786395⟩,
  ⟨316227, 17795079, 17795082, 2016018541, 2016018544⟩,
  ⟨421696, 18325924, 18325927, 2337046887, 2337046890⟩,
  ⟨524288, 18728660, 18728663, 2613350870, 2613350873⟩,
  ⟨562341, 18857629, 18857632, 2708387053, 2708387056⟩,
  ⟨749894, 19390128, 19390131, 3137845019, 3137845022⟩,
  ⟨1000000, 19923643, 19923646, 3634705402, 3634705405⟩,
  ⟨1048576, 20011880, 20011883, 3723992674, 3723992677⟩]
def GHBounds : Prop :=
  ∀ r ∈ ghTable, (r.gLo : ℝ) / 10 ^ 6 ≤ G r.N ∧ G r.N ≤ (r.gHi : ℝ) / 10 ^ 6 ∧
    (r.hLo : ℝ) / 10 ^ 6 ≤ H r.N ∧ H r.N ≤ (r.hHi : ℝ) / 10 ^ 6
end TernaryGoldbach.RSBounds.LambdaInputs
end

section
namespace TernaryGoldbach.RSBounds.Moebius003
open Goals
def RamareMoebius : Prop :=
  ∀ x : ℝ, 11815 ≤ x →
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) / n| ≤ 0.03 / Real.log x
def Target : Prop :=
  Schoenfeld1976.PsiThetaLog → Schoenfeld1976.PsiCert →
    MoebiusInputs.MertensSqrt → MoebiusInputs.SmallMoebiusSum →
    LambdaInputs.WeightSumBound → LambdaInputs.GHBounds →
    FiniteRH 1894438.5122 → RamareMoebius
end TernaryGoldbach.RSBounds.Moebius003
end

section
namespace TernaryGoldbach.RSBounds.Moebius003
open Real
structure Inputs : Prop where
  S : ∀ x : ℝ, Real.exp 22 ≤ x → |Chebyshev.psi x - x| < 0.0077629 * x / Real.log x
  P : Goals.Schoenfeld1976.PsiCert
  Mert : MoebiusInputs.MertensSqrt
  small : MoebiusInputs.SmallMoebiusSum
  W : LambdaInputs.WeightSumBound
  GH : LambdaInputs.GHBounds
theorem Inputs.of_target_hyps (hS : Goals.Schoenfeld1976.PsiThetaLog)
    (hP : Goals.Schoenfeld1976.PsiCert) (hM : MoebiusInputs.MertensSqrt)
    (hm : MoebiusInputs.SmallMoebiusSum) (hW : LambdaInputs.WeightSumBound)
    (hGH : LambdaInputs.GHBounds) (hRH : Goals.FiniteRH 1894438.5122) : Inputs :=
  ⟨fun x hx => (hS hRH x hx).1, hP, hM, hm, hW, hGH⟩
end TernaryGoldbach.RSBounds.Moebius003
end

section
namespace TernaryGoldbach.RSBounds.Moebius003
open ArithmeticFunction Finset Real
open scoped ArithmeticFunction.Moebius
theorem hasSum_moebius_div_sq : HasSum (fun d : ℕ => (μ d : ℝ) / (d : ℝ) ^ 2) κ := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have h1 := LSeries_zeta_mul_Lseries_moebius hs
  rw [LSeries_zeta_eq_riemannZeta hs, riemannZeta_two] at h1
  have hL : LSeries (fun n => (μ n : ℂ)) 2 = 6 / (π : ℂ) ^ 2 := by
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp at h1 ⊢
    linear_combination h1
  have hsum := (LSeriesSummable_moebius_iff.mpr hs).LSeriesHasSum
  rw [hL] at hsum
  have hterm : LSeries.term (fun n => (μ n : ℂ)) 2 =
      fun d : ℕ => (((μ d : ℝ) / (d : ℝ) ^ 2 : ℝ) : ℂ) := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn]
      push_cast
      congr 1
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  unfold LSeriesHasSum at hsum
  rw [hterm] at hsum
  have : ((κ : ℝ) : ℂ) = 6 / (π : ℂ) ^ 2 := by rw [κ]; push_cast; rfl
  rw [← this] at hsum
  exact Complex.hasSum_ofReal.mp hsum
theorem summable_moebius_div_sq : Summable (fun d : ℕ => (μ d : ℝ) / (d : ℝ) ^ 2) :=
  hasSum_moebius_div_sq.summable
theorem κ_lo : (0.6079267 : ℝ) ≤ κ := by
  rw [κ, le_div_iff₀ (by positivity)]
  have := Real.pi_lt_d6
  nlinarith [Real.pi_pos, mul_pos (sub_pos.2 this) (by linarith [Real.pi_pos] : 0 < 3.141593 + π)]
theorem κ_hi : κ ≤ (0.6079274 : ℝ) := by
  rw [κ, div_le_iff₀ (by positivity)]
  have := Real.pi_gt_d6
  nlinarith [Real.pi_pos, mul_pos (sub_pos.2 this) (by linarith [Real.pi_pos] : 0 < 3.141592 + π)]
theorem κ_pos : 0 < κ := lt_of_lt_of_le (by norm_num) κ_lo
end TernaryGoldbach.RSBounds.Moebius003
end

section
namespace TernaryGoldbach.RSBounds.Moebius003.LogCert
open Real Finset
def atanhSum (t : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => atanhSum t n + t ^ (2 * n + 1) / (2 * n + 1)
theorem atanhSum_cast (t : ℚ) (n : ℕ) :
    (atanhSum t n : ℝ) = ∑ k ∈ range n, (t : ℝ) ^ (2 * k + 1) / (2 * k + 1) := by
  induction n with
  | zero => simp [atanhSum]
  | succ n ih => rw [atanhSum, sum_range_succ, ← ih]; push_cast; ring
theorem hasSum_atanh {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    HasSum (fun k : ℕ => (2 : ℝ) * (1 / (2 * k + 1)) * t ^ (2 * k + 1))
      (Real.log ((1 + t) / (1 - t))) := by
  have := Real.hasSum_log_sub_log_of_abs_lt_one (x := t) (by rw [abs_of_nonneg h0]; exact h1)
  rwa [← Real.log_div (by linarith) (by linarith)] at this
theorem log_ge_atanhSum {t : ℚ} (h0 : 0 ≤ t) (h1 : t < 1) (n : ℕ) :
    2 * (atanhSum t n : ℝ) ≤ Real.log ((1 + t) / (1 - t)) := by
  have h0' : (0 : ℝ) ≤ t := by exact_mod_cast h0
  have h1' : (t : ℝ) < 1 := by exact_mod_cast h1
  have hs := hasSum_atanh h0' h1'
  have := sum_le_hasSum (range n) (fun i _ => by positivity) hs
  rw [atanhSum_cast, mul_sum]
  refine le_trans (le_of_eq ?_) this
  exact sum_congr rfl fun k _ => by ring
theorem log_le_atanhSum {t : ℚ} (h0 : 0 ≤ t) (h1 : t < 1) (n : ℕ) :
    Real.log ((1 + t) / (1 - t)) ≤
      2 * (atanhSum t n : ℝ) + 2 * (t : ℝ) ^ (2 * n + 1) / ((2 * n + 1) * (1 - (t : ℝ) ^ 2)) := by
  have h0' : (0 : ℝ) ≤ t := by exact_mod_cast h0
  have h1' : (t : ℝ) < 1 := by exact_mod_cast h1
  have hs := hasSum_atanh h0' h1'
  have htail := (hasSum_nat_add_iff' n).2 hs
  have ht2 : (t : ℝ) ^ 2 < 1 := by nlinarith
  have hg := (hasSum_geometric_of_lt_one (by positivity) ht2).mul_left
    (2 * (t : ℝ) ^ (2 * n + 1) / (2 * n + 1))
  have hle := hasSum_le (fun k => ?_) htail hg
  · rw [atanhSum_cast, mul_sum]
    have e1 : ∑ i ∈ range n, (2 : ℝ) * (1 / (2 * (i : ℝ) + 1)) * (t : ℝ) ^ (2 * i + 1) =
        ∑ k ∈ range n, 2 * ((t : ℝ) ^ (2 * k + 1) / (2 * k + 1)) :=
      sum_congr rfl fun k _ => by ring
    rw [e1] at hle
    have e2 : 2 * (t : ℝ) ^ (2 * n + 1) / (2 * n + 1) * (1 - (t : ℝ) ^ 2)⁻¹ =
        2 * (t : ℝ) ^ (2 * n + 1) / ((2 * n + 1) * (1 - (t : ℝ) ^ 2)) := by
      field_simp
    rw [e2] at hle
    linarith
  · show (2 : ℝ) * (1 / (2 * ((k + n : ℕ) : ℝ) + 1)) * (t : ℝ) ^ (2 * (k + n) + 1) ≤ _
    have hk : (2 * ((k + n : ℕ) : ℝ) + 1) ≥ 2 * n + 1 := by push_cast; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]
    rw [show 2 * (k + n) + 1 = (2 * n + 1) + 2 * k by ring, pow_add, pow_mul]
    have hpos : (0 : ℝ) < 2 * n + 1 := by positivity
    have : 1 / (2 * ((k + n : ℕ) : ℝ) + 1) ≤ 1 / (2 * n + 1) :=
      one_div_le_one_div_of_le hpos hk
    calc 2 * (1 / (2 * ((k + n : ℕ) : ℝ) + 1)) * ((t : ℝ) ^ (2 * n + 1) * ((t : ℝ) ^ 2) ^ k)
        ≤ 2 * (1 / (2 * n + 1)) * ((t : ℝ) ^ (2 * n + 1) * ((t : ℝ) ^ 2) ^ k) := by gcongr
      _ = 2 * (t : ℝ) ^ (2 * n + 1) / (2 * n + 1) * ((t : ℝ) ^ 2) ^ k := by ring
def nTerms : ℕ := 14
def tOf (r : ℚ) : ℚ := (r - 1) / (r + 1)
theorem one_add_tOf_div {r : ℚ} (hr : 0 < r) : (1 + (tOf r : ℝ)) / (1 - tOf r) = r := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  simp only [tOf]; push_cast
  field_simp
  ring
theorem tOf_nonneg {r : ℚ} (hr : 1 ≤ r) : 0 ≤ tOf r := by
  unfold tOf; apply div_nonneg <;> linarith
theorem tOf_lt_one {r : ℚ} (hr : 0 < r) : tOf r < 1 := by
  unfold tOf; rw [div_lt_one (by linarith)]; linarith
def logLoR (r : ℚ) : ℚ := 2 * atanhSum (tOf r) nTerms
def logHiR (r : ℚ) : ℚ :=
  2 * atanhSum (tOf r) nTerms + 2 * (tOf r) ^ (2 * nTerms + 1) / ((2 * nTerms + 1) * (1 - (tOf r) ^ 2))
theorem logLoR_le {r : ℚ} (hr : 1 ≤ r) : (logLoR r : ℝ) ≤ Real.log r := by
  have := log_ge_atanhSum (tOf_nonneg hr) (tOf_lt_one (by linarith)) nTerms
  rw [one_add_tOf_div (by linarith)] at this
  simp only [logLoR]; push_cast; exact this
theorem le_logHiR {r : ℚ} (hr : 1 ≤ r) : Real.log r ≤ logHiR r := by
  have := log_le_atanhSum (tOf_nonneg hr) (tOf_lt_one (by linarith)) nTerms
  rw [one_add_tOf_div (by linarith)] at this
  simp only [logHiR]; push_cast; exact this
def log2Lo : ℚ := logLoR 2
def log2Hi : ℚ := logHiR 2
theorem log2Lo_le : (log2Lo : ℝ) ≤ Real.log 2 := by
  have := logLoR_le (r := 2) (by norm_num); simpa [log2Lo] using this
theorem le_log2Hi : Real.log 2 ≤ log2Hi := by
  have := le_logHiR (r := 2) (by norm_num); simpa [log2Hi] using this
def qfloor (q : ℚ) : ℤ := q.num / q.den
def qceil (q : ℚ) : ℤ := -qfloor (-q)
theorem qfloor_eq (q : ℚ) : qfloor q = ⌊q⌋ := (Rat.floor_def' (q := q)).symm
theorem qceil_eq (q : ℚ) : qceil q = ⌈q⌉ := by
  rw [qceil, qfloor_eq, Int.floor_neg, neg_neg]
def prec : ℕ := 2 ^ 40
def expo (q : ℚ) : ℕ := Nat.log2 (qfloor q).toNat
def logLoGe1 (q : ℚ) : ℚ :=
  let e := expo q
  let r := q / 2 ^ e
  let r' : ℚ := max 1 (qfloor (r * prec) / prec)
  e * log2Lo + logLoR r'
def logHiGe1 (q : ℚ) : ℚ :=
  let e := expo q
  let r := q / 2 ^ e
  let r' : ℚ := max 1 (qceil (r * prec) / prec)
  e * log2Hi + logHiR r'
def logLo (q : ℚ) : ℚ := if 1 ≤ q then logLoGe1 q else -logHiGe1 q⁻¹
def logHi (q : ℚ) : ℚ := if 1 ≤ q then logHiGe1 q else -logLoGe1 q⁻¹
theorem two_pow_expo_le {q : ℚ} (hq : 1 ≤ q) : ((2 : ℚ) ^ expo q) ≤ q := by
  unfold expo
  rw [qfloor_eq]
  have hf : 1 ≤ ⌊q⌋ := by rw [Int.le_floor]; exact_mod_cast hq
  have hn : (⌊q⌋).toNat ≠ 0 := by omega
  have h1 : 2 ^ Nat.log2 (⌊q⌋).toNat ≤ (⌊q⌋).toNat := Nat.log2_self_le hn
  have h2 : (((⌊q⌋).toNat : ℤ) : ℚ) ≤ q := by
    rw [Int.toNat_of_nonneg (by omega)]; exact Int.floor_le q
  calc ((2 : ℚ) ^ Nat.log2 (⌊q⌋).toNat) = ((2 ^ Nat.log2 (⌊q⌋).toNat : ℕ) : ℚ) := by push_cast; rfl
    _ ≤ ((⌊q⌋).toNat : ℚ) := by exact_mod_cast h1
    _ = (((⌊q⌋).toNat : ℤ) : ℚ) := by push_cast; rfl
    _ ≤ q := h2
theorem aux_lo {q r' : ℚ} {e : ℕ} (h1 : 1 ≤ r') (h2 : r' * 2 ^ e ≤ q) :
    (((e : ℚ) * log2Lo + logLoR r' : ℚ) : ℝ) ≤ Real.log q := by
  have hr0 : (0 : ℝ) < r' := by exact_mod_cast (by linarith : (0 : ℚ) < r')
  have hle : Real.log ((r' : ℝ) * 2 ^ e) ≤ Real.log q :=
    Real.log_le_log (by positivity) (by exact_mod_cast h2)
  rw [Real.log_mul hr0.ne' (by positivity), Real.log_pow] at hle
  have := logLoR_le h1
  have h3 := log2Lo_le
  push_cast
  have he : (0 : ℝ) ≤ e := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 he]
theorem aux_hi {q r' : ℚ} {e : ℕ} (hq : 0 < q) (h1 : 1 ≤ r') (h2 : q ≤ r' * 2 ^ e) :
    Real.log q ≤ (((e : ℚ) * log2Hi + logHiR r' : ℚ) : ℝ) := by
  have hr0 : (0 : ℝ) < r' := by exact_mod_cast (by linarith : (0 : ℚ) < r')
  have hle : Real.log q ≤ Real.log ((r' : ℝ) * 2 ^ e) :=
    Real.log_le_log (by exact_mod_cast hq) (by exact_mod_cast h2)
  rw [Real.log_mul hr0.ne' (by positivity), Real.log_pow] at hle
  have := le_logHiR h1
  have h3 := le_log2Hi
  push_cast
  have he : (0 : ℝ) ≤ e := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 he]
theorem log_eq_expo {q : ℚ} (hq : 1 ≤ q) :
    Real.log q = expo q * Real.log 2 + Real.log ((q / 2 ^ expo q : ℚ) : ℝ) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast (by linarith : (0 : ℚ) < q)
  push_cast
  rw [Real.log_div hq'.ne' (by positivity), Real.log_pow]; ring
theorem logLoGe1_le {q : ℚ} (hq : 1 ≤ q) : (logLoGe1 q : ℝ) ≤ Real.log q := by
  have hpe := two_pow_expo_le hq
  unfold logLoGe1
  simp only
  apply aux_lo (le_max_left _ _)
  have hp : (0 : ℚ) < 2 ^ expo q := by positivity
  have hr1 : 1 ≤ q / 2 ^ expo q := by rw [le_div_iff₀ hp]; linarith
  have : max 1 ((qfloor (q / 2 ^ expo q * prec) : ℚ) / prec) ≤ q / 2 ^ expo q := by
    apply max_le hr1
    rw [div_le_iff₀ (by norm_num [prec]), qfloor_eq]
    exact Int.floor_le _
  calc max 1 ((qfloor (q / 2 ^ expo q * prec) : ℚ) / prec) * 2 ^ expo q
      ≤ q / 2 ^ expo q * 2 ^ expo q := by gcongr
    _ = q := by field_simp
theorem le_logHiGe1 {q : ℚ} (hq : 1 ≤ q) : Real.log q ≤ logHiGe1 q := by
  unfold logHiGe1
  simp only
  apply aux_hi (by linarith) (le_max_left _ _)
  have hp : (0 : ℚ) < 2 ^ expo q := by positivity
  have : q / 2 ^ expo q ≤ max 1 ((qceil (q / 2 ^ expo q * prec) : ℚ) / prec) := by
    apply le_max_of_le_right
    rw [le_div_iff₀ (by norm_num [prec]), qceil_eq]
    exact Int.le_ceil _
  calc q = q / 2 ^ expo q * 2 ^ expo q := by field_simp
    _ ≤ max 1 ((qceil (q / 2 ^ expo q * prec) : ℚ) / prec) * 2 ^ expo q := by gcongr
theorem logLo_le {q : ℚ} (hq : 0 < q) : (logLo q : ℝ) ≤ Real.log q := by
  unfold logLo
  split_ifs with h
  · exact logLoGe1_le h
  · push Not at h
    have h1 : 1 ≤ q⁻¹ := by rw [le_inv_comm₀ one_pos hq]; simpa using h.le
    have := le_logHiGe1 h1
    push_cast at this ⊢
    rw [Real.log_inv] at this
    linarith
theorem le_logHi {q : ℚ} (hq : 0 < q) : Real.log q ≤ logHi q := by
  unfold logHi
  split_ifs with h
  · exact le_logHiGe1 h
  · push Not at h
    have h1 : 1 ≤ q⁻¹ := by rw [le_inv_comm₀ one_pos hq]; simpa using h.le
    have := logLoGe1_le h1
    push_cast at this ⊢
    rw [Real.log_inv] at this
    linarith
def isqrtAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, g => g
  | f + 1, n, g => if g * g ≤ n then g else isqrtAux f n ((g + n / g) / 2)
def isqrt (n : ℕ) : ℕ := isqrtAux 200 n (2 ^ (Nat.log2 n / 2 + 1))
def sprec : ℕ := 2 ^ 40
def sqrtLo (q : ℚ) : ℚ :=
  let n := (qfloor (q * sprec ^ 2)).toNat
  let s : ℚ := (isqrt n : ℚ) / sprec
  if s * s ≤ q then s else 0
def sqrtHi (q : ℚ) : ℚ :=
  let n := (qfloor (q * sprec ^ 2)).toNat
  let s : ℚ := ((isqrt n + 1 : ℕ) : ℚ) / sprec
  if q ≤ s * s ∧ 0 ≤ s then s else q + 1
theorem sqrtLo_le (q : ℚ) : (sqrtLo q : ℝ) ≤ Real.sqrt q := by
  unfold sqrtLo
  simp only
  split_ifs with h
  · have hs : (0 : ℚ) ≤ (isqrt (qfloor (q * sprec ^ 2)).toNat : ℚ) / sprec := by positivity
    have hq0 : (0 : ℚ) ≤ q := le_trans (mul_self_nonneg _) h
    rw [Real.le_sqrt (by exact_mod_cast hs) (by exact_mod_cast hq0)]
    · exact_mod_cast (by nlinarith : ((isqrt (qfloor (q * sprec ^ 2)).toNat : ℚ) / sprec) ^ 2 ≤ q)
  · simp
theorem le_sqrtHi {q : ℚ} (hq : 0 ≤ q) : Real.sqrt q ≤ sqrtHi q := by
  unfold sqrtHi
  simp only
  split_ifs with h
  · rw [Real.sqrt_le_left (by exact_mod_cast h.2)]
    exact_mod_cast (by nlinarith [h.1] : q ≤ (((isqrt (qfloor (q * sprec ^ 2)).toNat + 1 : ℕ) : ℚ) / sprec) ^ 2)
  · have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
    push_cast
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
end TernaryGoldbach.RSBounds.Moebius003.LogCert
end

section
namespace TernaryGoldbach.RSBounds.Moebius003
open ArithmeticFunction Finset Real
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
theorem dvd_of_sq_dvd_sq_mul {d b a : ℕ} (ha : Squarefree a) (h : d ^ 2 ∣ b ^ 2 * a) : d ∣ b := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp at h; rcases h with h | h
    · simp_all
    · subst h; simp at ha
  have hg : 0 < Nat.gcd d b := Nat.gcd_pos_of_pos_left _ hd
  obtain ⟨d', hd'⟩ := Nat.gcd_dvd_left d b
  obtain ⟨b', hb'⟩ := Nat.gcd_dvd_right d b
  have hcop : Nat.Coprime d' b' := by
    have := Nat.coprime_div_gcd_div_gcd (m := d) (n := b) hg
    have e1 : d / Nat.gcd d b = d' := Nat.div_eq_of_eq_mul_left hg (hd'.trans (mul_comm _ _))
    have e2 : b / Nat.gcd d b = b' := Nat.div_eq_of_eq_mul_left hg (hb'.trans (mul_comm _ _))
    rwa [e1, e2] at this
  generalize hG : Nat.gcd d b = g at hd' hb' hg
  subst hd' hb'
  have h2 : d' ^ 2 ∣ b' ^ 2 * a := by
    rw [mul_pow, mul_pow, mul_assoc] at h
    exact (Nat.mul_dvd_mul_iff_left (by positivity)).1 h
  have h3 : d' ^ 2 ∣ a := (Nat.Coprime.pow 2 2 hcop).dvd_of_dvd_mul_left h2
  have h4 : IsUnit d' := ha d' (by rw [← sq]; exact h3)
  rw [Nat.isUnit_iff] at h4
  rw [h4, mul_one]
  exact Dvd.intro b' rfl
theorem sum_sq_dvd_moebius (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ (Icc 1 n).filter (fun d => d ^ 2 ∣ n), (μ d : ℝ) = (μ n : ℝ) ^ 2 := by
  obtain ⟨a, b, ha, hb, hab, hsq⟩ := Nat.sq_mul_squarefree_of_pos (by omega : 0 < n)
  have hset : (Icc 1 n).filter (fun d => d ^ 2 ∣ n) = b.divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd1, _⟩, hd⟩
      exact ⟨dvd_of_sq_dvd_sq_mul hsq (hab ▸ hd), by omega⟩
    · rintro ⟨hd, _⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hb
      have h1 : d ^ 2 ∣ n := hab ▸ Dvd.dvd.mul_right (pow_dvd_pow_of_dvd hd 2) a
      refine ⟨⟨hdpos, ?_⟩, h1⟩
      calc d ≤ d ^ 2 := by nlinarith
        _ ≤ n := Nat.le_of_dvd (by omega) h1
  rw [hset]
  have hsum : ∑ d ∈ b.divisors, (μ d : ℝ) = if b = 1 then 1 else 0 := by
    have := coe_mul_zeta_apply (f := (μ : ArithmeticFunction ℝ)) (x := b)
    rw [coe_moebius_mul_coe_zeta] at this
    simp only [intCoe_apply] at this
    rw [← this]
    split_ifs with h
    · simp [h]
    · simp [one_apply_ne h]
  rw [hsum]
  by_cases hb1 : b = 1
  · subst hb1
    simp at hab; subst hab
    simp only [↓reduceIte]
    have := moebius_sq_eq_one_of_squarefree hsq
    exact_mod_cast this.symm
  · rw [if_neg hb1]
    have hns : ¬ Squarefree n := by
      intro h
      have := h b (by rw [← hab, ← sq]; exact Dvd.intro a rfl)
      exact hb1 (Nat.isUnit_iff.1 this)
    rw [moebius_eq_zero_of_not_squarefree hns]; simp
theorem Q_eq_sum (x : ℕ) : Q x = ∑ d ∈ Icc 1 x, (μ d : ℝ) * ((x / d ^ 2 : ℕ) : ℝ) := by
  have h1 : Q x = ∑ n ∈ Icc 1 x, ∑ d ∈ (Icc 1 n).filter (fun d => d ^ 2 ∣ n), (μ d : ℝ) := by
    rw [Q]; exact sum_congr rfl fun n hn => (sum_sq_dvd_moebius n (mem_Icc.1 hn).1).symm
  rw [h1]
  rw [sum_comm' (t' := Icc 1 x) (s' := fun d => (Icc 1 x).filter (fun n => d ^ 2 ∣ n))]
  · refine sum_congr rfl fun d hd => ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have : (Icc 1 x).filter (fun n => d ^ 2 ∣ n) = (Ioc 0 x).filter (fun n => d ^ 2 ∣ n) := by
      rw [Icc_one_eq_Ioc_zero]
    rw [this, Nat.Ioc_filter_dvd_card_eq_div]
  · intro n d
    simp only [mem_Icc, mem_filter]
    constructor
    · rintro ⟨⟨hn1, hn2⟩, ⟨hd1, hd2⟩, hdn⟩
      exact ⟨⟨⟨hn1, hn2⟩, hdn⟩, hd1, le_trans hd2 hn2⟩
    · rintro ⟨⟨⟨hn1, hn2⟩, hdn⟩, hd1, hd2⟩
      refine ⟨⟨hn1, hn2⟩, ⟨hd1, ?_⟩, hdn⟩
      calc d ≤ d ^ 2 := by nlinarith
        _ ≤ n := Nat.le_of_dvd (by omega) hdn
theorem sum_inv_sq_le (m K : ℕ) (hm : 1 ≤ m) (hK : 1 ≤ K) :
    ∑ k ∈ range K, 1 / ((m + k : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) ^ 2 + 1 / m - 1 / ((m + K - 1 : ℕ) : ℝ) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ K hK ih =>
    rw [sum_range_succ]
    have h1 : (1 : ℝ) ≤ ((m + K - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + K - 1)
    have e1 : ((m + K : ℕ) : ℝ) = ((m + K - 1 : ℕ) : ℝ) + 1 := by
      rw [show m + K = (m + K - 1) + 1 by omega]; push_cast; ring
    have e2 : ((m + (K + 1) - 1 : ℕ) : ℝ) = ((m + K - 1 : ℕ) : ℝ) + 1 := by
      rw [show m + (K + 1) - 1 = (m + K - 1) + 1 by omega]; push_cast; ring
    rw [e1, e2]
    set t := ((m + K - 1 : ℕ) : ℝ)
    have : 1 / (t + 1) ^ 2 ≤ 1 / t - 1 / (t + 1) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
theorem tsum_tail_le (m : ℕ) (hm : 1 ≤ m) :
    |∑' k : ℕ, (μ (k + m) : ℝ) / ((k + m : ℕ) : ℝ) ^ 2| ≤ 1 / (m : ℝ) ^ 2 + 1 / m := by
  have hs : Summable (fun k : ℕ => (μ (k + m) : ℝ) / ((k + m : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff m).2 summable_moebius_div_sq
  have hsa : Summable (fun k : ℕ => 1 / ((k + m : ℕ) : ℝ) ^ 2) := by
    have := (summable_nat_add_iff m).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    simpa using this
  calc |∑' k : ℕ, (μ (k + m) : ℝ) / ((k + m : ℕ) : ℝ) ^ 2|
      ≤ ∑' k : ℕ, 1 / ((k + m : ℕ) : ℝ) ^ 2 := by
        have h1 := norm_tsum_le_tsum_norm (f := fun k : ℕ => (μ (k + m) : ℝ) / ((k + m : ℕ) : ℝ) ^ 2)
          hs.norm
        simp only [Real.norm_eq_abs] at h1
        refine h1.trans (Summable.tsum_le_tsum (fun k => ?_) hs.abs hsa)
        rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((k + m : ℕ) : ℝ) ^ 2)]
        exact div_le_div_of_nonneg_right (abs_moebius_le_one' _) (by positivity)
    _ ≤ 1 / (m : ℝ) ^ 2 + 1 / m := by
        refine hsa.tsum_le_of_sum_range_le fun K => ?_
        rcases Nat.eq_zero_or_pos K with rfl | hK
        · simp; positivity
        · have := sum_inv_sq_le m K hm hK
          have h0 : (0 : ℝ) ≤ 1 / ((m + K - 1 : ℕ) : ℝ) := by positivity
          calc ∑ i ∈ range K, 1 / ((i + m : ℕ) : ℝ) ^ 2
              = ∑ k ∈ range K, 1 / ((m + k : ℕ) : ℝ) ^ 2 :=
                sum_congr rfl fun k _ => by rw [add_comm]
            _ ≤ _ := this
            _ ≤ _ := by linarith
theorem nat_div_cast_bounds (x n : ℕ) (hn : 0 < n) :
    (x : ℝ) / n - 1 < ((x / n : ℕ) : ℝ) ∧ ((x / n : ℕ) : ℝ) ≤ (x : ℝ) / n := by
  have h1 := Nat.floor_div_eq_div (K := ℝ) x n
  constructor
  · rw [← h1]; have := Nat.lt_floor_add_one ((x : ℝ) / n); linarith
  · exact Nat.cast_div_le
theorem abs_Q_sub_le (x : ℕ) : |Q x - κ * x| ≤ 2 * Real.sqrt x + 1 := by
  set z := Nat.sqrt x with hz
  have hzx : z ≤ x := Nat.sqrt_le_self x
  have hQ : Q x = ∑ d ∈ Icc 1 z, (μ d : ℝ) * ((x / d ^ 2 : ℕ) : ℝ) := by
    rw [Q_eq_sum]
    have hsub : Icc 1 z ⊆ Icc 1 x := Icc_subset_Icc le_rfl hzx
    rw [← sum_subset hsub]
    intro d hd hdn
    simp only [mem_Icc, not_and, not_le] at hd hdn
    have hlt : z < d := hdn hd.1
    have : x < d ^ 2 := by
      exact Nat.sqrt_lt'.1 hlt
    rw [Nat.div_eq_of_lt this]; simp
  have hκ : κ = ∑ d ∈ Icc 1 z, (μ d : ℝ) / (d : ℝ) ^ 2 +
      ∑' k : ℕ, (μ (k + (z + 1)) : ℝ) / ((k + (z + 1) : ℕ) : ℝ) ^ 2 := by
    rw [← hasSum_moebius_div_sq.tsum_eq, ← summable_moebius_div_sq.sum_add_tsum_nat_add (z + 1)]
    congr 1
    have hr : range (z + 1) = insert 0 (Icc 1 z) := by
      ext d; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hr, sum_insert (by simp)]; simp
  have hsx : (z : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast Nat.sqrt_le' x
  have hxz : (x : ℝ) < ((z : ℝ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' x
  have hsxz : Real.sqrt x < (z : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]; exact hxz
  have hdec : Q x - κ * x = ∑ d ∈ Icc 1 z, (μ d : ℝ) * (((x / d ^ 2 : ℕ) : ℝ) - x / (d : ℝ) ^ 2) -
      x * ∑' k : ℕ, (μ (k + (z + 1)) : ℝ) / ((k + (z + 1) : ℕ) : ℝ) ^ 2 := by
    rw [hQ, hκ, add_mul, mul_comm (∑' k : ℕ, _) (x : ℝ)]
    simp only [mul_sub, sum_sub_distrib, sum_mul]
    have : ∀ d ∈ Icc 1 z, (μ d : ℝ) / (d : ℝ) ^ 2 * x = (μ d : ℝ) * ((x : ℝ) / (d : ℝ) ^ 2) :=
      fun d _ => by ring
    rw [sum_congr rfl this]; ring
  have h1 : |∑ d ∈ Icc 1 z, (μ d : ℝ) * (((x / d ^ 2 : ℕ) : ℝ) - x / (d : ℝ) ^ 2)| ≤ z := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ d ∈ Icc 1 z, |(μ d : ℝ) * (((x / d ^ 2 : ℕ) : ℝ) - x / (d : ℝ) ^ 2)| ≤ 1 := by
      intro d hd
      have hd0 : 0 < d ^ 2 := by have := (mem_Icc.1 hd).1; positivity
      obtain ⟨h1, h2⟩ := nat_div_cast_bounds x (d ^ 2) hd0
      push_cast at h1 h2
      rw [abs_mul]
      have : |((x / d ^ 2 : ℕ) : ℝ) - x / (d : ℝ) ^ 2| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      calc |(μ d : ℝ)| * |((x / d ^ 2 : ℕ) : ℝ) - x / (d : ℝ) ^ 2| ≤ 1 * 1 :=
            mul_le_mul (abs_moebius_le_one' d) this (abs_nonneg _) zero_le_one
        _ = 1 := by ring
    refine (sum_le_sum this).trans (le_of_eq ?_)
    simp
  have h2 : |(x : ℝ) * ∑' k : ℕ, (μ (k + (z + 1)) : ℝ) / ((k + (z + 1) : ℕ) : ℝ) ^ 2| ≤
      1 + Real.sqrt x := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ x)]
    have ht := tsum_tail_le (z + 1) (by omega)
    have hz1 : (0 : ℝ) < (z : ℝ) + 1 := by positivity
    push_cast at ht
    calc (x : ℝ) * |∑' k : ℕ, (μ (k + (z + 1)) : ℝ) / ((k + (z + 1) : ℕ) : ℝ) ^ 2|
        ≤ x * (1 / ((z : ℝ) + 1) ^ 2 + 1 / ((z : ℝ) + 1)) := by
          gcongr; push_cast; exact ht
      _ = x / ((z : ℝ) + 1) ^ 2 + x / ((z : ℝ) + 1) := by ring
      _ ≤ 1 + Real.sqrt x := by
          gcongr
          · rw [div_le_one (by positivity)]; exact hxz.le
          · rw [div_le_iff₀ hz1]
            have hsq := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) x)
            nlinarith [Real.sqrt_nonneg (x : ℝ)]
  rw [hdec]
  calc |∑ d ∈ Icc 1 z, (μ d : ℝ) * (((x / d ^ 2 : ℕ) : ℝ) - x / (d : ℝ) ^ 2) -
        x * ∑' k : ℕ, (μ (k + (z + 1)) : ℝ) / ((k + (z + 1) : ℕ) : ℝ) ^ 2|
      ≤ |∑ d ∈ Icc 1 z, (μ d : ℝ) * (((x / d ^ 2 : ℕ) : ℝ) - x / (d : ℝ) ^ 2)| +
        |(x : ℝ) * ∑' k : ℕ, (μ (k + (z + 1)) : ℝ) / ((k + (z + 1) : ℕ) : ℝ) ^ 2| := abs_sub _ _
    _ ≤ z + (1 + Real.sqrt x) := add_le_add h1 h2
    _ ≤ 2 * Real.sqrt x + 1 := by linarith
theorem Q_le (x : ℕ) : Q x ≤ κ * x + 2 * Real.sqrt x + 1 := by
  have := abs_Q_sub_le x; rw [abs_le] at this; linarith
theorem Q_ge (x : ℕ) : κ * x - 2 * Real.sqrt x - 1 ≤ Q x := by
  have := abs_Q_sub_le x; rw [abs_le] at this; linarith
theorem inv_sqrt_le_two_mul_sub {k : ℕ} (hk : 1 ≤ k) :
    1 / Real.sqrt (k + 1 : ℕ) ≤ 2 * (Real.sqrt (k + 1 : ℕ) - Real.sqrt k) := by
  have h1 : 0 < Real.sqrt (k + 1 : ℕ) := Real.sqrt_pos.2 (by positivity)
  have h2 : Real.sqrt k ≤ Real.sqrt (k + 1 : ℕ) := Real.sqrt_le_sqrt (by push_cast; linarith)
  have h3 : Real.sqrt (k + 1 : ℕ) ^ 2 - Real.sqrt k ^ 2 = 1 := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; push_cast; ring
  rw [div_le_iff₀ h1]
  nlinarith [Real.sqrt_nonneg (k : ℝ)]
theorem sum_inv_sqrt_le (J : ℕ) (hJ : 1 ≤ J) :
    ∑ k ∈ Icc 1 J, 1 / Real.sqrt k ≤ 2 * Real.sqrt J - 1 := by
  induction J, hJ using Nat.le_induction with
  | base => simp; norm_num
  | succ J hJ ih =>
    rw [sum_Icc_succ_top (by omega)]
    have := inv_sqrt_le_two_mul_sub hJ
    linarith
theorem one_sub_sqrt_div_le (i : ℕ) (hi : 1 ≤ i) :
    1 - Real.sqrt i / Real.sqrt (i + 1 : ℕ) ≤ 1 / (2 * i + 1) := by
  set a := Real.sqrt i
  set b := Real.sqrt (i + 1 : ℕ)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by push_cast; linarith)
  have ha2 : a ^ 2 = i := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = i + 1 := by rw [Real.sq_sqrt (by positivity)]; push_cast; ring
  have e1 : (2 * (i : ℝ) + 1) = a ^ 2 + b ^ 2 := by rw [ha2, hb2]; ring
  have e2 : b ^ 2 - a ^ 2 = 1 := by rw [ha2, hb2]; ring
  rw [one_sub_div hb.ne', div_le_div_iff₀ hb (by positivity), e1, one_mul]
  nlinarith [mul_nonneg ha (sq_nonneg (b - a))]
theorem two_div_le_log (i : ℕ) (hi : 1 ≤ i) : 2 / (2 * (i : ℝ) + 1) ≤ Real.log (1 + 1 / (i : ℝ)) := by
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  set t : ℝ := 1 / (2 * i + 1)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hs := LogCert.hasSum_atanh ht0 ht1
  have := sum_le_hasSum (range 1) (fun k _ => by positivity) hs
  simp at this
  have e : (1 + t) / (1 - t) = 1 + 1 / (i : ℝ) := by
    simp only [t]; field_simp; ring
  rw [e] at this
  calc 2 / (2 * (i : ℝ) + 1) = 2 * t := by simp only [t]; ring
    _ ≤ _ := by linarith
theorem sum_log_one_add_inv (J : ℕ) :
    ∑ i ∈ Ico 1 J, Real.log (1 + 1 / (i : ℝ)) = Real.log J := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp
  have : ∀ i ∈ Ico 1 J, Real.log (1 + 1 / (i : ℝ)) =
      Real.log (((i + 1 : ℕ) : ℝ)) - Real.log ((i : ℕ) : ℝ) := by
    intro i hi; rw [← log_succ_sub_log (mem_Ico.1 hi).1]; push_cast; ring
  rw [sum_congr rfl this, sum_Ico_sub_telescope (fun i => Real.log ((i : ℕ) : ℝ)) hJ]
  simp
theorem sum_sq_div_sqrt_le (J : ℕ) :
    ∑ j ∈ Icc 1 J, (μ j : ℝ) ^ 2 / Real.sqrt j ≤ κ * (2 * Real.sqrt J - 1) + 4 + Real.log J := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp; linarith [κ_hi]
  set g : ℕ → ℝ := fun j => 1 / Real.sqrt j with hg
  have habel := sum_mul_eq_abel (fun j => (μ j : ℝ) ^ 2) g J
  have hl : ∑ j ∈ Icc 1 J, (μ j : ℝ) ^ 2 / Real.sqrt j = ∑ k ∈ Icc 1 J, (μ k : ℝ) ^ 2 * g k :=
    sum_congr rfl fun k _ => by simp only [hg]; ring
  rw [hl, habel]
  change Q J * g J - ∑ i ∈ Ico 1 J, Q i * (g (i + 1) - g i) ≤ _
  have hgdec : ∀ i : ℕ, 1 ≤ i → 0 ≤ g i - g (i + 1) := by
    intro i hi
    simp only [hg, sub_nonneg]
    apply one_div_le_one_div_of_le (Real.sqrt_pos.2 (by exact_mod_cast hi))
    exact Real.sqrt_le_sqrt (by push_cast; linarith)
  have hgJ : 0 ≤ g J := by simp only [hg]; positivity
  set B : ℕ → ℝ := fun i => κ * i + 2 * Real.sqrt i + 1 with hB
  have step1 : Q J * g J - ∑ i ∈ Ico 1 J, Q i * (g (i + 1) - g i) ≤
      B J * g J + ∑ i ∈ Ico 1 J, B i * (g i - g (i + 1)) := by
    have e : Q J * g J - ∑ i ∈ Ico 1 J, Q i * (g (i + 1) - g i) =
        Q J * g J + ∑ i ∈ Ico 1 J, Q i * (g i - g (i + 1)) := by
      rw [sub_eq_add_neg, ← sum_neg_distrib]; congr 1
      exact sum_congr rfl fun i _ => by ring
    rw [e]
    gcongr with i hi
    · exact Q_le J
    · exact hgdec i (mem_Ico.1 hi).1
    · exact Q_le i
  have hκpart := sum_mul_eq_abel (fun _ => (1 : ℝ)) g J
  simp only [one_mul, sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one]
    at hκpart
  have hsqrt := sum_inv_sqrt_le J hJ
  have hsg : ∑ k ∈ Icc 1 J, g k = ∑ k ∈ Icc 1 J, 1 / Real.sqrt k := rfl
  have herr1 : (2 * Real.sqrt J + 1) * g J ≤ 3 := by
    simp only [hg]
    have h1 : (1 : ℝ) ≤ Real.sqrt J := by rw [Real.one_le_sqrt]; exact_mod_cast hJ
    rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
  have herr2 : ∑ i ∈ Ico 1 J, (2 * Real.sqrt i) * (g i - g (i + 1)) ≤ Real.log J := by
    rw [← sum_log_one_add_inv J]
    refine sum_le_sum fun i hi => ?_
    have hi1 := (mem_Ico.1 hi).1
    have hs : 0 < Real.sqrt i := Real.sqrt_pos.2 (by exact_mod_cast hi1)
    have e : (2 * Real.sqrt i) * (g i - g (i + 1)) = 2 * (1 - Real.sqrt i / Real.sqrt (i + 1 : ℕ)) := by
      simp only [hg]; field_simp
    rw [e]
    have := one_sub_sqrt_div_le i hi1
    have := two_div_le_log i hi1
    have : 2 * (1 - Real.sqrt i / Real.sqrt (i + 1 : ℕ)) ≤ 2 / (2 * (i : ℝ) + 1) := by
      rw [show 2 / (2 * (i : ℝ) + 1) = 2 * (1 / (2 * i + 1)) by ring]; linarith
    linarith
  have herr3 : ∑ i ∈ Ico 1 J, (g i - g (i + 1)) ≤ 1 := by
    have := sum_Ico_sub_telescope g hJ
    rw [show ∑ i ∈ Ico 1 J, (g i - g (i + 1)) = -∑ i ∈ Ico 1 J, (g (i + 1) - g i) by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring, this]
    simp only [hg, Nat.cast_one, Real.sqrt_one, div_one]
    have : 0 ≤ 1 / Real.sqrt J := by positivity
    linarith
  have e1 : ∑ i ∈ Ico 1 J, B i * (g i - g (i + 1)) =
      κ * ∑ i ∈ Ico 1 J, (i : ℝ) * (g i - g (i + 1)) +
      ∑ i ∈ Ico 1 J, (2 * Real.sqrt i) * (g i - g (i + 1)) + ∑ i ∈ Ico 1 J, (g i - g (i + 1)) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp only [hB]; ring
  have e2 : ∑ i ∈ Ico 1 J, (i : ℝ) * (g i - g (i + 1)) = -∑ i ∈ Ico 1 J, (i : ℝ) * (g (i + 1) - g i) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring
  have hBJ : B J * g J = κ * (J * g J) + (2 * Real.sqrt J + 1) * g J := by simp only [hB]; ring
  have hκ := κ_pos
  have hsum_g : (J : ℝ) * g J - ∑ i ∈ Ico 1 J, (i : ℝ) * (g (i + 1) - g i) ≤ 2 * Real.sqrt J - 1 := by
    rw [← hκpart]; exact hsqrt
  have := mul_le_mul_of_nonneg_left hsum_g hκ.le
  calc Q J * g J - ∑ i ∈ Ico 1 J, Q i * (g (i + 1) - g i)
      ≤ B J * g J + ∑ i ∈ Ico 1 J, B i * (g i - g (i + 1)) := step1
    _ ≤ κ * (2 * Real.sqrt J - 1) + 4 + Real.log J := by
        rw [e1, e2, hBJ]; nlinarith
theorem sum_delta_sq_le (J : ℕ) :
    ∑ k ∈ Icc 1 J, (Real.log k - Real.log ((k : ℝ) - 1)) ^ 2 ≤ 2 := by
  have key : ∀ J : ℕ, 2 ≤ J →
      ∑ k ∈ Icc 1 J, (Real.log k - Real.log ((k : ℝ) - 1)) ^ 2 ≤ 2 - 1 / ((J : ℝ) - 1) := by
    intro J hJ
    induction J, hJ using Nat.le_induction with
    | base =>
      rw [show Icc 1 2 = {1, 2} by rfl, sum_pair (by norm_num)]
      have h1 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      norm_num
      rw [abs_le]; constructor <;> linarith
    | succ J hJ ih =>
      rw [sum_Icc_succ_top (by omega)]
      have hJ' : (2 : ℝ) ≤ J := by exact_mod_cast hJ
      push_cast
      rw [add_sub_cancel_right]
      have hd : Real.log ((J : ℝ) + 1) - Real.log J ≤ 1 / J := by
        have := log_succ_sub_log (n := J) (by omega)
        rw [this]
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (J : ℝ) by positivity)
        linarith
      have hd0 : 0 ≤ Real.log ((J : ℝ) + 1) - Real.log J :=
        sub_nonneg.2 (Real.log_le_log (by positivity) (by linarith))
      have : (Real.log ((J : ℝ) + 1) - Real.log J) ^ 2 ≤ 1 / (J : ℝ) ^ 2 := by
        rw [one_div, ← inv_pow, ← one_div]; exact pow_le_pow_left₀ hd0 hd 2
      have h3 : 1 / (J : ℝ) ^ 2 ≤ 1 / ((J : ℝ) - 1) - 1 / J := by
        rw [div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by positivity) (by nlinarith)]
        nlinarith
      linarith
  rcases Nat.lt_or_ge J 2 with h | h
  · interval_cases J
    · simp
    · simp
  · have := key J h
    have : 0 < 1 / ((J : ℝ) - 1) := by
      have : (2 : ℝ) ≤ J := by exact_mod_cast h
      apply div_pos one_pos; linarith
    linarith
theorem sum_sq_div_log_le {J : ℕ} {D eLo eHi : ℝ} (hJ : 1 ≤ J) (hJD : (J : ℝ) < D)
    (hQ1 : ∀ i : ℕ, 1 ≤ i → i ≤ J → κ * Real.log i + eLo ≤ Q1 i ∧ Q1 i ≤ κ * Real.log i + eHi) :
    ∑ j ∈ Icc 1 J, (μ j : ℝ) ^ 2 / (j * Real.log (D / j)) ≤
      κ * (Real.log (Real.log D / (Real.log D - Real.log J)) + 2 / (Real.log D - Real.log J) ^ 2) +
        (eHi - eLo) / (Real.log D - Real.log J) + eLo / Real.log D := by
  set L := Real.log D with hL
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hD : 0 < D := by linarith
  have hLℓ : Real.log J < L := Real.log_lt_log (by linarith) hJD
  have hℓ0 : 0 ≤ Real.log (J : ℝ) := Real.log_nonneg hJ1
  have hL0 : 0 < L := by linarith
  set g : ℕ → ℝ := fun j => 1 / (L - Real.log j) with hg
  have hlogle : ∀ j : ℕ, j ≤ J → Real.log j ≤ Real.log J := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [hℓ0]
    · exact Real.log_le_log (by exact_mod_cast hj0) (by exact_mod_cast hj)
  have hgpos : ∀ j : ℕ, j ≤ J → 0 < g j := by
    intro j hj; simp only [hg]; have := hlogle j hj; apply div_pos one_pos; linarith
  have hginc : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ J → 0 ≤ g (i + 1) - g i := by
    intro i hi hiJ
    simp only [hg, sub_nonneg]
    have h1 := hlogle (i + 1) hiJ
    have h2 : Real.log (i : ℝ) ≤ Real.log ((i + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hi) (by push_cast; linarith)
    apply one_div_le_one_div_of_le (by linarith); linarith
  have hl : ∑ j ∈ Icc 1 J, (μ j : ℝ) ^ 2 / (j * Real.log (D / j)) =
      ∑ k ∈ Icc 1 J, (μ k : ℝ) ^ 2 / k * g k := by
    refine sum_congr rfl fun k hk => ?_
    have hk1 : (0 : ℝ) < k := by exact_mod_cast (mem_Icc.1 hk).1
    simp only [hg]
    rw [Real.log_div hD.ne' hk1.ne', ← hL]
    have : 0 < L - Real.log k := by have := hlogle k (mem_Icc.1 hk).2; linarith
    field_simp
  rw [hl, sum_mul_eq_abel]
  change Q1 J * g J - ∑ i ∈ Ico 1 J, Q1 i * (g (i + 1) - g i) ≤ _
  have step1 : Q1 J * g J - ∑ i ∈ Ico 1 J, Q1 i * (g (i + 1) - g i) ≤
      (κ * Real.log J + eHi) * g J - ∑ i ∈ Ico 1 J, (κ * Real.log i + eLo) * (g (i + 1) - g i) := by
    have h1 : Q1 J * g J ≤ (κ * Real.log J + eHi) * g J :=
      mul_le_mul_of_nonneg_right (hQ1 J hJ le_rfl).2 (hgpos J le_rfl).le
    have h2 : ∑ i ∈ Ico 1 J, (κ * Real.log i + eLo) * (g (i + 1) - g i) ≤
        ∑ i ∈ Ico 1 J, Q1 i * (g (i + 1) - g i) := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hi1, hi2⟩ := mem_Ico.1 hi
      exact mul_le_mul_of_nonneg_right (hQ1 i hi1 hi2.le).1 (hginc i hi1 hi2)
    linarith
  set f : ℕ → ℝ := fun k => Real.log k - Real.log ((k : ℝ) - 1) with hf
  have hfsum : ∀ i : ℕ, ∑ k ∈ Icc 1 i, f k = Real.log i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [sum_Icc_succ_top (by omega), ih]; simp only [hf]; push_cast; rw [add_sub_cancel_right]; ring
  have hbr := sum_mul_eq_abel f g J
  simp only [hfsum] at hbr
  have hκbr : ∑ k ∈ Icc 1 J, f k * g k ≤
      Real.log (L / (L - Real.log J)) + 2 / (L - Real.log J) ^ 2 := by
    have hpt : ∀ k ∈ Icc 1 J, f k * g k ≤
        (Real.log (L - Real.log ((k : ℝ) - 1)) - Real.log (L - Real.log k)) +
          f k ^ 2 / (L - Real.log J) ^ 2 := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
      have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      set a := Real.log ((k : ℝ) - 1)
      set b := Real.log (k : ℝ)
      have ha0 : 0 ≤ a ∨ (k : ℝ) - 1 = 0 := by
        rcases eq_or_lt_of_le hk1' with h | h
        · right; linarith
        · left; exact Real.log_nonneg (by
            have : (2 : ℝ) ≤ k := by
              have : 2 ≤ k := by
                by_contra hc; push Not at hc
                have : k = 1 := by omega
                subst this; simp at h
              exact_mod_cast this
            linarith)
      have ha : 0 ≤ a := by rcases ha0 with h | h <;> simp_all [a]
      have hab : a ≤ b := by
        rcases eq_or_lt_of_le hk1' with h | h
        · simp only [a, b, ← h]; simp
        · exact Real.log_le_log (by linarith) (by linarith)
      have hbJ : b ≤ Real.log J := hlogle k hk2
      have hLb : 0 < L - b := by linarith
      have hLa : L - b ≤ L - a := by linarith
      simp only [hf, hg]
      change (b - a) * (1 / (L - b)) ≤ (Real.log (L - a) - Real.log (L - b)) + (b - a) ^ 2 / (L - Real.log J) ^ 2
      have hLa0 : 0 < L - a := by linarith
      have e1 : (b - a) * (1 / (L - b)) = (b - a) / (L - a) + (b - a) ^ 2 / ((L - a) * (L - b)) := by
        field_simp; ring
      rw [e1]
      have i1 : (b - a) / (L - a) ≤ Real.log (L - a) - Real.log (L - b) := by
        rw [← Real.log_div hLa0.ne' hLb.ne']
        have := Real.one_sub_inv_le_log_of_pos (show 0 < (L - a) / (L - b) by positivity)
        rw [inv_div] at this
        have e2 : 1 - (L - b) / (L - a) = (b - a) / (L - a) := by field_simp; ring
        linarith
      have i2 : (b - a) ^ 2 / ((L - a) * (L - b)) ≤ (b - a) ^ 2 / (L - Real.log J) ^ 2 := by
        apply div_le_div_of_nonneg_left (by positivity) (by nlinarith)
        rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      linarith
    refine (sum_le_sum hpt).trans ?_
    rw [sum_add_distrib, ← sum_div]
    have htel : ∑ k ∈ Icc 1 J, (Real.log (L - Real.log ((k : ℝ) - 1)) - Real.log (L - Real.log k)) =
        Real.log L - Real.log (L - Real.log J) := by
      have := sum_Icc_sub_telescope (fun k : ℕ => -Real.log (L - Real.log ((k : ℝ) - 1))) J
      rw [show ∑ k ∈ Icc 1 J, (Real.log (L - Real.log ((k : ℝ) - 1)) - Real.log (L - Real.log k)) =
        ∑ k ∈ Icc 1 J, (-Real.log (L - Real.log (((k + 1 : ℕ) : ℝ) - 1)) -
          -Real.log (L - Real.log ((k : ℝ) - 1))) from sum_congr rfl fun k _ => by
            push_cast; rw [add_sub_cancel_right]; ring,
        this]
      push_cast; rw [add_sub_cancel_right]; simp; ring
    rw [htel, ← Real.log_div hL0.ne' (by linarith : L - Real.log J ≠ 0)]
    gcongr
    · exact sum_delta_sq_le J
  have hg1 : g 1 = 1 / L := by simp [hg]
  have hgJ : g J = 1 / (L - Real.log J) := rfl
  have htel' : ∑ i ∈ Ico 1 J, (g (i + 1) - g i) = g J - g 1 := sum_Ico_sub_telescope g hJ
  have hfinal : (κ * Real.log J + eHi) * g J - ∑ i ∈ Ico 1 J, (κ * Real.log i + eLo) * (g (i + 1) - g i) =
      κ * ∑ k ∈ Icc 1 J, f k * g k + (eHi - eLo) * g J + eLo * g 1 := by
    have e : ∑ i ∈ Ico 1 J, (κ * Real.log i + eLo) * (g (i + 1) - g i) =
        κ * ∑ i ∈ Ico 1 J, Real.log i * (g (i + 1) - g i) + eLo * ∑ i ∈ Ico 1 J, (g (i + 1) - g i) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [e, hbr, htel']; ring
  have hκ := κ_pos
  calc Q1 J * g J - ∑ i ∈ Ico 1 J, Q1 i * (g (i + 1) - g i)
      ≤ _ := step1
    _ = _ := hfinal
    _ ≤ κ * (Real.log (L / (L - Real.log J)) + 2 / (L - Real.log J) ^ 2) + (eHi - eLo) * g J + eLo * g 1 := by
        gcongr
    _ = _ := by rw [hg1, hgJ]; ring
end TernaryGoldbach.RSBounds.Moebius003
end

section
namespace TernaryGoldbach.RSBounds.Moebius003
open ArithmeticFunction Finset Real
open scoped ArithmeticFunction.Moebius
noncomputable def cM : ℝ := 0.571
theorem abs_M_le_sqrt (h : Inputs) {n : ℕ} (h1 : 33 ≤ n) (h2 : n ≤ X0) :
    |M n| ≤ cM * Real.sqrt n := by
  have hM := h.Mert n h1 (by simpa [X0] using h2)
  have hcast : M n = ((∑ k ∈ Icc 1 n, μ k : ℤ) : ℝ) := by rw [M]; push_cast; rfl
  have hR : (10 : ℝ) ^ 6 * M n ^ 2 ≤ 326041 * n := by
    rw [hcast]; exact_mod_cast hM
  have hsq : M n ^ 2 ≤ (cM * Real.sqrt n) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; simp only [cM]; nlinarith
  exact abs_le_of_sq_le_sq' hsq (by unfold cM; positivity) |> fun h => abs_le.2 h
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
theorem S_le (h : Inputs) {x : ℕ} (h1 : 33 ≤ x) (h2 : x ≤ X0 + 1) :
    S x ≤ S 33 + 2 * cM * (Real.sqrt (x - 1 : ℕ) - Real.sqrt 32) := by
  induction x, h1 using Nat.le_induction with
  | base => norm_num
  | succ x hx ih =>
    rw [S_succ (by omega)]
    have ih' := ih (by omega)
    have hM := abs_M_le_sqrt h hx (by omega)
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
noncomputable def I0B : ℝ := 36113
noncomputable def C0B : ℝ := 1743
theorem S_X0_le (h : Inputs) : S X0 ≤ I0B := by
  have h1 := S_le h (x := X0) (by norm_num [X0]) (by omega)
  have h2 := S33_le
  have h3 : Real.sqrt ((X0 - 1 : ℕ) : ℝ) ≤ 31623 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num [X0]
  have h4 : (5.656 : ℝ) ≤ Real.sqrt 32 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  unfold I0B; unfold cM at h1; linarith
theorem log_X0_ge : (20.72 : ℝ) ≤ Real.log X0 := by
  have h2 : (20.72 : ℚ) ≤ LogCert.logLo (10 ^ 9) := by decide +kernel
  calc (20.72 : ℝ) = ((20.72 : ℚ) : ℝ) := by norm_num
    _ ≤ ((LogCert.logLo (10 ^ 9) : ℚ) : ℝ) := Rat.cast_le.mpr h2
    _ ≤ Real.log (((10 ^ 9 : ℚ)) : ℝ) := LogCert.logLo_le (by norm_num)
    _ = Real.log X0 := by norm_num [X0]
theorem abs_C0_le_C0B (h : Inputs) : |C0| ≤ C0B := by
  have h1 := abs_C0_le
  have h2 := S_X0_le h
  have h3 := log_X0_ge
  have hS : 0 ≤ S X0 := sum_nonneg fun t _ => mul_nonneg (abs_nonneg _)
    (Real.log_nonneg (by have : (0 : ℝ) ≤ 1 / (t : ℝ) := by positivity
                         linarith))
  calc |C0| ≤ S X0 / Real.log X0 := h1
    _ ≤ I0B / 20.72 := div_le_div₀ (by unfold I0B; norm_num) h2 (by norm_num) h3
    _ ≤ C0B := by unfold I0B C0B; norm_num
noncomputable def lam0 : ℝ := 1.107
theorem log_succ_sub_le {t : ℕ} (ht : 1 ≤ t) :
    Real.log ((t : ℝ) + 1) - Real.log t ≤ 1 / t := by
  rw [log_succ_sub_log ht]; exact log_one_add_inv_le t ht
theorem inv_log_sq_le_step {t : ℕ} (ht : X0 ≤ t) :
    1 / Real.log t ^ 2 ≤ lam0 * (((t : ℝ) + 1) / Real.log ((t : ℝ) + 1) ^ 2 - t / Real.log t ^ 2) := by
  have htpos : (0 : ℝ) < t := by exact_mod_cast (by unfold X0 at ht; omega : 0 < t)
  have hX : (10 ^ 9 : ℝ) ≤ t := by exact_mod_cast (show 10 ^ 9 ≤ t by simpa [X0] using ht)
  set a := Real.log (t : ℝ)
  set b := Real.log ((t : ℝ) + 1)
  have ha : 20.72 ≤ a := log_X0_ge.trans (Real.log_le_log (by norm_num [X0]) (by exact_mod_cast ht))
  have hab : a ≤ b := Real.log_le_log htpos (by linarith)
  have hε : b - a ≤ 1 / t := log_succ_sub_le (by unfold X0 at ht; omega)
  have hε' : b - a ≤ 1 / 10 ^ 9 := hε.trans (one_div_le_one_div_of_le (by norm_num) hX)
  have htε : (t : ℝ) * (b - a) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hε htpos.le
    rwa [mul_one_div_cancel htpos.ne'] at this
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have h1 : (a ^ 2 - a - b) / (a ^ 2 * b ^ 2) ≤ ((t : ℝ) + 1) / b ^ 2 - t / a ^ 2 := by
    rw [div_sub_div _ _ (by positivity) (by positivity), mul_comm (b ^ 2) (a ^ 2)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right htε (by linarith : (0 : ℝ) ≤ b + a)]
  have h2 : b ^ 2 ≤ lam0 * (a ^ 2 - a - b) := by
    unfold lam0
    have hε0 : 0 ≤ b - a := by linarith
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ a - 20.72) (by linarith : (0 : ℝ) ≤ a - 20.72),
      mul_nonneg hε0 (by linarith : (0 : ℝ) ≤ a)]
  have hpos : 0 < a ^ 2 - a - b := by nlinarith
  calc 1 / a ^ 2 ≤ lam0 * ((a ^ 2 - a - b) / (a ^ 2 * b ^ 2)) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity), div_mul_eq_mul_div, one_mul,
          div_le_iff₀ (by positivity)]
        nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by unfold lam0; norm_num)
theorem sum_inv_log_sq_le {u : ℕ} (hu : X0 ≤ u) :
    ∑ t ∈ Ico X0 u, 1 / Real.log t ^ 2 ≤ lam0 * u / Real.log u ^ 2 := by
  induction u, hu using Nat.le_induction with
  | base => simp; unfold lam0; positivity
  | succ u hu ih =>
    rw [sum_Ico_succ_top hu]
    have := inv_log_sq_le_step hu
    push_cast
    have e : lam0 * ((u : ℝ) + 1) / Real.log ((u : ℝ) + 1) ^ 2 =
        lam0 * u / Real.log u ^ 2 + lam0 * (((u : ℝ) + 1) / Real.log ((u : ℝ) + 1) ^ 2 -
          u / Real.log u ^ 2) := by ring
    rw [e]; linarith
theorem inv_log_le_step {t : ℕ} (ht : Real.exp 5 ≤ t) :
    1 / Real.log t ≤ ((t : ℝ) + 1) / (Real.log ((t : ℝ) + 1) - 2) - t / (Real.log t - 2) := by
  have htpos : (0 : ℝ) < t := lt_of_lt_of_le (Real.exp_pos 5) ht
  have ht1 : 1 ≤ t := by exact_mod_cast (show (1 : ℝ) ≤ t by
    have : (1 : ℝ) ≤ Real.exp 5 := Real.one_le_exp (by norm_num)
    linarith)
  set a := Real.log (t : ℝ)
  set b := Real.log ((t : ℝ) + 1)
  have ha : 5 ≤ a := by
    rw [show (5 : ℝ) = Real.log (Real.exp 5) by rw [Real.log_exp]]
    exact Real.log_le_log (Real.exp_pos 5) ht
  have hab : a ≤ b := Real.log_le_log htpos (by linarith)
  have hε : b - a ≤ 1 / t := log_succ_sub_le ht1
  have htε : (t : ℝ) * (b - a) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hε htpos.le
    rwa [mul_one_div_cancel htpos.ne'] at this
  have hat : a ≤ t := by have := Real.log_le_sub_one_of_pos htpos; linarith
  have h3 : (a - 2) * (b - a) ≤ 1 := by
    have : (a - 2) * (b - a) ≤ t * (b - a) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  rw [div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by linarith) (by nlinarith)]
  nlinarith [mul_le_mul_of_nonneg_left htε (by linarith : (0 : ℝ) ≤ a)]
theorem sum_inv_log_le {a b : ℕ} (ha : Real.exp 5 ≤ a) (hab : a ≤ b) :
    ∑ t ∈ Ico a b, 1 / Real.log t ≤ b / (Real.log b - 2) - a / (Real.log a - 2) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [sum_Ico_succ_top hb]
    have hb' : Real.exp 5 ≤ b := ha.trans (by exact_mod_cast hb)
    have := inv_log_le_step hb'
    push_cast
    linarith
end TernaryGoldbach.RSBounds.Moebius003
end

section
namespace TernaryGoldbach.RSBounds.Moebius003
open Finset Real
theorem cell_m_bound_of_seed (seed : S X0 ≤ I0B) {Dlo Dhi : ℕ} {η T Lp : ℝ}
    (hX0 : X0 ≤ Dlo) (hlt : Dlo < Dhi)
    (hM : ∀ n : ℕ, Dlo ≤ n → n < Dhi → |M n| ≤ η * n)
    (hT : ∑ t ∈ Ico X0 Dlo, |M t| * Real.log (1 + 1 / (t : ℝ)) ≤ T)
    (hLp : Real.log Dhi ≤ Lp) :
    ∀ n : ℕ, Dlo ≤ n → n < Dhi → |msum n| * Real.log (n + 1) ≤
      Lp * (η + max ((I0B + T) / Dlo) ((I0B + T + η * ((Dhi : ℝ) - Dlo)) / Dhi) + Lp / Dlo) := by
  intro n h1 h2
  have hDlo : (0 : ℝ) < Dlo := by exact_mod_cast (by unfold X0 at hX0; omega : 0 < Dlo)
  have hn : (Dlo : ℝ) ≤ n := by exact_mod_cast h1
  have hnpos : (0 : ℝ) < n := by linarith
  have hnDhi : (n : ℝ) + 1 ≤ Dhi := by exact_mod_cast h2
  have hEM := el_marraki (x := n) (by unfold X0 at hX0; omega)
  have hS0 := seed
  have hSn : S n ≤ I0B + T + η * ((n : ℝ) - Dlo) := by
    have e : S n = S X0 + ∑ t ∈ Ico X0 Dlo, |M t| * Real.log (1 + 1 / (t : ℝ)) +
        ∑ t ∈ Ico Dlo n, |M t| * Real.log (1 + 1 / (t : ℝ)) := by
      unfold S
      rw [sum_Ico_consecutive _ (by unfold X0; omega) hX0, sum_Ico_consecutive _ (by unfold X0 at hX0; omega) h1]
    have h3 : ∑ t ∈ Ico Dlo n, |M t| * Real.log (1 + 1 / (t : ℝ)) ≤ η * ((n : ℝ) - Dlo) := by
      have hcard : ((n : ℝ) - Dlo) = ∑ t ∈ Ico Dlo n, (1 : ℝ) := by simp [Nat.cast_sub h1]
      rw [hcard, mul_sum]
      refine sum_le_sum fun t ht => ?_
      obtain ⟨ht1, ht2⟩ := mem_Ico.1 ht
      have htpos : (0 : ℝ) < t := by exact_mod_cast (by unfold X0 at hX0; omega : 0 < t)
      have hMt := hM t ht1 (lt_trans ht2 h2)
      have hl := log_one_add_inv_le t (by unfold X0 at hX0; omega)
      have hl0 : 0 ≤ Real.log (1 + 1 / (t : ℝ)) := by
        have : 0 ≤ 1 / (t : ℝ) := by positivity
        exact Real.log_nonneg (by linarith)
      calc |M t| * Real.log (1 + 1 / (t : ℝ)) ≤ η * t * (1 / t) :=
            mul_le_mul hMt hl hl0 (le_trans (abs_nonneg _) hMt)
        _ = η * 1 := by field_simp
    linarith
  have hη0 : 0 ≤ η := by
    have := hM Dlo le_rfl hlt
    have : 0 ≤ η * Dlo := le_trans (abs_nonneg _) this
    exact nonneg_of_mul_nonneg_left this hDlo
  have hMn : |M n| / n ≤ η := by rw [div_le_iff₀ hnpos]; exact hM n h1 h2
  have hlogn : Real.log n / n ≤ Lp / Dlo := by
    have h3 : Real.log n ≤ Lp := (Real.log_le_log hnpos (by linarith)).trans hLp
    have h4 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ Dlo := by exact_mod_cast (by unfold X0 at hX0; omega : 1 ≤ Dlo)
      linarith)
    calc Real.log n / n ≤ Lp / n := div_le_div_of_nonneg_right h3 hnpos.le
      _ ≤ Lp / Dlo := div_le_div_of_nonneg_left (le_trans h4 h3) hDlo hn
  have hmax : (I0B + T + η * ((n : ℝ) - Dlo)) / n ≤
      max ((I0B + T) / Dlo) ((I0B + T + η * ((Dhi : ℝ) - Dlo)) / Dhi) := by
    set c := I0B + T - η * Dlo
    have e1 : (I0B + T + η * ((n : ℝ) - Dlo)) / n = η + c / n := by field_simp; ring
    have e2 : (I0B + T) / Dlo = η + c / Dlo := by field_simp; ring
    have hDhi : (0 : ℝ) < Dhi := by linarith
    have e3 : (I0B + T + η * ((Dhi : ℝ) - Dlo)) / Dhi = η + c / Dhi := by field_simp; ring
    rw [e1, e2, e3]
    rcases le_or_gt 0 c with hc | hc
    · apply le_max_of_le_left
      have : c / n ≤ c / Dlo := div_le_div_of_nonneg_left hc hDlo hn
      linarith
    · apply le_max_of_le_right
      have : c / n ≤ c / Dhi := by
        rw [div_le_div_iff₀ hnpos hDhi]
        nlinarith
      linarith
  have hSn' : S n / n ≤ (I0B + T + η * ((n : ℝ) - Dlo)) / n :=
    div_le_div_of_nonneg_right hSn hnpos.le
  have hlog1 : Real.log ((n : ℝ) + 1) ≤ Lp := (Real.log_le_log (by positivity) hnDhi).trans hLp
  have hlog10 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  calc |msum n| * Real.log (n + 1)
      ≤ (|M n| / n + S n / n + Real.log n / n) * Real.log (n + 1) :=
        mul_le_mul_of_nonneg_right hEM hlog10
    _ ≤ (η + max ((I0B + T) / Dlo) ((I0B + T + η * ((Dhi : ℝ) - Dlo)) / Dhi) + Lp / Dlo) * Lp := by
        apply mul_le_mul _ hlog1 hlog10
        · have hT0 : 0 ≤ T := le_trans (sum_nonneg fun t _ => mul_nonneg (abs_nonneg _)
            (Real.log_nonneg (by have : (0 : ℝ) ≤ 1 / (t : ℝ) := by positivity
                                 linarith))) hT
          have hLp0 : 0 ≤ Lp := le_trans hlog10 hlog1
          have h1 : 0 ≤ (I0B + T) / Dlo := div_nonneg (by unfold I0B; linarith) hDlo.le
          have h2 := le_max_left ((I0B + T) / Dlo) ((I0B + T + η * ((Dhi : ℝ) - Dlo)) / Dhi)
          have h3 : 0 ≤ Lp / Dlo := div_nonneg hLp0 hDlo.le
          linarith
        · linarith
    _ = _ := by ring
end TernaryGoldbach.RSBounds.Moebius003
open TernaryGoldbach.RSBounds.Moebius003
theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1.H3 := by
  intro a b n eta T L ha han hnb seed hcell
  exact cell_m_bound_of_seed seed ha (han.trans_lt hnb) hcell.1 hcell.2.1 hcell.2.2 n han hnb
end
