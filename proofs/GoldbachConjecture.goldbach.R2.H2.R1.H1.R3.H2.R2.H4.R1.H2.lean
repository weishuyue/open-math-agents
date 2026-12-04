import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R2_H4_R1
import Mathlib

/-! Explicit Möbius estimates and von Mangoldt certificates by Harald Andrés Helfgott and Claude, from Gerald1/RSBounds at 82d7a55f02e52cd071cd8ed800cc889a23ad3e61, Apache-2.0. The public numerical and Chebyshev hypotheses are supplied separately. -/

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
  -- split `Icc 1 x` into `Icc 1 y` and `Ioc y x`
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
  -- `∑ log j M(x/j) = ψ(x) = −∑ N(x/j)`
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
  -- swap the double sum over `ij ≤ x`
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
  -- extend the inner sum to `j ≤ x` and drop the term `i = x`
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
  · -- `p < q`: then `l ≤ x/q` and `x/p ≤ l + 1`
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
  -- `w = ∑_l l (log u_l − log u_{l+1})`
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
  -- `x/i − x/(i+1) = ∑_l (x/u_{l+1} − x/u_l)`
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
  W : LambdaInputs.WeightSumBound
  GH : LambdaInputs.GHBounds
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
  -- the main decomposition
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
  -- the `κ` part: `J g(J) + ∑ i (g i − g(i+1)) = ∑_{k ≤ J} g(k)`
  have hκpart := sum_mul_eq_abel (fun _ => (1 : ℝ)) g J
  simp only [one_mul, sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one]
    at hκpart
  have hsqrt := sum_inv_sqrt_le J hJ
  have hsg : ∑ k ∈ Icc 1 J, g k = ∑ k ∈ Icc 1 J, 1 / Real.sqrt k := rfl
  -- the error part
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
  -- the `κ` bracket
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
  -- `(t+1)/b² − t/a² ≥ (a² − a − b)/(a² b²)`
  have h1 : (a ^ 2 - a - b) / (a ^ 2 * b ^ 2) ≤ ((t : ℝ) + 1) / b ^ 2 - t / a ^ 2 := by
    rw [div_sub_div _ _ (by positivity) (by positivity), mul_comm (b ^ 2) (a ^ 2)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right htε (by linarith : (0 : ℝ) ≤ b + a)]
  -- `b² ≤ λ₀ (a² − a − b)`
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
  -- `(a − 2)(b − a) ≤ 1`: since `a ≤ t − 1` and `t (b − a) ≤ 1`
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
theorem msum_le_range2 (h : Inputs) {n : ℕ} (h1 : 33 ≤ n) (h2 : n ≤ X0) :
    |msum n| ≤ 3 * cM / Real.sqrt n + Real.log n / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt n = n := Real.mul_self_sqrt hn.le
  have hEM := el_marraki (x := n) (by omega)
  have hM := abs_M_le_sqrt h h1 h2
  have hS := S_le h h1 (by omega)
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
def r2ok (a b : ℕ) : Bool :=
  decide (LogCert.logHi ((b : ℚ) + 1) * (3 * (571 / 1000) / LogCert.sqrtLo a +
    LogCert.logHi b / a) ≤ 3 / 100) && decide (0 < LogCert.sqrtLo a) && decide (1 ≤ a) && decide (a ≤ b)
theorem r2_1 : r2ok 600001 679297 = true := by decide +kernel
theorem r2_2 : r2ok 679297 1605044 = true := by decide +kernel
theorem r2_3 : r2ok 1605044 1000000000 = true := by decide +kernel
theorem r2ok_sound (h : Inputs) {a b : ℕ} (hab : r2ok a b = true) {n : ℕ} (hna : a ≤ n) (hnb : n ≤ b)
    (h33 : 33 ≤ n) (hX : n ≤ X0) : |msum n| * Real.log (n + 1) ≤ 0.03 := by
  simp only [r2ok, Bool.and_eq_true, decide_eq_true_eq] at hab
  obtain ⟨⟨⟨hchk, hs0⟩, ha1⟩, _⟩ := hab
  have hchk' := (Rat.cast_le (K := ℝ)).mpr hchk
  push_cast at hchk'
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hapos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hm := msum_le_range2 h h33 hX
  have hsa : (LogCert.sqrtLo a : ℝ) ≤ Real.sqrt a := by
    have := LogCert.sqrtLo_le (a : ℚ); push_cast at this; exact this
  have hsa0 : (0 : ℝ) < LogCert.sqrtLo a := by exact_mod_cast hs0
  have hsn : Real.sqrt a ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hna)
  have hlb : Real.log n ≤ LogCert.logHi b := by
    have := LogCert.le_logHi (q := (b : ℚ)) (by exact_mod_cast (by omega : 0 < b))
    push_cast at this
    exact (Real.log_le_log hn (by exact_mod_cast hnb)).trans this
  have hlb1 : Real.log ((n : ℝ) + 1) ≤ LogCert.logHi ((b : ℚ) + 1) := by
    have := LogCert.le_logHi (q := (b : ℚ) + 1) (by positivity)
    push_cast at this
    exact (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : n + 1 ≤ b + 1))).trans this
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog1 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hcM : cM = 571 / 1000 := by unfold cM; norm_num
  have hb1 : 3 * cM / Real.sqrt n ≤ 3 * (571 / 1000) / LogCert.sqrtLo a := by
    rw [hcM]; gcongr; linarith
  have hb2 : Real.log n / n ≤ LogCert.logHi b / a := by
    gcongr
    linarith
  have hpos : 0 ≤ 3 * cM / Real.sqrt n + Real.log n / n := by unfold cM; positivity
  calc |msum n| * Real.log (n + 1) ≤ (3 * cM / Real.sqrt n + Real.log n / n) * Real.log (n + 1) :=
        mul_le_mul_of_nonneg_right hm hlog1
    _ ≤ (3 * (571 / 1000) / LogCert.sqrtLo a + LogCert.logHi b / a) *
          LogCert.logHi ((b : ℚ) + 1) := by
        apply mul_le_mul (by linarith) hlb1 hlog1
        have : (0 : ℝ) ≤ (LogCert.logHi b : ℝ) := le_trans hlog0 hlb
        positivity
    _ ≤ 0.03 := by rw [mul_comm]; norm_num at hchk' ⊢; linarith
theorem range2 (h : Inputs) {n : ℕ} (h1 : 6 * 10 ^ 5 < n) (h2 : n < X0) :
    |msum n| * Real.log (n + 1) ≤ 0.03 := by
  have hX : n ≤ X0 := h2.le
  by_cases ha : n ≤ 679297
  · exact r2ok_sound h r2_1 (by omega) ha (by omega) hX
  by_cases hb : n ≤ 1605044
  · exact r2ok_sound h r2_2 (by omega) hb (by omega) hX
  · exact r2ok_sound h r2_3 (by omega) (by unfold X0 at hX; omega) (by omega) hX
end TernaryGoldbach.RSBounds.Moebius003
end

section
namespace TernaryGoldbach.RSBounds.Moebius003
open Real
noncomputable def C5 : ℝ := 0.0077629
theorem exp22_le : Real.exp 22 ≤ 10 ^ 10 := by
  have h := Real.exp_one_lt_d9
  have : Real.exp 22 = Real.exp 1 ^ 22 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  calc Real.exp 1 ^ 22 ≤ (2.7182818286 : ℝ) ^ 22 := pow_le_pow_left₀ (Real.exp_pos 1).le h.le 22
    _ ≤ 10 ^ 10 := by norm_num
theorem rho_floor_eq (v : ℝ) : ρ ⌊v⌋₊ = (Chebyshev.psi v - v) + (v - ⌊v⌋₊) := by
  rw [ρ_eq_psi, ← Chebyshev.psi_eq_psi_coe_floor]; ring
theorem abs_rho_floor_le {v : ℝ} (hv : 0 ≤ v) : |ρ ⌊v⌋₊| ≤ |Chebyshev.psi v - v| + 1 := by
  rw [rho_floor_eq]
  have h1 := Nat.floor_le hv
  have h2 := Nat.lt_floor_add_one v
  calc |Chebyshev.psi v - v + (v - ⌊v⌋₊)| ≤ |Chebyshev.psi v - v| + |v - ⌊v⌋₊| := abs_add_le _ _
    _ ≤ |Chebyshev.psi v - v| + 1 := by
      gcongr; rw [abs_le]; constructor <;> linarith
theorem rho_P (h : Inputs) {v : ℝ} (h1 : 1500 ≤ v) (h2 : v ≤ 10 ^ 10) :
    |ρ ⌊v⌋₊| ≤ 0.8 * Real.sqrt v + 1 := by
  have := h.P v h1 h2
  have := abs_rho_floor_le (v := v) (by linarith)
  norm_num at *; linarith
theorem rho_P_nat (h : Inputs) {n : ℕ} (h1 : 1500 ≤ n) (h2 : n ≤ 10 ^ 10) :
    |ρ n| ≤ 0.8 * Real.sqrt n := by
  have := h.P n (by exact_mod_cast h1) (by exact_mod_cast h2)
  rw [ρ_eq_psi]; norm_num at *; linarith
theorem rho_S (h : Inputs) {v : ℝ} (h1 : Real.exp 22 ≤ v) :
    |ρ ⌊v⌋₊| ≤ C5 * v / Real.log v + 1 := by
  have := h.S v h1
  have := abs_rho_floor_le (v := v) (le_trans (Real.exp_pos 22).le h1)
  simp only [C5]; linarith
theorem rho_S_nat (h : Inputs) {n : ℕ} (h1 : Real.exp 22 ≤ n) :
    |ρ n| ≤ C5 * n / Real.log n := by
  have := h.S n h1
  rw [ρ_eq_psi]; simp only [C5]; linarith
end TernaryGoldbach.RSBounds.Moebius003
end

section
namespace TernaryGoldbach.RSBounds.Moebius003
open ArithmeticFunction Finset Real
noncomputable def A (n : ℕ) : ℝ := ∑ k ∈ Icc 2 n, |Λ k - 1|
theorem psi_nat_eq (n : ℕ) : Chebyshev.psi n = ∑ k ∈ Icc 2 n, Λ k := by
  rw [Chebyshev.psi, Nat.floor_natCast, ← Icc_one_eq_Ioc_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [← insert_Icc_add_one_left_eq_Icc (by omega : 1 ≤ n), sum_insert (by simp)]
  simp
theorem abs_sub_one_le {lam L : ℝ} (h0 : 0 ≤ lam) (hL : lam ≤ L) (hL1 : 1 ≤ L) :
    |lam - 1| ≤ 1 + lam * (1 - 2 / L) := by
  have hLpos : 0 < L := by linarith
  rcases le_or_gt 1 lam with h | h
  · rw [abs_of_nonneg (by linarith)]
    have : lam * (2 / L) ≤ 2 := by
      rw [mul_div_assoc', div_le_iff₀ hLpos]; linarith
    nlinarith
  · rw [abs_of_neg (by linarith)]
    have : lam * (2 / L) ≤ 2 * lam := by
      rw [mul_div_assoc', div_le_iff₀ hLpos]; nlinarith
    nlinarith
theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]; ring
  rw [this]
  have := Real.log_le_sub_one_of_pos hs
  linarith
theorem two_le_log {x : ℝ} (hx : 8 ≤ x) : 2 ≤ Real.log x := by
  rw [show (2 : ℝ) = Real.log (Real.exp 2) by rw [Real.log_exp]]
  apply Real.log_le_log (Real.exp_pos 2)
  have : Real.exp 2 ≤ 2.7182818286 ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 2
  have h2 : (2.7182818286 : ℝ) ^ 2 ≤ 8 := by norm_num
  linarith
theorem A_le (h : Inputs) {n : ℕ} (hn : 1 ≤ n) : A n ≤ 2 * ((n : ℝ) - 1) := by
  by_cases hsmall : n ≤ 2 ^ 20
  · exact h.W n hn hsmall
  push Not at hsmall
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set L := Real.log n with hL
  have hL1 : 1 ≤ L := by
    rw [hL, ← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9
    have : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
    linarith
  have hLpos : 0 < L := by linarith
  -- pointwise bound
  have hA : A n ≤ ((n : ℝ) - 1) + (1 - 2 / L) * Chebyshev.psi n := by
    rw [psi_nat_eq, A, mul_sum]
    have hcard : ((n : ℝ) - 1) = ∑ k ∈ Icc 2 n, (1 : ℝ) := by
      simp only [sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcard, ← sum_add_distrib]
    refine sum_le_sum fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
    have h0 := vonMangoldt_nonneg (n := k)
    have h1 : Λ k ≤ L := (vonMangoldt_le_log).trans
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast hk2))
    have := abs_sub_one_le h0 h1 hL1
    linarith
  have hfac : 0 ≤ 1 - 2 / L ∨ 1 - 2 / L < 0 := le_or_gt _ _
  by_cases hmid : n ≤ 10 ^ 10
  · -- (P): `ψ(n) ≤ n + 0.8 √n`
    have hP := h.P n (by exact_mod_cast (by omega : 1500 ≤ n)) (by exact_mod_cast hmid)
    have hpsi : Chebyshev.psi n ≤ n + 4 / 5 * Real.sqrt n := by
      have := (abs_le.1 hP).2; linarith
    have hs : (1024 : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (by norm_num) hnpos.le]
      have : (2 ^ 20 : ℝ) < n := by exact_mod_cast hsmall
      norm_num at this ⊢; linarith
    have hLs : L ≤ 2 * Real.sqrt n := log_le_two_sqrt hnpos
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt n = n := Real.mul_self_sqrt hnpos.le
    have hpsi0 : 0 ≤ Chebyshev.psi n := Chebyshev.psi_nonneg _
    -- `2n/L ≥ √n ≥ 0.8√n + 1`
    have key : (4 / 5 * Real.sqrt n + 1) * L ≤ 2 * n := by nlinarith
    have hL2 : 2 ≤ L := two_le_log (by exact_mod_cast (by omega : 8 ≤ n))
    have hf0 : 0 ≤ 1 - 2 / L := by rw [sub_nonneg, div_le_one hLpos]; exact hL2
    have : (1 - 2 / L) * Chebyshev.psi n ≤ (1 - 2 / L) * (n + 4 / 5 * Real.sqrt n) :=
      mul_le_mul_of_nonneg_left hpsi hf0
    have e : (1 - 2 / L) * (n + 4 / 5 * Real.sqrt n) =
        n + 4 / 5 * Real.sqrt n - 2 * n / L - 2 * (4 / 5 * Real.sqrt n) / L := by
      field_simp; ring
    have h2 : 4 / 5 * Real.sqrt n + 1 ≤ 2 * n / L := by rw [le_div_iff₀ hLpos]; exact key
    have h3 : 0 ≤ 2 * (4 / 5 * Real.sqrt n) / L := by positivity
    linarith
  · -- (S): `ψ(n) < n + C₅ n/log n`
    push Not at hmid
    have hS := h.S n (le_trans exp22_le (by exact_mod_cast hmid.le))
    have hpsi : Chebyshev.psi n ≤ n + 0.0077629 * n / L := by
      have := (abs_lt.1 hS).2; linarith
    have hLn : L ≤ n := by
      have := Real.log_le_sub_one_of_pos hnpos; linarith
    have hL2 : 2 ≤ L := two_le_log (by exact_mod_cast (by omega : 8 ≤ n))
    have hf0 : 0 ≤ 1 - 2 / L := by rw [sub_nonneg, div_le_one hLpos]; exact hL2
    have : (1 - 2 / L) * Chebyshev.psi n ≤ (1 - 2 / L) * (n + 0.0077629 * n / L) :=
      mul_le_mul_of_nonneg_left hpsi hf0
    have e : (1 - 2 / L) * (n + 0.0077629 * n / L) =
        n - (2 - 0.0077629) * n / L - 2 * (0.0077629 * n / L) / L := by
      field_simp; ring
    have h2 : 1 ≤ (2 - 0.0077629) * n / L := by
      rw [le_div_iff₀ hLpos]; nlinarith
    have h3 : 0 ≤ 2 * (0.0077629 * n / L) / L := by positivity
    linarith
theorem Icc_one_eq_insert {K : ℕ} (hK : 1 ≤ K) : Icc 1 K = insert 1 (Icc 2 K) := by
  ext k; simp only [mem_Icc, mem_insert]; omega
theorem sum_weight_le (h : Inputs) {K : ℕ} (g : ℕ → ℝ)
    (hg : ∀ k, 2 ≤ k → k < K → g (k + 1) ≤ g k) (hgK : 0 ≤ g K) :
    ∑ k ∈ Icc 2 K, |Λ k - 1| * g k ≤ 2 * ∑ k ∈ Icc 2 K, g k := by
  rcases Nat.lt_or_ge K 2 with hK | hK
  · rw [Icc_eq_empty (by omega)]; simp
  set f : ℕ → ℝ := fun k => if 2 ≤ k then |Λ k - 1| else 0 with hf
  set f' : ℕ → ℝ := fun k => if 2 ≤ k then 2 else 0 with hf'
  set g' : ℕ → ℝ := fun k => if 2 ≤ k then g k else g 2 with hg'
  have hsplit : ∀ (u : ℕ → ℝ), (∀ k, k < 2 → u k = 0) →
      ∑ k ∈ Icc 1 K, u k = ∑ k ∈ Icc 2 K, u k := by
    intro u hu
    rw [Icc_one_eq_insert (by omega : 1 ≤ K), sum_insert (by simp), hu 1 (by omega), zero_add]
  have hpart : ∀ i, 1 ≤ i → i ≤ K → ∑ k ∈ Icc 1 i, f k ≤ ∑ k ∈ Icc 1 i, f' k := by
    intro i hi1 hi2
    have e1 : ∑ k ∈ Icc 1 i, f k = A i := by
      rw [A]
      rcases Nat.lt_or_ge i 2 with hi | hi
      · interval_cases i; simp [hf]
      rw [Icc_one_eq_insert (by omega : 1 ≤ i), sum_insert (by simp)]
      simp only [hf, show ¬ (2 ≤ 1) by omega, if_false, zero_add]
      exact sum_congr rfl fun k hk => by rw [if_pos (mem_Icc.1 hk).1]
    have e2 : ∑ k ∈ Icc 1 i, f' k = 2 * ((i : ℝ) - 1) := by
      rcases Nat.lt_or_ge i 2 with hi | hi
      · interval_cases i; simp [hf']
      rw [Icc_one_eq_insert (by omega : 1 ≤ i), sum_insert (by simp)]
      simp only [hf', show ¬ (2 ≤ 1) by omega, if_false, zero_add]
      rw [sum_congr rfl fun k hk => if_pos (mem_Icc.1 hk).1]
      simp only [sum_const, Nat.card_Icc, nsmul_eq_mul]
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e1, e2]; exact A_le h hi1
  have hcmp := abel_compare f f' g' K hpart (by
    intro i hi1 hi2
    simp only [hg']
    rcases Nat.lt_or_ge i 2 with hi | hi
    · have : i = 1 := by omega
      subst this; simp
    · rw [if_pos (by omega), if_pos hi]; exact hg i hi hi2) (by simp only [hg']; rw [if_pos hK]; exact hgK)
  rw [hsplit (fun k => f k * g' k) (fun k hk => by simp [hf, show ¬ 2 ≤ k by omega]),
    hsplit (fun k => f' k * g' k) (fun k hk => by simp [hf', show ¬ 2 ≤ k by omega])] at hcmp
  have e1 : ∑ k ∈ Icc 2 K, f k * g' k = ∑ k ∈ Icc 2 K, |Λ k - 1| * g k :=
    sum_congr rfl fun k hk => by simp [hf, hg', (mem_Icc.1 hk).1]
  have e2 : ∑ k ∈ Icc 2 K, f' k * g' k = 2 * ∑ k ∈ Icc 2 K, g k := by
    rw [mul_sum]; exact sum_congr rfl fun k hk => by simp [hf', hg', (mem_Icc.1 hk).1]
  rw [e1, e2] at hcmp
  exact hcmp
end TernaryGoldbach.RSBounds.Moebius003
end

section
namespace TernaryGoldbach.RSBounds.Moebius003
def Dend : ℕ := 306985 * 10 ^ 64
def Dmid : ℕ := 942467 * 10 ^ 53
structure CellsResult : Prop where
  nuBar : ∀ n : ℕ, X0 ≤ n → n < Dend → |N n| ≤ 0.017 * n
  nuInf : ∀ n : ℕ, Dmid ≤ n → n < Dend → |N n| ≤ 0.014 * n
  mBound : ∀ n : ℕ, X0 ≤ n → n < Dend → |msum n| * Real.log (n + 1) ≤ 0.03
end TernaryGoldbach.RSBounds.Moebius003
end

section
namespace TernaryGoldbach.RSBounds.Moebius003
open ArithmeticFunction Finset Real
theorem one_le_log_of {x : ℝ} (hx : Real.exp 1 ≤ x) : 1 ≤ Real.log x := by
  rw [show (1 : ℝ) = Real.log (Real.exp 1) by rw [Real.log_exp]]
  exact Real.log_le_log (Real.exp_pos 1) hx
theorem div_log_mono {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    a / Real.log a ≤ b / Real.log b := by
  have ha0 : 0 < a := lt_of_lt_of_le (Real.exp_pos 1) ha
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have hla := one_le_log_of ha
  have hlb := one_le_log_of (ha.trans hab)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have h1 : Real.log b ≤ Real.log a + (b / a - 1) := by
    have := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    rw [Real.log_div hb0.ne' ha0.ne'] at this; linarith
  have h2 : a * Real.log b ≤ a * Real.log a + (b - a) := by
    have := mul_le_mul_of_nonneg_left h1 ha0.le
    rw [mul_add, mul_sub, mul_div_cancel₀ _ ha0.ne', mul_one] at this; linarith
  nlinarith
theorem div_log_sq_mono {a b : ℝ} (ha : Real.exp 2 ≤ a) (hab : a ≤ b) :
    a / Real.log a ^ 2 ≤ b / Real.log b ^ 2 := by
  have ha0 : 0 < a := lt_of_lt_of_le (Real.exp_pos 2) ha
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  have hla : 2 ≤ Real.log a := by
    rw [show (2 : ℝ) = Real.log (Real.exp 2) by rw [Real.log_exp]]
    exact Real.log_le_log (Real.exp_pos 2) ha
  set s := Real.log (b / a) with hs
  have hs0 : 0 ≤ s := Real.log_nonneg (by rw [le_div_iff₀ ha0]; linarith)
  have hlb : Real.log b = Real.log a + s := by
    rw [hs, Real.log_div hb0.ne' ha0.ne']; ring
  have hr : b / a = Real.exp s := by rw [hs, Real.exp_log (div_pos hb0 ha0)]
  have hexp := Real.quadratic_le_exp_of_nonneg hs0
  -- `(1 + s/log a)² ≤ (1 + s/2)² ≤ e^s = b/a`
  have hla0 : 0 < Real.log a := by linarith
  have key : (Real.log a + s) ^ 2 ≤ Real.log a ^ 2 * (b / a) := by
    rw [hr]
    have h1 : (Real.log a + s) ^ 2 = Real.log a ^ 2 * (1 + s / Real.log a) ^ 2 := by
      field_simp
    have h2 : (1 + s / Real.log a) ^ 2 ≤ (1 + s / 2) ^ 2 := by
      have : s / Real.log a ≤ s / 2 := div_le_div_of_nonneg_left hs0 (by norm_num) hla
      have : 0 ≤ s / Real.log a := div_nonneg hs0 hla0.le
      nlinarith
    have h3 : (1 + s / 2) ^ 2 ≤ Real.exp s := by nlinarith
    rw [h1]
    exact mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by rw [hlb]; positivity), hlb]
  have := mul_le_mul_of_nonneg_left key ha0.le
  calc a * (Real.log a + s) ^ 2 ≤ a * (Real.log a ^ 2 * (b / a)) := this
    _ = b * Real.log a ^ 2 := by field_simp
theorem log_div_anti {x y : ℝ} (hx : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    Real.log y / y ≤ Real.log x / x := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  have hlx := one_le_log_of hx
  rw [div_le_div_iff₀ hy0 hx0]
  have h1 : Real.log y ≤ Real.log x + (y / x - 1) := by
    have := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    rw [Real.log_div hy0.ne' hx0.ne'] at this; linarith
  have h2 : x * Real.log y ≤ x * Real.log x + (y - x) := by
    have := mul_le_mul_of_nonneg_left h1 hx0.le
    rw [mul_add, mul_sub, mul_div_cancel₀ _ hx0.ne', mul_one] at this; linarith
  nlinarith
theorem M_tail (h : Inputs) {D : ℕ} (hN : ∀ t : ℕ, X0 ≤ t → t < D → |N t| ≤ 0.017 * t)
    {u : ℕ} (hu1 : X0 ≤ u) (hu2 : u ≤ D) :
    |M u| ≤ C0B + |N u| / Real.log u + 0.017 * lam0 * u / Real.log u ^ 2 := by
  have h1 := abs_M_le_of_N hu1
  have hC := abs_C0_le_C0B h
  have h2 : Iint X0 u ≤ 0.017 * ∑ t ∈ Ico X0 u, 1 / Real.log t ^ 2 := by
    unfold Iint
    rw [mul_sum]
    refine sum_le_sum fun t ht => ?_
    obtain ⟨ht1, ht2⟩ := mem_Ico.1 ht
    have ht2' : 2 ≤ t := by unfold X0 at ht1; omega
    have hd := inv_log_sub_nonneg ht2'
    have hb := hN t ht1 (lt_of_lt_of_le ht2 hu2)
    have hm := mul_inv_log_sub_le ht2'
    calc |N t| * (1 / Real.log t - 1 / Real.log (t + 1)) ≤ 0.017 * t * (1 / Real.log t - 1 / Real.log (t + 1)) :=
          mul_le_mul_of_nonneg_right hb hd
      _ = 0.017 * (t * (1 / Real.log t - 1 / Real.log (t + 1))) := by ring
      _ ≤ 0.017 * (1 / Real.log t ^ 2) := by gcongr
  have h3 := sum_inv_log_sq_le hu1
  have : 0.017 * ∑ t ∈ Ico X0 u, 1 / Real.log t ^ 2 ≤ 0.017 * (lam0 * u / Real.log u ^ 2) :=
    mul_le_mul_of_nonneg_left h3 (by norm_num)
  have e : 0.017 * (lam0 * u / Real.log u ^ 2) = 0.017 * lam0 * u / Real.log u ^ 2 := by ring
  linarith
theorem log_one_add_ge {v : ℝ} (hv : 0 ≤ v) : 2 * v / (2 + v) ≤ Real.log (1 + v) := by
  set t : ℝ := v / (2 + v)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hs := LogCert.hasSum_atanh ht0 ht1
  have := sum_le_hasSum (range 1) (fun k _ => by positivity) hs
  simp at this
  have e : (1 + t) / (1 - t) = 1 + v := by simp only [t]; field_simp; ring
  rw [e] at this
  calc 2 * v / (2 + v) = 2 * t := by simp only [t]; ring
    _ ≤ _ := by linarith
theorem log_k_bounds {k : ℕ} (hk : 2 ≤ k) :
    2 / (2 * (k : ℝ) - 1) ≤ Real.log k - Real.log ((k : ℝ) - 1) ∧
      Real.log k - Real.log ((k : ℝ) - 1) ≤ 1 / ((k : ℝ) - 1) := by
  have hk1 : 1 ≤ k - 1 := by omega
  have e1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have e2 : (((k - 1 : ℕ) : ℝ) + 1) = k := by rw [e1]; ring
  have hlog := log_succ_sub_log (n := k - 1) hk1
  rw [e2, e1] at hlog
  rw [hlog]
  constructor
  · have := two_div_le_log (k - 1) hk1
    rw [e1] at this
    calc 2 / (2 * (k : ℝ) - 1) = 2 / (2 * ((k : ℝ) - 1) + 1) := by ring_nf
      _ ≤ _ := this
  · have := log_one_add_inv_le (k - 1) hk1
    rw [e1] at this; exact this
theorem inv_klog_le {D : ℝ} {k : ℕ} (hk : 2 ≤ k) (hD : (k : ℝ) < D)
    (hB : 2 ≤ Real.log (D / k)) :
    1 / (k * Real.log (D / k)) ≤
      Real.log (Real.log (D / ((k : ℝ) - 1))) - Real.log (Real.log (D / k)) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hDpos : 0 < D := by linarith
  set B := Real.log (D / k)
  set Δ := Real.log k - Real.log ((k : ℝ) - 1)
  obtain ⟨hΔ1, hΔ2⟩ := log_k_bounds hk
  have hA : Real.log (D / ((k : ℝ) - 1)) = B + Δ := by
    simp only [B, Δ]
    rw [Real.log_div hDpos.ne' (by linarith), Real.log_div hDpos.ne' (by linarith)]; ring
  have hB0 : 0 < B := by linarith
  have hΔ0 : 0 ≤ Δ := le_trans (div_nonneg (by norm_num) (by linarith)) hΔ1
  rw [hA, ← Real.log_div (by linarith) hB0.ne']
  have e : (B + Δ) / B = 1 + Δ / B := by field_simp
  rw [e]
  have h1 := log_one_add_ge (div_nonneg hΔ0 hB0.le)
  refine le_trans ?_ h1
  -- `1/(kB) ≤ 2(Δ/B)/(2 + Δ/B) = 2Δ/(2B + Δ)`
  have e2 : 2 * (Δ / B) / (2 + Δ / B) = 2 * Δ / (2 * B + Δ) := by field_simp
  rw [e2, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  -- `2B + Δ ≤ 2 k B Δ`
  have hkΔ : 1 / (2 * (k : ℝ) - 1) ≤ k * Δ - 1 := by
    have := mul_le_mul_of_nonneg_left hΔ1 (by positivity : (0 : ℝ) ≤ k)
    have hk2 : (2 : ℝ) * k - 1 ≠ 0 := by linarith
    have e3 : (k : ℝ) * (2 / (2 * k - 1)) - 1 = 1 / (2 * k - 1) := by
      rw [eq_div_iff hk2, sub_mul, mul_assoc, div_mul_cancel₀ _ hk2]; ring
    linarith
  have hΔ3 : Δ ≤ 2 * B / (2 * (k : ℝ) - 1) := by
    refine hΔ2.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have : Δ ≤ 2 * B * (k * Δ - 1) := by
    calc Δ ≤ 2 * B / (2 * (k : ℝ) - 1) := hΔ3
      _ = 2 * B * (1 / (2 * (k : ℝ) - 1)) := by ring
      _ ≤ 2 * B * (k * Δ - 1) := by gcongr
  nlinarith
theorem inv_klog_sq_le {D : ℝ} {k : ℕ} (hk : 2 ≤ k) (hD : (k : ℝ) < D)
    (hB : 4 ≤ Real.log (D / k)) :
    1 / (k * Real.log (D / k) ^ 2) ≤ 1 / Real.log (D / k) - 1 / Real.log (D / ((k : ℝ) - 1)) := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hDpos : 0 < D := by linarith
  set B := Real.log (D / k)
  set Δ := Real.log k - Real.log ((k : ℝ) - 1)
  obtain ⟨hΔ1, hΔ2⟩ := log_k_bounds hk
  have hA : Real.log (D / ((k : ℝ) - 1)) = B + Δ := by
    simp only [B, Δ]
    rw [Real.log_div hDpos.ne' (by linarith), Real.log_div hDpos.ne' (by linarith)]; ring
  have hB0 : 0 < B := by linarith
  have hΔ0 : 0 ≤ Δ := le_trans (div_nonneg (by norm_num) (by linarith)) hΔ1
  rw [hA, div_sub_div _ _ hB0.ne' (by linarith), div_le_div_iff₀ (by positivity) (by positivity)]
  have hkΔ : 1 / (2 * (k : ℝ) - 1) ≤ k * Δ - 1 := by
    have := mul_le_mul_of_nonneg_left hΔ1 (by positivity : (0 : ℝ) ≤ k)
    have hk2 : (2 : ℝ) * k - 1 ≠ 0 := by linarith
    have e3 : (k : ℝ) * (2 / (2 * k - 1)) - 1 = 1 / (2 * k - 1) := by
      rw [eq_div_iff hk2, sub_mul, mul_assoc, div_mul_cancel₀ _ hk2]; ring
    linarith
  have hΔ3 : Δ ≤ B / (2 * (k : ℝ) - 1) := by
    refine hΔ2.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have : Δ ≤ B * (k * Δ - 1) := by
    calc Δ ≤ B / (2 * (k : ℝ) - 1) := hΔ3
      _ = B * (1 / (2 * (k : ℝ) - 1)) := by ring
      _ ≤ B * (k * Δ - 1) := by gcongr
  nlinarith
theorem sum_inv_klog_le {D : ℝ} {Y : ℕ} (hY : 2 ≤ Y) (hYD : (Y : ℝ) < D)
    (hB : 4 ≤ Real.log (D / Y)) :
    ∑ k ∈ Icc 2 Y, 1 / (k * Real.log (D / k)) ≤
      Real.log (Real.log D) - Real.log (Real.log (D / Y)) := by
  induction Y, hY using Nat.le_induction with
  | base =>
    simp only [Icc_self, sum_singleton]
    have := inv_klog_le (D := D) (k := 2) le_rfl (by exact_mod_cast hYD) (by linarith)
    norm_num at this ⊢; exact this
  | succ Y hY ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hYD' : (Y : ℝ) < D := by push_cast at hYD; linarith
    have hDpos : 0 < D := by linarith [(by exact_mod_cast (by omega : 0 < Y) : (0 : ℝ) < Y)]
    have hBY : 4 ≤ Real.log (D / Y) := by
      refine hB.trans (Real.log_le_log (by positivity) ?_)
      apply div_le_div_of_nonneg_left hDpos.le (by exact_mod_cast (by omega : 0 < Y)); push_cast; linarith
    have := inv_klog_le (D := D) (k := Y + 1) (by omega) hYD (by linarith)
    push_cast at this ⊢
    rw [add_sub_cancel_right] at this
    linarith [ih hYD' hBY]
theorem sum_inv_klog_sq_le {D : ℝ} {Y : ℕ} (hY : 2 ≤ Y) (hYD : (Y : ℝ) < D)
    (hB : 4 ≤ Real.log (D / Y)) :
    ∑ k ∈ Icc 2 Y, 1 / (k * Real.log (D / k) ^ 2) ≤ 1 / Real.log (D / Y) - 1 / Real.log D := by
  induction Y, hY using Nat.le_induction with
  | base =>
    simp only [Icc_self, sum_singleton]
    have := inv_klog_sq_le (D := D) (k := 2) le_rfl (by exact_mod_cast hYD) hB
    norm_num at this ⊢; exact this
  | succ Y hY ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hYD' : (Y : ℝ) < D := by push_cast at hYD; linarith
    have hDpos : 0 < D := by linarith [(by exact_mod_cast (by omega : 0 < Y) : (0 : ℝ) < Y)]
    have hBY : 4 ≤ Real.log (D / Y) := by
      refine hB.trans (Real.log_le_log (by positivity) ?_)
      apply div_le_div_of_nonneg_left hDpos.le (by exact_mod_cast (by omega : 0 < Y)); push_cast; linarith
    have := inv_klog_sq_le (D := D) (k := Y + 1) (by omega) hYD hB
    push_cast at this ⊢
    rw [add_sub_cancel_right] at this
    linarith [ih hYD' hBY]
end TernaryGoldbach.RSBounds.Moebius003
end

section
namespace TernaryGoldbach.RSBounds.Moebius003
open ArithmeticFunction Finset Real
def ghLookup (N : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  if N = 1 then some (0, 0, 0, 0) else
  match LambdaInputs.ghTable.find? (fun r => r.N == N) with
  | some r => some (r.gLo, r.gHi, r.hLo, r.hHi)
  | none => none
theorem G_one : LambdaInputs.G 1 = 0 := by simp [LambdaInputs.G]
theorem H_one : LambdaInputs.H 1 = 0 := by simp [LambdaInputs.H]
theorem ghLookup_sound (h : Inputs) {N gl gh hl hh : ℕ}
    (hL : ghLookup N = some (gl, gh, hl, hh)) :
    (gl : ℝ) / 10 ^ 6 ≤ LambdaInputs.G N ∧ LambdaInputs.G N ≤ (gh : ℝ) / 10 ^ 6 ∧
      (hl : ℝ) / 10 ^ 6 ≤ LambdaInputs.H N ∧ LambdaInputs.H N ≤ (hh : ℝ) / 10 ^ 6 := by
  unfold ghLookup at hL
  split_ifs at hL with h1
  · subst h1
    simp only [Option.some.injEq, Prod.mk.injEq] at hL
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hL
    simp [G_one, H_one]
  · split at hL
    · rename_i r hr
      simp only [Option.some.injEq, Prod.mk.injEq] at hL
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hL
      have hmem := List.mem_of_find?_eq_some hr
      have hN : r.N = N := by
        have := List.find?_some hr; simpa using this
      have := h.GH r hmem
      rw [hN] at this
      exact this
    · simp at hL
theorem G_sub {α β : ℕ} (h1 : 1 ≤ α) (h2 : α ≤ β) :
    LambdaInputs.G β - LambdaInputs.G α = ∑ k ∈ Ioc α β, |Λ k - 1| / k := by
  unfold LambdaInputs.G
  have e : ∀ n, Icc 2 n = Ioc 1 n := fun n => by ext; simp; omega
  rw [e, e, ← sum_Ioc_consecutive _ h1 h2]; ring
theorem H_sub {α β : ℕ} (h1 : 1 ≤ α) (h2 : α ≤ β) :
    LambdaInputs.H β - LambdaInputs.H α = ∑ k ∈ Ioc α β, |Λ k - 1| / Real.sqrt k := by
  unfold LambdaInputs.H
  have e : ∀ n, Icc 2 n = Ioc 1 n := fun n => by ext; simp; omega
  rw [e, e, ← sum_Ioc_consecutive _ h1 h2]; ring
abbrev CellRec := ℕ × ℕ × ℚ
def etaMax : List CellRec → ℕ → ℕ → ℚ
  | [], _, _ => 0
  | (a, b, e) :: rest, lo, hi =>
    if b ≤ lo then 0 else if a ≤ hi then max e (etaMax rest lo hi) else etaMax rest lo hi
def ProfileOK (prev : List CellRec) (D : ℕ) : Prop :=
  (∀ c ∈ prev, ∀ u : ℕ, c.1 ≤ u → u < c.2.1 → |M u| ≤ (c.2.2 : ℝ) * u) ∧
  (∀ u : ℕ, X0 ≤ u → u < D → ∃ c ∈ prev, c.1 ≤ u ∧ u < c.2.1) ∧
  prev.Pairwise (fun x z => z.2.1 ≤ x.1) ∧ (∀ c ∈ prev, c.1 ≤ c.2.1)
theorem etaMax_nonneg : ∀ (prev : List CellRec) (lo hi : ℕ), 0 ≤ etaMax prev lo hi
  | [], _, _ => le_rfl
  | (a, b, e) :: rest, lo, hi => by
    unfold etaMax
    split_ifs
    · exact le_rfl
    · exact le_max_of_le_right (etaMax_nonneg rest lo hi)
    · exact etaMax_nonneg rest lo hi
theorem etaMax_ge : ∀ (prev : List CellRec) (lo hi : ℕ),
    prev.Pairwise (fun x z => z.2.1 ≤ x.1) → (∀ c ∈ prev, c.1 ≤ c.2.1) →
    ∀ (c : CellRec), c ∈ prev → c.1 ≤ hi → lo < c.2.1 → c.2.2 ≤ etaMax prev lo hi
  | [], _, _, _, _, _, hc, _, _ => by simp at hc
  | (a, b, e) :: rest, lo, hi, hpw, hwf, c, hc, h1, h2 => by
    unfold etaMax
    rw [List.pairwise_cons] at hpw
    have hab : a ≤ b := hwf (a, b, e) List.mem_cons_self
    rcases List.mem_cons.1 hc with rfl | hc'
    · rw [if_neg (by simp only at h2; omega), if_pos h1]; exact le_max_left _ _
    · have hcb : c.2.1 ≤ a := hpw.1 c hc'
      have := etaMax_ge rest lo hi hpw.2 (fun d hd => hwf d (List.mem_cons_of_mem _ hd)) c hc' h1 h2
      split_ifs with hb
      · exfalso; omega
      · exact le_max_of_le_right this
      · exact this
theorem M_le_etaMax {prev : List CellRec} {D : ℕ} (hP : ProfileOK prev D) {lo hi u : ℕ}
    (hlo : lo ≤ u) (hhi : u ≤ hi) (hX : X0 ≤ u) (hD : u < D) :
    |M u| ≤ (etaMax prev lo hi : ℝ) * u := by
  obtain ⟨c, hc, h1, h2⟩ := hP.2.1 u hX hD
  have hb := hP.1 c hc u h1 h2
  have hge := etaMax_ge prev lo hi hP.2.2.1 hP.2.2.2 c hc (le_trans h1 hhi) (lt_of_le_of_lt hlo h2)
  calc |M u| ≤ (c.2.2 : ℝ) * u := hb
    _ ≤ (etaMax prev lo hi : ℝ) * u := by gcongr
def cMq : ℚ := 571 / 1000
theorem cM_eq : cM = (cMq : ℝ) := by unfold cM cMq; norm_num
def blockW (prev : List CellRec) (Dlo Dhi : ℕ) (sD : ℚ) (α β : ℕ) : Option ℚ :=
  match ghLookup α, ghLookup β with
  | some (glα, _, hlα, _), some (_, ghβ, _, hhβ) =>
    some ((if Dlo / β ≤ X0 then cMq * (((hhβ : ℚ) - hlα) / 10 ^ 6) / sD else 0) +
      (if X0 < (Dhi - 1) / max (α + 1) 2 then
        etaMax prev (max (Dlo / β) (X0 + 1)) ((Dhi - 1) / max (α + 1) 2) * (((ghβ : ℚ) - glα) / 10 ^ 6)
      else 0))
  | _, _ => none
theorem sqrt_div_le {D k : ℕ} (hk : 0 < k) : Real.sqrt ((D / k : ℕ) : ℝ) ≤ Real.sqrt D / Real.sqrt k := by
  rw [← Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ k)]
  exact Real.sqrt_le_sqrt Nat.cast_div_le
theorem block_bound (h : Inputs) {prev : List CellRec} {Dlo Dhi D α β : ℕ} {sD w : ℚ}
    (hP : ProfileOK prev Dlo) (hX0 : X0 ≤ Dlo) (h2D : Dhi ≤ 2 * Dlo)
    (hβ33 : 33 * β ≤ Dlo) (hα : 1 ≤ α) (hαβ : α < β)
    (hD1 : Dlo ≤ D) (hD2 : D < Dhi) (hsD0 : 0 < sD) (hsD : (sD : ℝ) ≤ Real.sqrt Dlo)
    (hw : blockW prev Dlo Dhi sD α β = some w) :
    ∑ k ∈ Ioc α β, |Λ k - 1| * |M (D / k)| ≤ D * (w : ℝ) := by
  unfold blockW at hw
  split at hw
  · rename_i glα _x1 hlα _x2 _x3 ghβ _x4 hhβ hα' hβ'
    simp only [Option.some.injEq] at hw
    subst hw
    obtain ⟨hGα, -, hHα, -⟩ := ghLookup_sound h hα'
    obtain ⟨-, hGβ, -, hHβ⟩ := ghLookup_sound h hβ'
    set lo := Dlo / β
    set hi := (Dhi - 1) / max (α + 1) 2
    set ηs := etaMax prev (max lo (X0 + 1)) hi
    have hηs0 : (0 : ℝ) ≤ ηs := by exact_mod_cast etaMax_nonneg _ _ _
    have hDpos : (0 : ℝ) < D := by exact_mod_cast (by unfold X0 at hX0; omega : 0 < D)
    have hDlopos : (0 : ℝ) < Dlo := by exact_mod_cast (by unfold X0 at hX0; omega : 0 < Dlo)
    have hsDlo : 0 < Real.sqrt Dlo := Real.sqrt_pos.2 hDlopos
    have hsDD : Real.sqrt Dlo ≤ Real.sqrt D := Real.sqrt_le_sqrt (by exact_mod_cast hD1)
    have hsqD : Real.sqrt (D : ℝ) * Real.sqrt D = D := Real.mul_self_sqrt hDpos.le
    set fLo : ℝ := if lo ≤ X0 then 1 else 0
    set fHi : ℝ := if X0 < hi then 1 else 0
    have hfLo0 : 0 ≤ fLo := by simp only [fLo]; split_ifs <;> norm_num
    have hfHi0 : 0 ≤ fHi := by simp only [fHi]; split_ifs <;> norm_num
    -- the per-`k` bound
    have hpt : ∀ k ∈ Ioc α β, |Λ k - 1| * |M (D / k)| ≤
        D * (fLo * (cM * (|Λ k - 1| / Real.sqrt k) / Real.sqrt Dlo) + fHi * (ηs * (|Λ k - 1| / k))) := by
      intro k hk
      obtain ⟨hk1, hk2⟩ := mem_Ioc.1 hk
      have hkpos : 0 < k := by omega
      have hk' : (0 : ℝ) < k := by exact_mod_cast hkpos
      have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk'
      have ha0 : 0 ≤ |Λ k - 1| := abs_nonneg _
      set u := D / k with hu
      have hulo : lo ≤ u := Nat.div_le_div hD1 hk2 (by omega)
      have huhi : u ≤ hi := Nat.div_le_div (by omega) (by omega) (by omega)
      have hu33 : 33 ≤ u := le_trans ((Nat.le_div_iff_mul_le (by omega)).2 (by linarith)) hulo
      have huDlo : u < Dlo := by
        have : u ≤ D / 2 := Nat.div_le_div_left (by omega) (by omega)
        omega
      have hureal : (u : ℝ) ≤ D / k := by rw [hu]; exact Nat.cast_div_le
      rcases le_or_gt u X0 with hX | hX
      · -- `(M)` applies
        have hfLo : fLo = 1 := by simp only [fLo]; rw [if_pos (le_trans hulo hX)]
        have hM := abs_M_le_sqrt h hu33 hX
        have hsu := sqrt_div_le (D := D) hkpos
        rw [← hu] at hsu
        have hcM : (0 : ℝ) ≤ cM := by unfold cM; norm_num
        have h1 : |Λ k - 1| * |M u| ≤ |Λ k - 1| * (cM * (Real.sqrt D / Real.sqrt k)) :=
          mul_le_mul_of_nonneg_left (hM.trans (mul_le_mul_of_nonneg_left hsu hcM)) ha0
        have h2 : |Λ k - 1| * (cM * (Real.sqrt D / Real.sqrt k)) ≤
            D * (cM * (|Λ k - 1| / Real.sqrt k) / Real.sqrt Dlo) := by
          rw [show D * (cM * (|Λ k - 1| / Real.sqrt k) / Real.sqrt Dlo) =
            |Λ k - 1| * (cM * ((D / Real.sqrt Dlo) / Real.sqrt k)) by ring]
          gcongr
          rw [le_div_iff₀ hsDlo]
          nlinarith
        have h3 : 0 ≤ D * (fHi * (ηs * (|Λ k - 1| / k))) := by positivity
        rw [hfLo, one_mul]
        nlinarith
      · -- an earlier cell
        have hfHi : fHi = 1 := by simp only [fHi]; rw [if_pos (lt_of_lt_of_le hX huhi)]
        have hM := M_le_etaMax hP (lo := max lo (X0 + 1)) (hi := hi) (max_le hulo hX) huhi hX.le huDlo
        have h1 : |Λ k - 1| * |M u| ≤ |Λ k - 1| * (ηs * (D / k)) :=
          mul_le_mul_of_nonneg_left (hM.trans (mul_le_mul_of_nonneg_left hureal hηs0)) ha0
        have h2 : |Λ k - 1| * (ηs * (D / k)) = D * (ηs * (|Λ k - 1| / k)) := by ring
        have hcM : (0 : ℝ) ≤ cM := by unfold cM; norm_num
        have h3 : 0 ≤ D * (fLo * (cM * (|Λ k - 1| / Real.sqrt k) / Real.sqrt Dlo)) := by positivity
        rw [hfHi, one_mul]
        linarith
    refine (sum_le_sum hpt).trans ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div, ← mul_sum, ← mul_sum,
      ← H_sub hα hαβ.le, ← G_sub hα hαβ.le]
    apply mul_le_mul_of_nonneg_left _ hDpos.le
    have hHd : LambdaInputs.H β - LambdaInputs.H α ≤ ((hhβ : ℝ) - hlα) / 10 ^ 6 := by
      rw [sub_div]; linarith
    have hGd : LambdaInputs.G β - LambdaInputs.G α ≤ ((ghβ : ℝ) - glα) / 10 ^ 6 := by
      rw [sub_div]; linarith
    have hHd0 : 0 ≤ LambdaInputs.H β - LambdaInputs.H α := by
      rw [H_sub hα hαβ.le]; exact sum_nonneg fun k _ => by positivity
    have hGd0 : 0 ≤ LambdaInputs.G β - LambdaInputs.G α := by
      rw [G_sub hα hαβ.le]; exact sum_nonneg fun k _ => by positivity
    have hcM : (0 : ℝ) ≤ cM := by unfold cM; norm_num
    have hsD0' : (0 : ℝ) < sD := by exact_mod_cast hsD0
    rw [Rat.cast_add]
    apply add_le_add
    · simp only [fLo]
      split_ifs
      · push_cast
        rw [one_mul, ← cM_eq]
        calc cM * (LambdaInputs.H β - LambdaInputs.H α) / Real.sqrt Dlo
            ≤ cM * (((hhβ : ℝ) - hlα) / 10 ^ 6) / Real.sqrt Dlo := by gcongr
          _ ≤ cM * (((hhβ : ℝ) - hlα) / 10 ^ 6) / sD := by
            apply div_le_div_of_nonneg_left _ hsD0' hsD
            exact mul_nonneg hcM (le_trans hHd0 hHd)
      · simp
    · simp only [fHi]
      split_ifs
      · push_cast
        rw [one_mul]; gcongr
      · simp
  · simp at hw
def ksumW (prev : List CellRec) (Dlo Dhi : ℕ) (sD : ℚ) : ℕ → List ℕ → Option ℚ
  | _, [] => some 0
  | α, β :: rest =>
    match blockW prev Dlo Dhi sD α β, ksumW prev Dlo Dhi sD β rest with
    | some w, some r => if α < β ∧ 33 * β ≤ Dlo then some (w + r) else none
    | _, _ => none
def endOf : ℕ → List ℕ → ℕ
  | α, [] => α
  | _, β :: rest => endOf β rest
theorem le_endOf : ∀ (α : ℕ) (bs : List ℕ) (K : ℚ) (prev : List CellRec) (Dlo Dhi : ℕ) (sD : ℚ),
    ksumW prev Dlo Dhi sD α bs = some K → α ≤ endOf α bs
  | _, [], _, _, _, _, _, _ => le_rfl
  | α, β :: rest, K, prev, Dlo, Dhi, sD, hK => by
    unfold ksumW at hK
    split at hK
    · rename_i w r _ hr
      split_ifs at hK with hc
      exact le_trans hc.1.le (le_endOf β rest r prev Dlo Dhi sD hr)
    · simp at hK
theorem ksum_bound (h : Inputs) {prev : List CellRec} {Dlo Dhi D : ℕ} {sD : ℚ}
    (hP : ProfileOK prev Dlo) (hX0 : X0 ≤ Dlo) (h2D : Dhi ≤ 2 * Dlo)
    (hD1 : Dlo ≤ D) (hD2 : D < Dhi) (hsD0 : 0 < sD) (hsD : (sD : ℝ) ≤ Real.sqrt Dlo) :
    ∀ (α : ℕ) (bs : List ℕ) (K : ℚ), 1 ≤ α → ksumW prev Dlo Dhi sD α bs = some K →
      ∑ k ∈ Ioc α (endOf α bs), |Λ k - 1| * |M (D / k)| ≤ D * (K : ℝ)
  | α, [], K, _, hK => by
    simp only [ksumW, Option.some.injEq] at hK; subst hK; simp [endOf]
  | α, β :: rest, K, hα, hK => by
    unfold ksumW at hK
    split at hK
    · rename_i w r hw hr
      split_ifs at hK with hc
      simp only [Option.some.injEq] at hK
      subst hK
      have h1 := block_bound h hP hX0 h2D hc.2 hα hc.1 hD1 hD2 hsD0 hsD hw
      have h2 := ksum_bound h hP hX0 h2D hD1 hD2 hsD0 hsD β rest r (by omega) hr
      have hle := le_endOf β rest r prev Dlo Dhi sD hr
      simp only [endOf]
      rw [← sum_Ioc_consecutive _ hc.1.le hle]
      push_cast
      linarith
    · simp at hK
def rhoW (prev : List CellRec) (Dlo Dhi y : ℕ) (sD sy : ℚ) : ℚ :=
  (if Dlo / y ≤ X0 then 4 / 5 * cMq / sD else 0) +
    (if X0 < (Dhi - 1) / y then 4 / 5 * etaMax prev (max (Dlo / y) (X0 + 1)) ((Dhi - 1) / y) / sy
    else 0)
theorem rho_y_bound (h : Inputs) {prev : List CellRec} {Dlo Dhi D y : ℕ} {sD sy : ℚ}
    (hP : ProfileOK prev Dlo) (hX0 : X0 ≤ Dlo) (h2D : Dhi ≤ 2 * Dlo)
    (hy1 : 1500 ≤ y) (hy2 : y ≤ 2 ^ 20) (hy33 : 33 * y ≤ Dlo)
    (hD1 : Dlo ≤ D) (hD2 : D < Dhi)
    (hsD0 : 0 < sD) (hsD : (sD : ℝ) ≤ Real.sqrt Dlo) (hsy0 : 0 < sy) (hsy : (sy : ℝ) ≤ Real.sqrt y) :
    |ρ y| * |M (D / y)| ≤ D * (rhoW prev Dlo Dhi y sD sy : ℝ) := by
  have hρ := rho_P_nat h hy1 (by omega)
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by unfold X0 at hX0; omega : 0 < D)
  have hDlopos : (0 : ℝ) < Dlo := by exact_mod_cast (by unfold X0 at hX0; omega : 0 < Dlo)
  have hypos : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  have hsy' : 0 < Real.sqrt y := Real.sqrt_pos.2 hypos
  have hsDlo : 0 < Real.sqrt Dlo := Real.sqrt_pos.2 hDlopos
  have hsDD : Real.sqrt Dlo ≤ Real.sqrt D := Real.sqrt_le_sqrt (by exact_mod_cast hD1)
  have hsqD : Real.sqrt (D : ℝ) * Real.sqrt D = D := Real.mul_self_sqrt hDpos.le
  have hsqy : Real.sqrt (y : ℝ) * Real.sqrt y = y := Real.mul_self_sqrt hypos.le
  set u := D / y with hu
  set lo := Dlo / y
  set hi := (Dhi - 1) / y
  set ηs := etaMax prev (max lo (X0 + 1)) hi
  have hηs0 : (0 : ℝ) ≤ ηs := by exact_mod_cast etaMax_nonneg _ _ _
  have hulo : lo ≤ u := Nat.div_le_div_right hD1
  have huhi : u ≤ hi := Nat.div_le_div_right (by omega)
  have hu33 : 33 ≤ u := le_trans ((Nat.le_div_iff_mul_le (by omega)).2 (by linarith)) hulo
  have huDlo : u < Dlo := by
    have : u ≤ D / 2 := Nat.div_le_div_left (by omega) (by omega)
    omega
  have hureal : (u : ℝ) ≤ D / y := by rw [hu]; exact Nat.cast_div_le
  have hcM : (0 : ℝ) ≤ cM := by unfold cM; norm_num
  have hsD0' : (0 : ℝ) < sD := by exact_mod_cast hsD0
  have hsy0' : (0 : ℝ) < sy := by exact_mod_cast hsy0
  have hA' : (0 : ℝ) ≤ ((if lo ≤ X0 then 4 / 5 * cMq / sD else 0 : ℚ) : ℝ) := by
    split_ifs
    · push_cast; exact div_nonneg (by unfold cMq; norm_num) hsD0'.le
    · simp
  have hB' : (0 : ℝ) ≤ ((if X0 < hi then 4 / 5 * ηs / sy else 0 : ℚ) : ℝ) := by
    split_ifs
    · push_cast; positivity
    · simp
  unfold rhoW
  rw [Rat.cast_add]
  rcases le_or_gt u X0 with hX | hX
  · have hM := abs_M_le_sqrt h hu33 hX
    have hsu := sqrt_div_le (D := D) (k := y) (by omega)
    rw [← hu] at hsu
    have hlo : lo ≤ X0 := le_trans hulo hX
    have hAv : ((if lo ≤ X0 then 4 / 5 * cMq / sD else 0 : ℚ) : ℝ) = 4 / 5 * cM / sD := by
      rw [if_pos hlo, cM_eq]; push_cast; ring
    rw [hAv] at hA'
    rw [show (if Dlo / y ≤ X0 then 4 / 5 * cMq / sD else 0 : ℚ) =
      (if lo ≤ X0 then 4 / 5 * cMq / sD else 0 : ℚ) from rfl, hAv]
    have h1 : |ρ y| * |M u| ≤ 0.8 * Real.sqrt y * (cM * (Real.sqrt D / Real.sqrt y)) :=
      mul_le_mul hρ (hM.trans (mul_le_mul_of_nonneg_left hsu hcM)) (abs_nonneg _) (by positivity)
    have h2 : 0.8 * Real.sqrt y * (cM * (Real.sqrt D / Real.sqrt y)) = 0.8 * cM * Real.sqrt D := by
      field_simp
    have h3 : 0.8 * cM * Real.sqrt D ≤ D * (4 / 5 * cM / sD) := by
      rw [mul_div_assoc', le_div_iff₀ hsD0']
      have : Real.sqrt D * sD ≤ D := by
        calc Real.sqrt D * sD ≤ Real.sqrt D * Real.sqrt D :=
              mul_le_mul_of_nonneg_left (hsD.trans hsDD) (Real.sqrt_nonneg _)
          _ = D := hsqD
      nlinarith
    have : (0 : ℝ) ≤ D * ((if X0 < hi then 4 / 5 * ηs / sy else 0 : ℚ) : ℝ) := by positivity
    nlinarith
  · have hhi : X0 < hi := lt_of_lt_of_le hX huhi
    have hBv : ((if X0 < hi then 4 / 5 * ηs / sy else 0 : ℚ) : ℝ) = 4 / 5 * ηs / sy := by
      rw [if_pos hhi]; push_cast; ring
    rw [show (if X0 < (Dhi - 1) / y then 4 / 5 * etaMax prev (max (Dlo / y) (X0 + 1)) ((Dhi - 1) / y) / sy else 0 : ℚ) =
      (if X0 < hi then 4 / 5 * ηs / sy else 0 : ℚ) from rfl, hBv]
    have hM := M_le_etaMax hP (lo := max lo (X0 + 1)) (hi := hi) (max_le hulo hX) huhi hX.le huDlo
    have h1 : |ρ y| * |M u| ≤ 0.8 * Real.sqrt y * (ηs * (D / y)) :=
      mul_le_mul hρ (hM.trans (mul_le_mul_of_nonneg_left hureal hηs0)) (abs_nonneg _) (by positivity)
    have e : Real.sqrt (y : ℝ) * (1 / y) = 1 / Real.sqrt y := by
      rw [mul_one_div, div_eq_div_iff hypos.ne' hsy'.ne', one_mul, hsqy]
    have h2 : 0.8 * Real.sqrt y * (ηs * (D / y)) = D * (4 / 5 * ηs / Real.sqrt y) := by
      have : 0.8 * Real.sqrt y * (ηs * (D / y)) = 0.8 * ηs * D * (Real.sqrt (y : ℝ) * (1 / y)) := by ring
      rw [this, e]; ring
    have h3 : D * (4 / 5 * (ηs : ℝ) / Real.sqrt y) ≤ D * (4 / 5 * ηs / sy) := by
      gcongr
    have : (0 : ℝ) ≤ D * ((if lo ≤ X0 then 4 / 5 * cMq / sD else 0 : ℚ) : ℝ) := by positivity
    nlinarith
end TernaryGoldbach.RSBounds.Moebius003
end

section
namespace TernaryGoldbach.RSBounds.Moebius003
open ArithmeticFunction Finset Real
open scoped ArithmeticFunction.Moebius
def noSqDivFrom (n : ℕ) : ℕ → ℕ → Bool
  | 0, d => decide (n < d * d)
  | f + 1, d => if n < d * d then true else if n % (d * d) = 0 then false else noSqDivFrom n f (d + 1)
def sqf (n : ℕ) : Bool := noSqDivFrom n n 2
theorem noSqDivFrom_true {n : ℕ} : ∀ (f d : ℕ), noSqDivFrom n f d = true →
    ∀ e, d ≤ e → e * e ≤ n → ¬ (e * e ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d h e hde he
    simp only [noSqDivFrom, decide_eq_true_eq] at h
    have : d * d ≤ e * e := Nat.mul_le_mul hde hde
    omega
  | succ f ih =>
    intro d h e hde he hdiv
    simp only [noSqDivFrom] at h
    split_ifs at h with h1 h2
    · have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · rcases eq_or_lt_of_le hde with rfl | hlt
      · exact h2 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih (d + 1) h e hlt he hdiv
theorem noSqDivFrom_false {n : ℕ} : ∀ (f d : ℕ), n < (d + f) * (d + f) →
    noSqDivFrom n f d = false → ∃ e, d ≤ e ∧ e * e ∣ n := by
  intro f
  induction f with
  | zero =>
    intro d hfd h
    simp only [noSqDivFrom, decide_eq_false_iff_not, not_lt] at h
    simp at hfd; omega
  | succ f ih =>
    intro d hfd h
    simp only [noSqDivFrom] at h
    split_ifs at h with h1 h2
    · exact ⟨d, le_rfl, Nat.dvd_of_mod_eq_zero h2⟩
    · obtain ⟨e, he, hdiv⟩ := ih (d + 1) (by rw [show d + 1 + f = d + (f + 1) by ring]; exact hfd) h
      exact ⟨e, by omega, hdiv⟩
theorem sqf_iff {n : ℕ} (hn : 1 ≤ n) : sqf n = true ↔ Squarefree n := by
  constructor
  · intro h
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hdiv
    have hp2 := hp.two_le
    have hle : p * p ≤ n := Nat.le_of_dvd (by omega) hdiv
    exact noSqDivFrom_true n 2 h p hp2 hle hdiv
  · intro h
    by_contra hc
    have hf : sqf n = false := by simpa using hc
    obtain ⟨e, he, hdiv⟩ := noSqDivFrom_false n 2 (by nlinarith) hf
    have := h e hdiv
    rw [Nat.isUnit_iff] at this
    omega
theorem moebius_sq_eq_sqf {n : ℕ} (hn : 1 ≤ n) :
    (μ n : ℝ) ^ 2 = if sqf n then 1 else 0 := by
  by_cases h : sqf n = true
  · rw [if_pos h]
    have := moebius_sq_eq_one_of_squarefree ((sqf_iff hn).1 h)
    exact_mod_cast this
  · rw [if_neg h]
    have : ¬ Squarefree n := fun hs => h ((sqf_iff hn).2 hs)
    rw [moebius_eq_zero_of_not_squarefree this]; simp
def qB : ℕ := 10 ^ 15
def q1acc : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | _, lo, hi, 0 => (lo, hi)
  | n, lo, hi, c + 1 =>
    if sqf (n + 1) then q1acc (n + 1) (lo + qB / (n + 1)) (hi + (qB + n) / (n + 1)) c
    else q1acc (n + 1) lo hi c
theorem Q1_mono {a b : ℕ} (hab : a ≤ b) : Q1 a ≤ Q1 b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    rw [Q1_succ]
    have : 0 ≤ (μ (b + 1) : ℝ) ^ 2 / (b + 1) := by positivity
    linarith
theorem q1acc_sound : ∀ (c n lo hi : ℕ), (lo : ℝ) ≤ qB * Q1 n → (qB : ℝ) * Q1 n ≤ hi →
    ((q1acc n lo hi c).1 : ℝ) ≤ qB * Q1 (n + c) ∧ (qB : ℝ) * Q1 (n + c) ≤ (q1acc n lo hi c).2 := by
  intro c
  induction c with
  | zero => intro n lo hi h1 h2; simp only [q1acc, add_zero]; exact ⟨h1, h2⟩
  | succ c ih =>
    intro n lo hi h1 h2
    rw [show n + (c + 1) = (n + 1) + c by ring]
    have hm : 1 ≤ n + 1 := by omega
    have hQ := Q1_succ n
    rw [moebius_sq_eq_sqf hm] at hQ
    simp only [q1acc]
    split_ifs with hs
    · apply ih
      · rw [hQ, if_pos hs]
        have : ((qB / (n + 1) : ℕ) : ℝ) ≤ (qB : ℝ) / (n + 1) := by
          have := Nat.cast_div_le (α := ℝ) (m := qB) (n := n + 1); exact_mod_cast this
        push_cast
        have e : (qB : ℝ) * (Q1 n + 1 / ((n : ℝ) + 1)) = qB * Q1 n + qB / (n + 1) := by ring
        rw [e]; linarith
      · rw [hQ, if_pos hs]
        have hdiv : qB ≤ (qB + n) / (n + 1) * (n + 1) := by
          have h1 := Nat.div_add_mod (qB + n) (n + 1)
          have h2 := Nat.mod_lt (qB + n) (show n + 1 > 0 by omega)
          nlinarith
        have : (qB : ℝ) / (n + 1) ≤ (((qB + n) / (n + 1) : ℕ) : ℝ) := by
          rw [div_le_iff₀ (by positivity)]; exact_mod_cast hdiv
        push_cast
        have e : (qB : ℝ) * (Q1 n + 1 / ((n : ℝ) + 1)) = qB * Q1 n + qB / (n + 1) := by ring
        rw [e]; push_cast at this; linarith
    · apply ih
      · rw [hQ, if_neg hs]; simpa using h1
      · rw [hQ, if_neg hs]; simpa using h2
def kLo : ℚ := 6079267 / 10 ^ 7
def kHi : ℚ := 6079274 / 10 ^ 7
def eLoQ : ℚ := 96 / 100
def eHiQ : ℚ := 117 / 100
def ETlo : ℚ := 10441 / 10 ^ 4
def EThi : ℚ := 10443 / 10 ^ 4
def blockOk (a b lo1 hiB : ℕ) : Bool :=
  decide (eLoQ ≤ (lo1 : ℚ) / qB - kHi * LogCert.logHi b) &&
    decide ((hiB : ℚ) / qB - kLo * LogCert.logLo (a + 1) ≤ eHiQ)
def checkBlocks : ℕ → ℕ → ℕ → List ℕ → Bool
  | a, lo, hi, [] =>
    decide (a = 10 ^ 4) && decide (ETlo ≤ (lo : ℚ) / qB - kHi * LogCert.logHi a) &&
      decide ((hi : ℚ) / qB - kLo * LogCert.logLo a ≤ EThi)
  | a, lo, hi, b :: rest =>
    decide (a < b) &&
      blockOk a b (q1acc a lo hi 1).1 (q1acc (a + 1) (q1acc a lo hi 1).1 (q1acc a lo hi 1).2 (b - (a + 1))).2 &&
      checkBlocks b (q1acc (a + 1) (q1acc a lo hi 1).1 (q1acc a lo hi 1).2 (b - (a + 1))).1
        (q1acc (a + 1) (q1acc a lo hi 1).1 (q1acc a lo hi 1).2 (b - (a + 1))).2 rest
def qblocks : List ℕ := [1,2,4,5,6,9,11,13,16,20,24,28,32,37,45,54,62,71,82,96,113,134,154,177,201,231,269,311,358,411,471,545,628,723,834,963,1102,1262,1451,1668,1922,2203,2527,2903,3326,3823,4387,5037,5789,6638,7623,8748,10000]
set_option maxRecDepth 100000 in
theorem qcheck : checkBlocks 0 0 0 qblocks = true := by decide +kernel
theorem κ_mem : (kLo : ℝ) ≤ κ ∧ κ ≤ (kHi : ℝ) := by
  constructor
  · have := κ_lo; simp only [kLo]; push_cast; linarith
  · have := κ_hi; simp only [kHi]; push_cast; linarith
theorem checkBlocks_sound : ∀ (bs : List ℕ) (a lo hi : ℕ), checkBlocks a lo hi bs = true →
    (lo : ℝ) ≤ qB * Q1 a → (qB : ℝ) * Q1 a ≤ hi →
    (∀ i : ℕ, a < i → i ≤ 10 ^ 4 →
      (eLoQ : ℝ) ≤ Q1 i - κ * Real.log i ∧ Q1 i - κ * Real.log i ≤ eHiQ) ∧
    ((ETlo : ℝ) ≤ Q1 (10 ^ 4) - κ * Real.log (10 ^ 4 : ℕ) ∧
      Q1 (10 ^ 4) - κ * Real.log (10 ^ 4 : ℕ) ≤ EThi) := by
  have hqB : (0 : ℝ) < qB := by norm_num [qB]
  obtain ⟨hk1, hk2⟩ := κ_mem
  have hk0 : (0 : ℝ) ≤ kLo := by norm_num [kLo]
  intro bs
  induction bs with
  | nil =>
    intro a lo hi h h1 h2
    simp only [checkBlocks, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ha, hlo⟩, hhi⟩ := h
    subst ha
    refine ⟨fun i hi1 hi2 => by omega, ?_, ?_⟩
    · have hl := LogCert.le_logHi (q := (10 ^ 4 : ℕ)) (by norm_num)
      have hlog : 0 ≤ Real.log ((10 ^ 4 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
      have hlo' := (Rat.cast_le (K := ℝ)).mpr hlo
      push_cast at hlo'
      have : (lo : ℝ) / qB ≤ Q1 (10 ^ 4) := by rw [div_le_iff₀ hqB]; linarith
      push_cast at hl hlog hlo' ⊢
      nlinarith
    · have hl := LogCert.logLo_le (q := (10 ^ 4 : ℕ)) (by norm_num)
      have hlog : 0 ≤ Real.log ((10 ^ 4 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
      have hhi' := (Rat.cast_le (K := ℝ)).mpr hhi
      push_cast at hhi'
      have : Q1 (10 ^ 4) ≤ (hi : ℝ) / qB := by rw [le_div_iff₀ hqB]; linarith
      push_cast at hl hlog hhi' ⊢
      nlinarith
  | cons b rest ih =>
    intro a lo hi h h1 h2
    simp only [checkBlocks, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hab, hblk⟩, hrest⟩ := h
    set p1 := q1acc a lo hi 1 with hp1
    set p2 := q1acc (a + 1) p1.1 p1.2 (b - (a + 1)) with hp2
    have s1 := q1acc_sound 1 a lo hi h1 h2
    rw [← hp1] at s1
    have s2 := q1acc_sound (b - (a + 1)) (a + 1) p1.1 p1.2 s1.1 s1.2
    rw [← hp2, show a + 1 + (b - (a + 1)) = b by omega] at s2
    have hrec := ih b p2.1 p2.2 hrest s2.1 s2.2
    refine ⟨fun i hi1 hi2 => ?_, hrec.2⟩
    by_cases hib : i ≤ b
    · simp only [blockOk, Bool.and_eq_true, decide_eq_true_eq] at hblk
      obtain ⟨hb1, hb2⟩ := hblk
      have hi0 : (1 : ℝ) ≤ i := by exact_mod_cast (by omega : 1 ≤ i)
      have hlogi : 0 ≤ Real.log i := Real.log_nonneg hi0
      constructor
      · have hQ : (p1.1 : ℝ) / qB ≤ Q1 i := by
          rw [div_le_iff₀ hqB]
          have := Q1_mono (show a + 1 ≤ i by omega)
          nlinarith
        have hlb : Real.log i ≤ LogCert.logHi b := by
          have := LogCert.le_logHi (q := (b : ℚ)) (by exact_mod_cast (by omega : 0 < b))
          push_cast at this
          exact (Real.log_le_log (by linarith) (by exact_mod_cast hib)).trans this
        have hb1' := (Rat.cast_le (K := ℝ)).mpr hb1
        push_cast at hb1'
        have : κ * Real.log i ≤ kHi * LogCert.logHi b := by
          have hkh0 : (0 : ℝ) ≤ kHi := by norm_num [kHi]
          calc κ * Real.log i ≤ kHi * Real.log i := mul_le_mul_of_nonneg_right hk2 hlogi
            _ ≤ kHi * LogCert.logHi b := mul_le_mul_of_nonneg_left hlb hkh0
        linarith
      · have hQ : Q1 i ≤ (p2.2 : ℝ) / qB := by
          rw [le_div_iff₀ hqB]
          have := Q1_mono hib
          nlinarith
        have hla : (LogCert.logLo ((a : ℚ) + 1) : ℝ) ≤ Real.log i := by
          have := LogCert.logLo_le (q := (a : ℚ) + 1) (by positivity)
          push_cast at this ⊢
          exact this.trans (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : a + 1 ≤ i)))
        have hb2' := (Rat.cast_le (K := ℝ)).mpr hb2
        push_cast at hb2'
        have : (kLo : ℝ) * LogCert.logLo ((a : ℚ) + 1) ≤ κ * Real.log i := by
          calc (kLo : ℝ) * LogCert.logLo ((a : ℚ) + 1) ≤ kLo * Real.log i :=
                mul_le_mul_of_nonneg_left hla hk0
            _ ≤ κ * Real.log i := mul_le_mul_of_nonneg_right hk1 hlogi
        linarith
    · exact hrec.1 i (by omega) hi2
theorem Q1_diff {T : ℕ} (hT : 1 ≤ T) {i : ℕ} (hTi : T ≤ i) :
    Q1 i - Q1 T = Q i / i - Q T / T + ∑ n ∈ Ico T i, Q n / ((n : ℝ) * (n + 1)) := by
  induction i, hTi using Nat.le_induction with
  | base => simp
  | succ i hTi ih =>
    rw [sum_Ico_succ_top hTi, Q1_succ, Q_succ]
    have hi : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
    push_cast
    have e : Q1 i + (μ (i + 1) : ℝ) ^ 2 / ((i : ℝ) + 1) - Q1 T =
        (Q1 i - Q1 T) + (μ (i + 1) : ℝ) ^ 2 / ((i : ℝ) + 1) := by ring
    rw [e, ih]
    field_simp
    ring
theorem inv_sqrt_mul_succ_le {n : ℕ} (hn : 1 ≤ n) :
    1 / (Real.sqrt n * ((n : ℝ) + 1)) ≤ 2 * (1 / Real.sqrt n - 1 / Real.sqrt (n + 1 : ℕ)) := by
  set a := Real.sqrt n
  set b := Real.sqrt (n + 1 : ℕ)
  have ha : 0 < a := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = n := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = n + 1 := by rw [Real.sq_sqrt (by positivity)]; push_cast; ring
  have hab : a ≤ b := Real.sqrt_le_sqrt (by push_cast; linarith)
  rw [← hb2, div_sub_div _ _ ha.ne' hb.ne', one_mul, mul_one, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  -- `a b ≤ 2 (b − a) a b²`, i.e. `1 ≤ 2 (b − a) b`, i.e. `1 = (b−a)(b+a) ≤ 2(b−a) b`
  have h1 : (b - a) * (b + a) = 1 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hab), mul_pos ha hb]
theorem E_tail_gen {T i : ℕ} (hT : 1 ≤ T) (hi : T ≤ i) :
    |(Q1 i - κ * Real.log i) - (Q1 T - κ * Real.log T)| ≤
      8 / Real.sqrt T + 3 / T + κ / T := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hipos : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
  have hTi : (T : ℝ) ≤ i := by exact_mod_cast hi
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hTpos
  have hsi : Real.sqrt T ≤ Real.sqrt i := Real.sqrt_le_sqrt hTi
  have hκ0 := κ_pos
  set R : ℕ → ℝ := fun n => Q n - κ * n with hR
  have hRb : ∀ n : ℕ, |R n| ≤ 2 * Real.sqrt n + 1 := fun n => abs_Q_sub_le n
  have hdiff := Q1_diff hT hi
  have hsplit : ∑ n ∈ Ico T i, Q n / ((n : ℝ) * (n + 1)) =
      ∑ n ∈ Ico T i, R n / ((n : ℝ) * (n + 1)) + κ * ∑ n ∈ Ico T i, 1 / ((n : ℝ) + 1) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun n hn => ?_
    have : (0 : ℝ) < n := by exact_mod_cast (by have := (mem_Ico.1 hn).1; omega)
    simp only [hR]; field_simp; ring
  have hQi : Q i / i = κ + R i / i := by simp only [hR]; field_simp; ring
  have hQT : Q T / T = κ + R T / T := by simp only [hR]; field_simp; ring
  have hharm_hi : ∑ n ∈ Ico T i, 1 / ((n : ℝ) + 1) ≤ Real.log i - Real.log T := by
    have h1 := sum_log_one_add_inv i
    have h2 := sum_log_one_add_inv T
    have h3 := sum_Ico_consecutive (fun n : ℕ => Real.log (1 + 1 / (n : ℝ))) hT hi
    have h4 : ∑ n ∈ Ico T i, 1 / ((n : ℝ) + 1) ≤ ∑ n ∈ Ico T i, Real.log (1 + 1 / (n : ℝ)) := by
      refine sum_le_sum fun n hn => ?_
      have hn1 : 1 ≤ n := le_trans hT (mem_Ico.1 hn).1
      have := two_div_le_log n hn1
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      calc 1 / ((n : ℝ) + 1) ≤ 2 / (2 * n + 1) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        _ ≤ _ := this
    linarith
  have hharm_lo : Real.log i - Real.log T - 1 / T ≤ ∑ n ∈ Ico T i, 1 / ((n : ℝ) + 1) := by
    have h1 : ∑ n ∈ Ico T i, Real.log (1 + 1 / ((n : ℝ) + 1)) =
        Real.log ((i : ℝ) + 1) - Real.log ((T : ℝ) + 1) := by
      have := sum_Ico_sub_telescope (fun n : ℕ => Real.log ((n : ℝ) + 1)) hi
      rw [← this]
      refine sum_congr rfl fun n _ => ?_
      push_cast
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp
    have h2 : ∑ n ∈ Ico T i, Real.log (1 + 1 / ((n : ℝ) + 1)) ≤ ∑ n ∈ Ico T i, 1 / ((n : ℝ) + 1) := by
      refine sum_le_sum fun n _ => ?_
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / ((n : ℝ) + 1) by positivity)
      linarith
    have h3 : Real.log (i : ℝ) ≤ Real.log ((i : ℝ) + 1) := Real.log_le_log hipos (by linarith)
    have h4 : Real.log ((T : ℝ) + 1) - Real.log T ≤ 1 / T := by
      rw [← Real.log_div (by positivity) hTpos.ne']
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((T : ℝ) + 1) / T by positivity)
      have e : ((T : ℝ) + 1) / T - 1 = 1 / T := by field_simp; ring
      linarith
    linarith
  have hRx : ∀ x : ℕ, T ≤ x → |R x / x| ≤ 2 / Real.sqrt T + 1 / T := by
    intro x hx
    have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hTx : (T : ℝ) ≤ x := by exact_mod_cast hx
    have hsx : Real.sqrt T ≤ Real.sqrt x := Real.sqrt_le_sqrt hTx
    have hsx0 : 0 < Real.sqrt x := lt_of_lt_of_le hsT hsx
    have hsq : Real.sqrt (x : ℝ) * Real.sqrt x = x := Real.mul_self_sqrt (by positivity)
    rw [abs_div, abs_of_pos hxpos]
    calc |R x| / x ≤ (2 * Real.sqrt x + 1) / x := by gcongr; exact hRb x
      _ = 2 / Real.sqrt x + 1 / x := by first | (field_simp; done) | (field_simp; nlinarith [hsq])
      _ ≤ 2 / Real.sqrt T + 1 / T := by gcongr
  have hRsum : |∑ n ∈ Ico T i, R n / ((n : ℝ) * (n + 1))| ≤ 4 / Real.sqrt T + 1 / T := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ n ∈ Ico T i, |R n / ((n : ℝ) * (n + 1))| ≤
        2 * (2 * (1 / Real.sqrt n - 1 / Real.sqrt (n + 1 : ℕ))) + (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
      intro n hn
      have hn1 : 1 ≤ n := le_trans hT (mem_Ico.1 hn).1
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) * (n + 1))]
      have h1 := hRb n
      have h2 := inv_sqrt_mul_succ_le hn1
      have e1 : (2 * Real.sqrt n + 1) / ((n : ℝ) * (n + 1)) =
          2 * (1 / (Real.sqrt n * ((n : ℝ) + 1))) + (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt n = n := Real.mul_self_sqrt (by positivity)
        push_cast
        field_simp
        nlinarith [hsq]
      calc |R n| / ((n : ℝ) * (n + 1)) ≤ (2 * Real.sqrt n + 1) / ((n : ℝ) * (n + 1)) := by
            gcongr
        _ = _ := e1
        _ ≤ _ := by linarith
    refine (sum_le_sum hpt).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have t1 := sum_Ico_sub_telescope (fun n : ℕ => -(1 / Real.sqrt n)) hi
    have t2 := sum_Ico_sub_telescope (fun n : ℕ => -(1 / (n : ℝ))) hi
    rw [show ∑ n ∈ Ico T i, (1 / Real.sqrt n - 1 / Real.sqrt (n + 1 : ℕ)) =
      ∑ n ∈ Ico T i, (-(1 / Real.sqrt ((n + 1 : ℕ) : ℝ)) - -(1 / Real.sqrt (n : ℝ))) from
      sum_congr rfl fun _ _ => by ring, t1]
    rw [show ∑ n ∈ Ico T i, (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) =
      ∑ n ∈ Ico T i, (-(1 / ((n + 1 : ℕ) : ℝ)) - -(1 / (n : ℝ))) from
      sum_congr rfl fun _ _ => by ring, t2]
    have : 0 ≤ 1 / Real.sqrt i := by positivity
    have : 0 ≤ 1 / (i : ℝ) := by positivity
    have : 4 / Real.sqrt T = 4 * (1 / Real.sqrt T) := by ring
    linarith
  have hmain : (Q1 i - κ * Real.log i) - (Q1 T - κ * Real.log T) =
      R i / i - R T / T + ∑ n ∈ Ico T i, R n / ((n : ℝ) * (n + 1)) +
        κ * (∑ n ∈ Ico T i, 1 / ((n : ℝ) + 1) - (Real.log i - Real.log T)) := by
    rw [hsplit, hQi, hQT] at hdiff
    linarith
  rw [hmain]
  have hk : |κ * (∑ n ∈ Ico T i, 1 / ((n : ℝ) + 1) - (Real.log i - Real.log T))| ≤ κ * (1 / T) := by
    rw [abs_mul, abs_of_pos hκ0]
    gcongr
    rw [abs_le]; constructor <;> linarith
  have h3 := abs_add_three (R i / i - R T / T) (∑ n ∈ Ico T i, R n / ((n : ℝ) * (n + 1)))
    (κ * (∑ n ∈ Ico T i, 1 / ((n : ℝ) + 1) - (Real.log i - Real.log T)))
  have hsub := abs_sub (R i / i) (R T / T)
  have hRi := hRx i hi
  have hRT := hRx T le_rfl
  have : κ * (1 / (T : ℝ)) = κ / T := by ring
  have e8 : 8 / Real.sqrt T = 2 / Real.sqrt T + 2 / Real.sqrt T + 4 / Real.sqrt T := by ring
  have e3 : 3 / (T : ℝ) = 1 / T + 1 / T + 1 / T := by ring
  linarith
theorem E_tail {i : ℕ} (hi : 10 ^ 4 ≤ i) :
    |(Q1 i - κ * Real.log i) - (Q1 (10 ^ 4) - κ * Real.log (10 ^ 4 : ℕ))| ≤ 804 / 10 ^ 4 := by
  have h := E_tail_gen (T := 10 ^ 4) (by norm_num) hi
  have hs : Real.sqrt ((10 ^ 4 : ℕ) : ℝ) = 100 := by
    rw [show ((10 ^ 4 : ℕ) : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs] at h
  have := κ_hi
  refine h.trans ?_
  push_cast
  nlinarith
noncomputable def eLo : ℝ := 0.96
noncomputable def eHi : ℝ := 1.17
theorem Q1_bounds {i : ℕ} (hi : 1 ≤ i) :
    κ * Real.log i + eLo ≤ Q1 i ∧ Q1 i ≤ κ * Real.log i + eHi := by
  have hc := checkBlocks_sound qblocks 0 0 0 qcheck (by simp [Q1]) (by simp [Q1])
  by_cases hiT : i ≤ 10 ^ 4
  · obtain ⟨h1, h2⟩ := hc.1 i (by omega) hiT
    have e1 : (eLoQ : ℝ) = eLo := by norm_num [eLoQ, eLo]
    have e2 : (eHiQ : ℝ) = eHi := by norm_num [eHiQ, eHi]
    rw [e1] at h1; rw [e2] at h2
    constructor <;> linarith
  · have ht := E_tail (i := i) (by omega)
    obtain ⟨h3, h4⟩ := hc.2
    have e3 : (ETlo : ℝ) = 10441 / 10 ^ 4 := by norm_num [ETlo]
    have e4 : (EThi : ℝ) = 10443 / 10 ^ 4 := by norm_num [EThi]
    rw [e3] at h3; rw [e4] at h4
    rw [abs_le] at ht
    constructor
    · simp only [eLo]; linarith [ht.1]
    · simp only [eHi]; linarith [ht.2]
end TernaryGoldbach.RSBounds.Moebius003
end

section
namespace TernaryGoldbach.RSBounds.Moebius003
open ArithmeticFunction Finset Real
open scoped ArithmeticFunction.Moebius
def Vn : ℕ := 10 ^ 10
def C5q : ℚ := 77629 / 10 ^ 7
def logVLo : ℚ := LogCert.logLo (10 ^ 10)
theorem logVLo_le : (logVLo : ℝ) ≤ Real.log Vn := by
  have := LogCert.logLo_le (q := (10 ^ 10 : ℚ)) (by norm_num)
  rw [show ((Vn : ℕ) : ℝ) = ((10 ^ 10 : ℚ) : ℝ) by norm_num [Vn]]
  exact this
theorem logVLo_pos : (23 : ℚ) ≤ logVLo := by unfold logVLo; decide +kernel
def jsqW (Lm Lp : ℚ) : ℚ :=
  kHi * (LogCert.logHi (Lp / logVLo) + 2 / logVLo ^ 2) + (eHiQ - eLoQ) / logVLo + eLoQ / Lm
def jW (Dlo Dhi y : ℕ) (sD sy Lm Lp : ℚ) : ℚ :=
  (if Vn < Dhi then C5q * jsqW Lm Lp else 0) + 8 / 5 * kHi / sy +
    4 / 5 * (4 - kLo + LogCert.logHi ((Dhi : ℚ) / y)) / sD + kHi / y + 2 / (sD * sy) + 1 / Dlo
theorem abs_moebius_eq_sq (j : ℕ) : |(μ j : ℝ)| = (μ j : ℝ) ^ 2 := by
  rcases moebius_eq_or j with h | h | h <;> simp [h]
theorem C5_eq : C5 = (C5q : ℝ) := by unfold C5 C5q; norm_num
theorem logVLo_ge23 : (23 : ℝ) ≤ logVLo := by
  have h23 := logVLo_pos
  have : ((23 : ℚ) : ℝ) ≤ logVLo := by exact_mod_cast h23
  have e : ((23 : ℚ) : ℝ) = 23 := by norm_num
  linarith
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem jsqW_nonneg {Lm Lp : ℚ} (hLm0 : 0 < Lm) (hLpV : (logVLo : ℝ) ≤ Lp) :
    (0 : ℝ) ≤ jsqW Lm Lp := by
  have hV0 : (0 : ℝ) < logVLo := lt_of_lt_of_le (by norm_num) logVLo_ge23
  have hq : (0 : ℚ) < Lp / logVLo := by
    have h1 : (0 : ℚ) < logVLo := lt_of_lt_of_le (by norm_num) logVLo_pos
    have h2 : (0 : ℝ) < Lp := lt_of_lt_of_le hV0 hLpV
    have h3 : (0 : ℚ) < Lp := by exact_mod_cast h2
    positivity
  have h1 := LogCert.le_logHi hq
  have h2 : 0 ≤ Real.log (((Lp / logVLo : ℚ) : ℝ)) := by
    apply Real.log_nonneg; push_cast; rw [le_div_iff₀ hV0]; linarith
  have h3 : (0 : ℝ) ≤ ((LogCert.logHi (Lp / logVLo) : ℚ) : ℝ) := le_trans h2 h1
  unfold jsqW; push_cast
  have : (0 : ℝ) ≤ (kHi : ℝ) := by norm_num [kHi]
  have : (0 : ℝ) ≤ ((eHiQ : ℚ) : ℝ) - eLoQ := by norm_num [eHiQ, eLoQ]
  have hLm0' : (0 : ℝ) < Lm := by exact_mod_cast hLm0
  have : (0 : ℝ) ≤ (eLoQ : ℝ) / Lm := div_nonneg (by norm_num [eLoQ]) hLm0'.le
  positivity
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem jsq_part {D J1 : ℕ} {Lm Lp : ℚ} (hJ1pos : 1 ≤ J1) (hJ1D : (J1 : ℝ) < D)
    (hJ1r : (J1 : ℝ) ≤ D / Vn) (hLm0 : 0 < Lm) (hLmL : (Lm : ℝ) ≤ Real.log D)
    (hLLp : Real.log D ≤ Lp) :
    ∑ j ∈ Icc 1 J1, (μ j : ℝ) ^ 2 / (j * Real.log (D / j)) ≤ (jsqW Lm Lp : ℝ) := by
  have hκ := κ_mem
  have hDpos : (0 : ℝ) < D := by
    have : (1 : ℝ) ≤ J1 := by exact_mod_cast hJ1pos
    linarith
  have h5d := sum_sq_div_log_le (J := J1) (D := D) (eLo := eLo) (eHi := eHi) hJ1pos hJ1D
    (fun i hi1 _ => Q1_bounds hi1)
  refine h5d.trans ?_
  set L := Real.log D
  set ℓ := Real.log (J1 : ℝ)
  have hJ1pos_r : (0 : ℝ) < J1 := by exact_mod_cast hJ1pos
  have hW : Real.log Vn ≤ L - ℓ := by
    have : ℓ ≤ Real.log ((D : ℝ) / Vn) := Real.log_le_log hJ1pos_r hJ1r
    rw [Real.log_div hDpos.ne' (by unfold Vn; norm_num)] at this
    linarith
  have hV0 := logVLo_ge23
  have hV0' : (0 : ℝ) < logVLo := lt_of_lt_of_le (by norm_num) hV0
  have hWlo : (logVLo : ℝ) ≤ L - ℓ := logVLo_le.trans hW
  have hWpos : 0 < L - ℓ := lt_of_lt_of_le hV0' hWlo
  have hLm0' : (0 : ℝ) < Lm := by exact_mod_cast hLm0
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by exact_mod_cast hJ1pos)
  have hL0 : 0 < L := lt_of_lt_of_le hLm0' hLmL
  have hratio : L / (L - ℓ) ≤ Lp / logVLo := by
    rw [div_le_div_iff₀ hWpos hV0']
    exact mul_le_mul hLLp hWlo hV0'.le (le_trans hL0.le hLLp)
  have hq : (0 : ℚ) < Lp / logVLo := by
    have h1 : (0 : ℚ) < logVLo := lt_of_lt_of_le (by norm_num) logVLo_pos
    have h2 : (0 : ℝ) < Lp := lt_of_lt_of_le hL0 hLLp
    have h3 : (0 : ℚ) < Lp := by exact_mod_cast h2
    positivity
  have hlog1 : Real.log (L / (L - ℓ)) ≤ LogCert.logHi (Lp / logVLo) := by
    have h1 := LogCert.le_logHi hq
    push_cast at h1
    exact (Real.log_le_log (div_pos hL0 hWpos) hratio).trans h1
  have hlog0 : 0 ≤ Real.log (L / (L - ℓ)) := Real.log_nonneg (by
    rw [le_div_iff₀ hWpos]; linarith)
  have hsq : 2 / (L - ℓ) ^ 2 ≤ 2 / (logVLo : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hV0'.le hWlo 2)
  have he1 : (eHi - eLo) / (L - ℓ) ≤ ((eHiQ : ℝ) - eLoQ) / logVLo := by
    have : eHi - eLo = ((eHiQ : ℝ) - eLoQ) := by norm_num [eHi, eLo, eHiQ, eLoQ]
    rw [this]
    exact div_le_div_of_nonneg_left (by norm_num [eHiQ, eLoQ]) hV0' hWlo
  have he2 : eLo / L ≤ (eLoQ : ℝ) / Lm := by
    have : eLo = (eLoQ : ℝ) := by norm_num [eLo, eLoQ]
    rw [this]
    exact div_le_div_of_nonneg_left (by norm_num [eLoQ]) hLm0' hLmL
  have hκk : κ * (Real.log (L / (L - ℓ)) + 2 / (L - ℓ) ^ 2) ≤
      (kHi : ℝ) * (LogCert.logHi (Lp / logVLo) + 2 / (logVLo : ℝ) ^ 2) := by
    apply mul_le_mul hκ.2 (add_le_add hlog1 hsq) (by positivity) (by norm_num [kHi])
  unfold jsqW; push_cast
  linarith
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem jsum_bound (h : Inputs) {Dlo Dhi D y : ℕ} {sD sy Lm Lp : ℚ}
    (hX0 : X0 ≤ Dlo) (hy1 : 1500 ≤ y) (hy2 : y ≤ 2 ^ 20) (hy33 : 33 * y ≤ Dlo)
    (hD1 : Dlo ≤ D) (hD2 : D < Dhi)
    (hsD0 : 0 < sD) (hsD : (sD : ℝ) ≤ Real.sqrt Dlo) (hsy0 : 0 < sy) (hsy : (sy : ℝ) ≤ Real.sqrt y)
    (hLm0 : 0 < Lm) (hLm : (Lm : ℝ) ≤ Real.log Dlo) (hLp : Real.log Dhi ≤ Lp) :
    |∑ j ∈ Icc 1 (D / y), (μ j : ℝ) * ρ (D / j)| ≤ D * (jW Dlo Dhi y sD sy Lm Lp : ℝ) := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (by unfold X0 at hX0; omega : 0 < D)
  have hDlopos : (0 : ℝ) < Dlo := by exact_mod_cast (by unfold X0 at hX0; omega : 0 < Dlo)
  have hypos : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  have hsy' : 0 < Real.sqrt y := Real.sqrt_pos.2 hypos
  have hsD' : 0 < Real.sqrt D := Real.sqrt_pos.2 hDpos
  have hsDD : Real.sqrt Dlo ≤ Real.sqrt D := Real.sqrt_le_sqrt (by exact_mod_cast hD1)
  have hsqD : Real.sqrt (D : ℝ) * Real.sqrt D = D := Real.mul_self_sqrt hDpos.le
  have hsqy : Real.sqrt (y : ℝ) * Real.sqrt y = y := Real.mul_self_sqrt hypos.le
  have hsD0' : (0 : ℝ) < sD := by exact_mod_cast hsD0
  have hsy0' : (0 : ℝ) < sy := by exact_mod_cast hsy0
  have hκ := κ_mem
  have hκ0 := κ_pos
  have hJ12' : D / Vn ≤ D / y := Nat.div_le_div_left (by unfold Vn; omega) (by omega)
  have hJ2pos' : 1 ≤ D / y := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  set J1 := D / Vn with hJ1
  set J2 := D / y with hJ2
  have hJ12 : J1 ≤ J2 := hJ12'
  have hJ2pos : 1 ≤ J2 := hJ2pos'
  clear_value J1 J2
  have hJ2real : (J2 : ℝ) ≤ D / y := by rw [hJ2]; exact Nat.cast_div_le
  -- termwise bounds
  have hS : ∀ j ∈ Icc 1 J1, |(μ j : ℝ) * ρ (D / j)| ≤
      C5 * D * ((μ j : ℝ) ^ 2 / (j * Real.log (D / j))) + (μ j : ℝ) ^ 2 := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := mem_Icc.1 hj
    have hjpos : (0 : ℝ) < j := by exact_mod_cast hj1
    have hv : (Vn : ℝ) ≤ (D : ℝ) / j := by
      rw [le_div_iff₀ hjpos]
      exact_mod_cast (by have := (Nat.le_div_iff_mul_le (by unfold Vn; omega)).1 (hJ1 ▸ hj2); linarith [mul_comm j Vn])
    have hv22 : Real.exp 22 ≤ (D : ℝ) / j := le_trans exp22_le (by unfold Vn at hv; exact_mod_cast hv)
    have hfl : D / j = ⌊(D : ℝ) / j⌋₊ := (Nat.floor_div_eq_div (K := ℝ) D j).symm
    have hρ := rho_S h hv22
    rw [← hfl] at hρ
    have hlog : 0 < Real.log ((D : ℝ) / j) := Real.log_pos (by
      have : (1 : ℝ) < Vn := by unfold Vn; norm_num
      linarith)
    rw [abs_mul, abs_moebius_eq_sq]
    have hμ0 : 0 ≤ (μ j : ℝ) ^ 2 := sq_nonneg _
    calc (μ j : ℝ) ^ 2 * |ρ (D / j)| ≤ (μ j : ℝ) ^ 2 * (C5 * (D / j) / Real.log (D / j) + 1) :=
          mul_le_mul_of_nonneg_left hρ hμ0
      _ = C5 * D * ((μ j : ℝ) ^ 2 / (j * Real.log (D / j))) + (μ j : ℝ) ^ 2 := by
          field_simp
  have hP : ∀ j ∈ Ioc J1 J2, |(μ j : ℝ) * ρ (D / j)| ≤
      4 / 5 * Real.sqrt D * ((μ j : ℝ) ^ 2 / Real.sqrt j) + (μ j : ℝ) ^ 2 := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := mem_Ioc.1 hj
    have hjpos' : 0 < j := Nat.lt_of_le_of_lt (Nat.zero_le _) hj1
    have hjpos : (0 : ℝ) < j := by exact_mod_cast hjpos'
    have hsj : 0 < Real.sqrt j := Real.sqrt_pos.2 hjpos
    have hvy : (1500 : ℝ) ≤ (D : ℝ) / j := by
      rw [le_div_iff₀ hjpos]
      have := (Nat.le_div_iff_mul_le (by omega)).1 (hJ2 ▸ hj2)
      have : (y : ℝ) * j ≤ D := by exact_mod_cast (by linarith [mul_comm j y])
      have : (1500 : ℝ) ≤ y := by exact_mod_cast hy1
      nlinarith
    have hvV : (D : ℝ) / j ≤ 10 ^ 10 := by
      rw [div_le_iff₀ hjpos]
      have h1 : D < (J1 + 1) * Vn := by
        rw [hJ1]
        have h3 := Nat.div_add_mod D Vn
        have h4 := Nat.mod_lt D (show Vn > 0 by unfold Vn; norm_num)
        nlinarith
      have h2 : (J1 + 1) * Vn ≤ j * Vn := Nat.mul_le_mul_right _ hj1
      have : D ≤ j * Vn := by omega
      have : (D : ℝ) ≤ j * Vn := by exact_mod_cast this
      unfold Vn at this; push_cast at this; linarith
    have hfl : D / j = ⌊(D : ℝ) / j⌋₊ := (Nat.floor_div_eq_div (K := ℝ) D j).symm
    have hρ := rho_P h hvy hvV
    rw [← hfl] at hρ
    rw [abs_mul, abs_moebius_eq_sq]
    have hμ0 : 0 ≤ (μ j : ℝ) ^ 2 := sq_nonneg _
    have hsq : Real.sqrt ((D : ℝ) / j) = Real.sqrt D / Real.sqrt j := Real.sqrt_div' _ hjpos.le
    calc (μ j : ℝ) ^ 2 * |ρ (D / j)| ≤ (μ j : ℝ) ^ 2 * (0.8 * Real.sqrt ((D : ℝ) / j) + 1) :=
          mul_le_mul_of_nonneg_left hρ hμ0
      _ = 4 / 5 * Real.sqrt D * ((μ j : ℝ) ^ 2 / Real.sqrt j) + (μ j : ℝ) ^ 2 := by
          rw [hsq]; field_simp; ring
  -- assemble the three parts
  set A := ∑ j ∈ Icc 1 J1, (μ j : ℝ) ^ 2 / (j * Real.log (D / j)) with hA
  set B := ∑ j ∈ Icc 1 J2, (μ j : ℝ) ^ 2 / Real.sqrt j with hB
  have hsplit : Icc 1 J2 = Icc 1 J1 ∪ Ioc J1 J2 := by
    ext j; simp only [mem_Icc, mem_union, mem_Ioc]; omega
  have hdisj : Disjoint (Icc 1 J1) (Ioc J1 J2) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
  have hQsplit : Q J2 = ∑ j ∈ Icc 1 J1, (μ j : ℝ) ^ 2 + ∑ j ∈ Ioc J1 J2, (μ j : ℝ) ^ 2 := by
    rw [Q, hsplit, sum_union hdisj]
  have hBsub : ∑ j ∈ Ioc J1 J2, (μ j : ℝ) ^ 2 / Real.sqrt j ≤ B := by
    rw [hB, hsplit, sum_union hdisj]
    have : 0 ≤ ∑ j ∈ Icc 1 J1, (μ j : ℝ) ^ 2 / Real.sqrt j := sum_nonneg fun _ _ => by positivity
    linarith
  have hmain : |∑ j ∈ Icc 1 J2, (μ j : ℝ) * ρ (D / j)| ≤ C5 * D * A + 4 / 5 * Real.sqrt D * B + Q J2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [hsplit, sum_union hdisj]
    have h1 := sum_le_sum hS
    have h2 := sum_le_sum hP
    rw [sum_add_distrib, ← mul_sum] at h1
    rw [sum_add_distrib, ← mul_sum] at h2
    have h3 : 4 / 5 * Real.sqrt D * ∑ j ∈ Ioc J1 J2, (μ j : ℝ) ^ 2 / Real.sqrt j ≤ 4 / 5 * Real.sqrt D * B :=
      mul_le_mul_of_nonneg_left hBsub (by positivity)
    rw [hQsplit]
    linarith
  refine hmain.trans ?_
  -- the parts
  have hB' := sum_sq_div_sqrt_le J2
  have hQ' := Q_le J2
  have hsJ2 : Real.sqrt (J2 : ℝ) ≤ Real.sqrt D / Real.sqrt y := by
    rw [← Real.sqrt_div' _ hypos.le]; exact Real.sqrt_le_sqrt hJ2real
  have hJ2pos_r : (1 : ℝ) ≤ J2 := by exact_mod_cast hJ2pos
  have hlogJ2 : Real.log J2 ≤ LogCert.logHi ((Dhi : ℚ) / y) := by
    have h1 : Real.log (J2 : ℝ) ≤ Real.log ((Dhi : ℝ) / y) := by
      apply Real.log_le_log (by linarith)
      refine hJ2real.trans ?_
      gcongr
    have h2 := LogCert.le_logHi (q := (Dhi : ℚ) / y) (by
      have : (0 : ℚ) < Dhi := by exact_mod_cast (by omega : 0 < Dhi)
      have : (0 : ℚ) < y := by exact_mod_cast (by omega : 0 < y)
      positivity)
    push_cast at h2
    linarith
  have hlogJ2' : 0 ≤ Real.log (J2 : ℝ) := Real.log_nonneg hJ2pos_r
  have hsDsD : Real.sqrt D * sD ≤ D := by
    calc Real.sqrt D * sD ≤ Real.sqrt D * Real.sqrt D :=
          mul_le_mul_of_nonneg_left (hsD.trans hsDD) (Real.sqrt_nonneg _)
      _ = D := hsqD
  have hsqrtD_le : Real.sqrt D ≤ D / sD := by rw [le_div_iff₀ hsD0']; exact hsDsD
  have hBpart : 4 / 5 * Real.sqrt D * B ≤
      D * (8 / 5 * (kHi : ℝ) / sy + 4 / 5 * (4 - kLo + LogCert.logHi ((Dhi : ℚ) / y)) / sD) := by
    have e1 : κ * (2 * Real.sqrt J2 - 1) + 4 + Real.log J2 ≤
        2 * κ * (Real.sqrt D / Real.sqrt y) + (4 - κ + Real.log J2) := by nlinarith
    have hB2 := hB'.trans e1
    have hpos1 : 0 ≤ 4 - κ + Real.log J2 := by linarith [κ_hi]
    have t1 : 4 / 5 * Real.sqrt D * (2 * κ * (Real.sqrt D / Real.sqrt y)) ≤ D * (8 / 5 * (kHi : ℝ) / sy) := by
      have : 4 / 5 * Real.sqrt D * (2 * κ * (Real.sqrt D / Real.sqrt y)) = D * (8 / 5 * κ / Real.sqrt y) := by
        have e : 4 / 5 * Real.sqrt D * (2 * κ * (Real.sqrt D / Real.sqrt y)) =
            8 / 5 * κ * (Real.sqrt D * Real.sqrt D) / Real.sqrt y := by ring
        rw [e, hsqD]; ring
      rw [this]
      apply mul_le_mul_of_nonneg_left _ hDpos.le
      apply div_le_div₀ (by norm_num [kHi]) (by linarith [hκ.2]) hsy0' hsy
    have t2 : 4 / 5 * Real.sqrt D * (4 - κ + Real.log J2) ≤
        D * (4 / 5 * (4 - kLo + LogCert.logHi ((Dhi : ℚ) / y)) / sD) := by
      have hk : 4 - κ + Real.log J2 ≤ 4 - kLo + LogCert.logHi ((Dhi : ℚ) / y) := by linarith [hκ.1]
      calc 4 / 5 * Real.sqrt D * (4 - κ + Real.log J2)
          ≤ 4 / 5 * (D / sD) * (4 - kLo + LogCert.logHi ((Dhi : ℚ) / y)) := by
            have h4 : 4 / 5 * Real.sqrt D ≤ 4 / 5 * (D / sD) := by linarith
            have h5 : (0 : ℝ) ≤ 4 / 5 * (D / sD) := by positivity
            exact mul_le_mul h4 hk hpos1 h5
        _ = D * (4 / 5 * (4 - kLo + LogCert.logHi ((Dhi : ℚ) / y)) / sD) := by ring
    calc 4 / 5 * Real.sqrt D * B ≤ 4 / 5 * Real.sqrt D * (2 * κ * (Real.sqrt D / Real.sqrt y) + (4 - κ + Real.log J2)) :=
          mul_le_mul_of_nonneg_left hB2 (by positivity)
      _ ≤ _ := by rw [mul_add, mul_add]; linarith [t1, t2]
  have hQpart : Q J2 ≤ D * ((kHi : ℝ) / y + 2 / (sD * sy) + 1 / Dlo) := by
    have t1 : κ * J2 ≤ D * ((kHi : ℝ) / y) := by
      calc κ * J2 ≤ kHi * (D / y) := mul_le_mul hκ.2 hJ2real (by positivity) (by
            have : (0 : ℝ) ≤ kHi := by norm_num [kHi]
            exact this)
        _ = D * ((kHi : ℝ) / y) := by ring
    have t2 : 2 * Real.sqrt J2 ≤ D * (2 / (sD * sy)) := by
      calc 2 * Real.sqrt J2 ≤ 2 * (Real.sqrt D / sy) := by
            gcongr; exact hsJ2.trans (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hsy0' hsy)
        _ ≤ 2 * ((D / sD) / sy) := by gcongr
        _ = D * (2 / (sD * sy)) := by field_simp
    have t3 : (1 : ℝ) ≤ D * (1 / Dlo) := by
      rw [mul_one_div, le_div_iff₀ hDlopos, one_mul]; exact_mod_cast hD1
    linarith
  have hApart : C5 * D * A ≤ D * ((if Vn < Dhi then C5q * jsqW Lm Lp else 0 : ℚ) : ℝ) := by
    have hC50 : (0 : ℝ) ≤ C5 := by unfold C5; norm_num
    by_cases hJ10 : J1 = 0
    · have hA0 : A = 0 := by rw [hA, hJ10]; simp
      rw [hA0, mul_zero]
      split_ifs with hV
      · have hLpV : (logVLo : ℝ) ≤ Lp := by
          have h1 := logVLo_le
          have h2 : Real.log Vn ≤ Real.log Dhi :=
            Real.log_le_log (by unfold Vn; norm_num) (by exact_mod_cast hV.le)
          exact h1.trans (h2.trans hLp)
        have hj := jsqW_nonneg hLm0 hLpV
        have : (0 : ℝ) ≤ C5q := by norm_num [C5q]
        push_cast
        exact mul_nonneg hDpos.le (mul_nonneg this hj)
      · simp
    · have hJ1pos : 1 ≤ J1 := Nat.one_le_iff_ne_zero.2 hJ10
      have hDV : Vn ≤ D := by
        have := (Nat.le_div_iff_mul_le (by unfold Vn; norm_num)).1 (hJ1 ▸ hJ1pos); omega
      have hV : Vn < Dhi := lt_of_le_of_lt hDV hD2
      rw [if_pos hV]
      have hJ1D : (J1 : ℝ) < D := by
        have : J1 < D := hJ1 ▸ Nat.div_lt_self (by unfold X0 at hX0; omega) (by unfold Vn; norm_num)
        exact_mod_cast this
      have hJ1r : (J1 : ℝ) ≤ D / Vn := by rw [hJ1]; exact Nat.cast_div_le
      have hLmL : (Lm : ℝ) ≤ Real.log D := hLm.trans (Real.log_le_log hDlopos (by exact_mod_cast hD1))
      have hLLp : Real.log D ≤ Lp := (Real.log_le_log hDpos (by exact_mod_cast hD2.le)).trans hLp
      have hAle := jsq_part hJ1pos hJ1D hJ1r hLm0 hLmL hLLp
      rw [← hA] at hAle
      push_cast
      rw [← C5_eq]
      calc C5 * D * A ≤ C5 * D * (jsqW Lm Lp : ℝ) := mul_le_mul_of_nonneg_left hAle (by positivity)
        _ = D * (C5 * (jsqW Lm Lp : ℝ)) := by ring
  unfold jW
  rw [Rat.cast_add, Rat.cast_add, Rat.cast_add, Rat.cast_add, Rat.cast_add]
  have e1 : (((8 / 5 * kHi / sy : ℚ)) : ℝ) = 8 / 5 * (kHi : ℝ) / sy := by push_cast; ring
  have e2 : (((4 / 5 * (4 - kLo + LogCert.logHi ((Dhi : ℚ) / y)) / sD : ℚ)) : ℝ) =
      4 / 5 * (4 - kLo + LogCert.logHi ((Dhi : ℚ) / y)) / sD := by push_cast; ring
  have e3 : (((kHi / y : ℚ)) : ℝ) = (kHi : ℝ) / y := by push_cast; ring
  have e4 : (((2 / (sD * sy) : ℚ)) : ℝ) = 2 / (sD * sy) := by push_cast; ring
  have e5 : (((1 / Dlo : ℚ)) : ℝ) = 1 / Dlo := by push_cast; ring
  rw [e1, e2, e3, e4, e5]
  have := hBpart
  have := hQpart
  have := hApart
  rw [mul_add, mul_add, mul_add, mul_add, mul_add]
  rw [mul_add] at hBpart
  rw [mul_add, mul_add] at hQpart
  linarith
end TernaryGoldbach.RSBounds.Moebius003
end

section
namespace TernaryGoldbach.RSBounds.Moebius003
open Finset Real
theorem step_abstract (h : Inputs) {Dlo Dhi : ℕ} {ν η X I Lm : ℝ}
    (hX0 : X0 ≤ Dlo) (hlt : Dlo < Dhi)
    (hLm1 : 1 < Lm) (hLmle : Lm ≤ Real.log Dlo)
    (hI : Iint X0 Dlo ≤ I)
    (hNM : ∀ D : ℕ, Dlo ≤ D → D < Dhi → |N D| ≤ |M D| + D * X)
    (hν0 : 0 ≤ ν)
    (hν : X + (C0B + I) / Dlo ≤ ν * (1 - 1 / Lm - (1 - (Dlo : ℝ) / Dhi) / Lm ^ 2))
    (hη : ν / Lm + (C0B + I) / Dlo + ν * (1 - (Dlo : ℝ) / Dhi) / Lm ^ 2 ≤ η) :
    ∀ n : ℕ, Dlo ≤ n → n < Dhi → |N n| ≤ ν * n ∧ |M n| ≤ η * n := by
  have hC0 := abs_C0_le_C0B h
  have hDlo : (0 : ℝ) < Dlo := by exact_mod_cast (by unfold X0 at hX0; omega : 0 < Dlo)
  have hDhi : (0 : ℝ) < Dhi := by exact_mod_cast (by omega : 0 < Dhi)
  have hLm0 : 0 < Lm := by linarith
  have hI0 : 0 ≤ Iint X0 Dlo := sum_nonneg fun n hn => mul_nonneg (abs_nonneg _)
    (inv_log_sub_nonneg (by have := (mem_Ico.1 hn).1; unfold X0 at this; omega))
  have hC0B : 0 ≤ C0B := by unfold C0B; norm_num
  set δ : ℝ := 1 - (Dlo : ℝ) / Dhi with hδ
  -- `|M(D)| ≤ C₀ + |N(D)|/L_- + I + ν (D − D_-)/L_-²`, given `|N| ≤ ν` on `[D_-, D)`
  have hMb : ∀ D : ℕ, Dlo ≤ D → D < Dhi → (∀ u, Dlo ≤ u → u < D → |N u| ≤ ν * u) →
      |M D| ≤ C0B + |N D| / Lm + I + ν * ((D : ℝ) - Dlo) / Lm ^ 2 := by
    intro D h1 h2 hN
    have hD : (0 : ℝ) < D := by linarith [(by exact_mod_cast h1 : (Dlo : ℝ) ≤ D)]
    have h3 := abs_M_le_of_N (x := D) (le_trans hX0 h1)
    rw [Iint_add hX0 h1] at h3
    have h4 := Iint_le (a := Dlo) (b := D) (by unfold X0 at hX0; omega) h1 hν0 hLm0 hLmle hN
    have h5 : |N D| / Real.log D ≤ |N D| / Lm := by
      apply div_le_div_of_nonneg_left (abs_nonneg _) hLm0
      exact hLmle.trans (Real.log_le_log hDlo (by exact_mod_cast h1))
    linarith
  -- `D − D_- ≤ δ D`
  have hδD : ∀ D : ℕ, D < Dhi → ((D : ℝ) - Dlo) ≤ δ * D := by
    intro D hD
    have : (D : ℝ) ≤ Dhi := by exact_mod_cast hD.le
    rw [hδ, sub_mul, one_mul, div_mul_eq_mul_div, sub_le_sub_iff_left, div_le_iff₀ hDhi]
    exact mul_le_mul_of_nonneg_left this hDlo.le
  have hδ0 : 0 ≤ δ := by
    rw [hδ, sub_nonneg, div_le_one hDhi]; exact_mod_cast hlt.le
  -- Step 2: strong induction on the integers of the cell
  have hN : ∀ n : ℕ, Dlo ≤ n → n < Dhi → |N n| ≤ ν * n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro h1 h2
      have hn : (Dlo : ℝ) ≤ n := by exact_mod_cast h1
      have hnpos : (0 : ℝ) < n := by linarith
      have hprev : ∀ u, Dlo ≤ u → u < n → |N u| ≤ ν * u := fun u hu1 hu2 =>
        ih u hu2 hu1 (lt_trans hu2 h2)
      have hM := hMb n h1 h2 hprev
      have hNM' := hNM n h1 h2
      have hd := hδD n h2
      -- `|N|(1 − 1/L) ≤ C₀ + I + ν δ n/L² + n X ≤ n ((C₀+I)/D_- + νδ/L² + X)`
      have hCI : C0B + I ≤ (C0B + I) / Dlo * n := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hDlo]
        exact mul_le_mul_of_nonneg_left hn (by linarith)
      have key : |N n| * (1 - 1 / Lm) ≤ n * (X + (C0B + I) / Dlo + ν * δ / Lm ^ 2) := by
        have e1 : |N n| * (1 - 1 / Lm) = |N n| - |N n| / Lm := by ring
        have e2 : ν * ((n : ℝ) - Dlo) / Lm ^ 2 ≤ ν * δ / Lm ^ 2 * n := by
          rw [div_mul_eq_mul_div, mul_assoc]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hd hν0
        nlinarith
      have hfac : 0 < 1 - 1 / Lm := by
        rw [sub_pos, div_lt_one hLm0]; exact hLm1
      have h3 : n * (X + (C0B + I) / Dlo + ν * δ / Lm ^ 2) ≤ ν * n * (1 - 1 / Lm) := by
        have : X + (C0B + I) / Dlo + ν * δ / Lm ^ 2 ≤ ν * (1 - 1 / Lm) := by
          have e : ν * (1 - 1 / Lm - δ / Lm ^ 2) = ν * (1 - 1 / Lm) - ν * δ / Lm ^ 2 := by ring
          linarith
        nlinarith
      have := le_trans key h3
      exact le_of_mul_le_mul_right this hfac
  intro n h1 h2
  refine ⟨hN n h1 h2, ?_⟩
  -- Step 3
  have hn : (Dlo : ℝ) ≤ n := by exact_mod_cast h1
  have hnpos : (0 : ℝ) < n := by linarith
  have hM := hMb n h1 h2 (fun u hu1 hu2 => hN u hu1 (lt_trans hu2 h2))
  have hNn := hN n h1 h2
  have hd := hδD n h2
  have hCI : C0B + I ≤ (C0B + I) / Dlo * n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hDlo]
    exact mul_le_mul_of_nonneg_left hn (by linarith)
  have e1 : |N n| / Lm ≤ ν / Lm * n := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hNn hLm0.le
  have e2 : ν * ((n : ℝ) - Dlo) / Lm ^ 2 ≤ ν * δ / Lm ^ 2 * n := by
    rw [div_mul_eq_mul_div, mul_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hd hν0
  nlinarith
theorem cell_m_bound (h : Inputs) {Dlo Dhi : ℕ} {η T Lp : ℝ}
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
  have hS0 := S_X0_le h
  -- `S(n) ≤ I₀ + T + η (n − D_-)`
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
end

section
namespace TernaryGoldbach.RSBounds.Moebius003
open ArithmeticFunction Finset Real
open scoped ArithmeticFunction.Moebius
structure CellIn where
  Dlo : ℕ
  Dhi : ℕ
  y : ℕ
  bs : List ℕ
  nuN : ℕ
  etaN : ℕ
def CellIn.nu (c : CellIn) : ℚ := (c.nuN : ℚ) / 10 ^ 12
def CellIn.eta (c : CellIn) : ℚ := (c.etaN : ℚ) / 10 ^ 12
structure CState where
  prev : List CellRec
  D : ℕ
  I : ℚ
  T : ℚ
def roundUp (q : ℚ) : ℚ := (LogCert.qceil (q * 2 ^ 40) : ℚ) / 2 ^ 40
theorem le_roundUp (q : ℚ) : q ≤ roundUp q := by
  unfold roundUp
  rw [le_div_iff₀ (by positivity), LogCert.qceil_eq]
  exact Int.le_ceil _
def C0Bq : ℚ := 1743
def I0Bq : ℚ := 36113
def cellK (prev : List CellRec) (c : CellIn) (sD sy : ℚ) : Option ℚ :=
  match ksumW prev c.Dlo c.Dhi sD 1 c.bs with
  | some K => some (K + rhoW prev c.Dlo c.Dhi c.y sD sy)
  | none => none
def cellOkK (st : CState) (c : CellIn) (K : ℚ) : Bool :=
  let Lm := LogCert.logLo c.Dlo
  let Lp := LogCert.logHi c.Dhi
  let sD := LogCert.sqrtLo c.Dlo
  let sy := LogCert.sqrtLo c.y
  let X := 1 / (c.Dlo : ℚ) + K + jW c.Dlo c.Dhi c.y sD sy Lm Lp
  let δ := 1 - (c.Dlo : ℚ) / c.Dhi
  decide (st.D = c.Dlo) && decide (X0 ≤ c.Dlo) && decide (c.Dlo < c.Dhi) &&
  decide (c.Dhi ≤ 2 * c.Dlo) && decide (1500 ≤ c.y) && decide (c.y ≤ 2 ^ 20) &&
  decide (33 * c.y ≤ c.Dlo) && decide (endOf 1 c.bs = c.y) && decide (0 < sD) && decide (0 < sy) &&
  decide (1 < Lm) && decide (0 ≤ c.nu) &&
  decide (X + (C0Bq + st.I) / c.Dlo ≤ c.nu * (1 - 1 / Lm - δ / Lm ^ 2)) &&
  decide (c.nu / Lm + (C0Bq + st.I) / c.Dlo + c.nu * δ / Lm ^ 2 ≤ c.eta) &&
  decide (Lp * (c.eta + max ((I0Bq + st.T) / c.Dlo) ((I0Bq + st.T + c.eta * (c.Dhi - c.Dlo)) / c.Dhi) +
    Lp / c.Dlo) ≤ 3 / 100) &&
  decide (c.nu ≤ 17 / 1000) && (decide (c.Dhi ≤ Dmid) || decide (c.nu ≤ 14 / 1000))
def cellOk (st : CState) (c : CellIn) : Bool :=
  match cellK st.prev c (LogCert.sqrtLo c.Dlo) (LogCert.sqrtLo c.y) with
  | some K => cellOkK st c K
  | none => false
def nextState (st : CState) (c : CellIn) : CState :=
  { prev := (c.Dlo, c.Dhi, c.eta) :: st.prev
    D := c.Dhi
    I := roundUp (st.I + c.nu * (c.Dhi - c.Dlo) / (LogCert.logLo c.Dlo) ^ 2)
    T := roundUp (st.T + c.eta * (c.Dhi - c.Dlo)) }
def checkCells : CState → List CellIn → Bool
  | st, [] => decide (st.D = Dend)
  | st, c :: rest => cellOk st c && checkCells (nextState st c) rest
def st0 : CState := { prev := [], D := X0, I := 0, T := 0 }
structure StateOK (st : CState) : Prop where
  prof : ProfileOK st.prev st.D
  bnd : ∀ c ∈ st.prev, c.2.1 ≤ st.D
  hX : X0 ≤ st.D
  hI : Iint X0 st.D ≤ st.I
  hT : ∑ t ∈ Ico X0 st.D, |M t| * Real.log (1 + 1 / (t : ℝ)) ≤ st.T
  nuBar : ∀ n : ℕ, X0 ≤ n → n < st.D → |N n| ≤ 0.017 * n
  nuInf : ∀ n : ℕ, Dmid ≤ n → n < st.D → |N n| ≤ 0.014 * n
  mB : ∀ n : ℕ, X0 ≤ n → n < st.D → |msum n| * Real.log (n + 1) ≤ 0.03
theorem st0_ok : StateOK st0 where
  prof := ⟨by simp [st0], fun u h1 h2 => by simp [st0] at h2; omega, by simp [st0], by simp [st0]⟩
  bnd := by simp [st0]
  hX := le_rfl
  hI := by simp [st0, Iint]
  hT := by simp [st0]
  nuBar := fun n h1 h2 => by simp [st0] at h2; omega
  nuInf := fun n h1 h2 => by
    simp [st0] at h2
    exfalso; have : Dmid ≤ X0 := le_trans h1 h2.le; unfold Dmid X0 at this; omega
  mB := fun n h1 h2 => by simp [st0] at h2; omega
theorem cell_NM (h : Inputs) {st : CState} (hst : StateOK st) {c : CellIn} {K : ℚ}
    (hK : cellK st.prev c (LogCert.sqrtLo c.Dlo) (LogCert.sqrtLo c.y) = some K)
    (hD : st.D = c.Dlo) (hX0 : X0 ≤ c.Dlo) (h2D : c.Dhi ≤ 2 * c.Dlo) (hy1 : 1500 ≤ c.y)
    (hy2 : c.y ≤ 2 ^ 20) (hy33 : 33 * c.y ≤ c.Dlo) (hend : endOf 1 c.bs = c.y)
    (hsD0 : 0 < LogCert.sqrtLo c.Dlo) (hsy0 : 0 < LogCert.sqrtLo c.y)
    (hLm0 : 0 < LogCert.logLo c.Dlo) :
    ∀ D : ℕ, c.Dlo ≤ D → D < c.Dhi → |N D| ≤ |M D| + D *
      ((1 / (c.Dlo : ℚ) + K + jW c.Dlo c.Dhi c.y (LogCert.sqrtLo c.Dlo) (LogCert.sqrtLo c.y)
        (LogCert.logLo c.Dlo) (LogCert.logHi c.Dhi) : ℚ) : ℝ) := by
  intro D hD1 hD2
  have hP : ProfileOK st.prev c.Dlo := hD ▸ hst.prof
  have hsD := LogCert.sqrtLo_le (c.Dlo : ℚ)
  have hsy := LogCert.sqrtLo_le (c.y : ℚ)
  push_cast at hsD hsy
  have hLm := LogCert.logLo_le (q := (c.Dlo : ℚ)) (by
    have : (0 : ℚ) < c.Dlo := by exact_mod_cast (by unfold X0 at hX0; omega : 0 < c.Dlo)
    exact this)
  have hLp := LogCert.le_logHi (q := (c.Dhi : ℚ)) (by
    have : (0 : ℚ) < c.Dhi := by exact_mod_cast (by omega : 0 < c.Dhi)
    exact this)
  push_cast at hLm hLp
  unfold cellK at hK
  split at hK
  · rename_i Kb hKb
    simp only [Option.some.injEq] at hK
    subst hK
    have hks := ksum_bound h hP hX0 h2D hD1 hD2 hsD0 hsD 1 c.bs Kb le_rfl hKb
    rw [hend] at hks
    have hrho := rho_y_bound h hP hX0 h2D hy1 hy2 hy33 hD1 hD2 hsD0 hsD hsy0 hsy
    have hj := jsum_bound h hX0 hy1 hy2 hy33 hD1 hD2 hsD0 hsD hsy0 hsy hLm0 hLm hLp
    have hyD : c.y ≤ D := by omega
    have hS := schoenfeld_identity (x := D) (y := c.y) (by omega) hyD
    have hDpos : (0 : ℝ) < D := by exact_mod_cast (by unfold X0 at hX0; omega : 0 < D)
    have hDlopos : (0 : ℝ) < c.Dlo := by exact_mod_cast (by unfold X0 at hX0; omega : 0 < c.Dlo)
    -- `|∑_{2 ≤ k ≤ y} (Λ(k) − 1) M(D/k)| ≤ ∑ |Λ(k) − 1| |M(D/k)|`
    have hk : |∑ k ∈ Icc 2 c.y, (Λ k - 1) * M (D / k)| ≤ ∑ k ∈ Ioc 1 c.y, |Λ k - 1| * |M (D / k)| := by
      have e : Icc 2 c.y = Ioc 1 c.y := by ext; simp; omega
      rw [e]
      refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      exact sum_congr rfl fun k _ => abs_mul _ _
    have h1 : (1 : ℝ) ≤ D * (1 / c.Dlo) := by
      rw [mul_one_div, le_div_iff₀ hDlopos, one_mul]; exact_mod_cast hD1
    have hN : |N D| ≤ |M D| + 1 + |∑ k ∈ Icc 2 c.y, (Λ k - 1) * M (D / k)| +
        |∑ j ∈ Icc 1 (D / c.y), (μ j : ℝ) * ρ (D / j)| + |ρ c.y| * |M (D / c.y)| := by
      have e : N D = M D - ∑ k ∈ Icc 2 c.y, (Λ k - 1) * M (D / k) -
          ∑ j ∈ Icc 1 (D / c.y), (μ j : ℝ) * ρ (D / j) + ρ c.y * M (D / c.y) - 1 := by linarith
      rw [e, ← abs_mul]
      calc |M D - ∑ k ∈ Icc 2 c.y, (Λ k - 1) * M (D / k) - ∑ j ∈ Icc 1 (D / c.y), (μ j : ℝ) * ρ (D / j) +
            ρ c.y * M (D / c.y) - 1|
          ≤ |M D| + |∑ k ∈ Icc 2 c.y, (Λ k - 1) * M (D / k)| + |∑ j ∈ Icc 1 (D / c.y), (μ j : ℝ) * ρ (D / j)| +
            |ρ c.y * M (D / c.y)| + |(1 : ℝ)| := by
            have := abs_sub (M D - ∑ k ∈ Icc 2 c.y, (Λ k - 1) * M (D / k) -
              ∑ j ∈ Icc 1 (D / c.y), (μ j : ℝ) * ρ (D / j) + ρ c.y * M (D / c.y)) 1
            have := abs_add_le (M D - ∑ k ∈ Icc 2 c.y, (Λ k - 1) * M (D / k) -
              ∑ j ∈ Icc 1 (D / c.y), (μ j : ℝ) * ρ (D / j)) (ρ c.y * M (D / c.y))
            have := abs_sub (M D - ∑ k ∈ Icc 2 c.y, (Λ k - 1) * M (D / k))
              (∑ j ∈ Icc 1 (D / c.y), (μ j : ℝ) * ρ (D / j))
            have := abs_sub (M D) (∑ k ∈ Icc 2 c.y, (Λ k - 1) * M (D / k))
            linarith
        _ = _ := by rw [abs_one]; ring
    push_cast
    rw [mul_add, mul_add, mul_add]
    linarith
  · simp at hK
theorem cellOk_sound (h : Inputs) {st : CState} (hst : StateOK st) {c : CellIn}
    (hc : cellOk st c = true) : StateOK (nextState st c) := by
  unfold cellOk at hc
  split at hc
  · rename_i K hK
    unfold cellOkK at hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hD, hX0⟩, hlt⟩, h2D⟩, hy1⟩, hy2⟩, hy33⟩, hend⟩, hsD0⟩, hsy0⟩, hLm1⟩, hν0⟩,
      hν⟩, hη⟩, hm⟩, hνbar⟩, hνinf⟩ := hc
    set Lm := LogCert.logLo c.Dlo with hLmdef
    set Lp := LogCert.logHi c.Dhi with hLpdef
    have hLm0 : 0 < Lm := lt_trans (by norm_num) hLm1
    have hNM := cell_NM h hst hK hD hX0 h2D hy1 hy2 hy33 hend hsD0 hsy0 hLm0
    have hLm := LogCert.logLo_le (q := (c.Dlo : ℚ)) (by
      have : (0 : ℚ) < c.Dlo := by exact_mod_cast (by unfold X0 at hX0; omega : 0 < c.Dlo)
      exact this)
    have hLp := LogCert.le_logHi (q := (c.Dhi : ℚ)) (by
      have : (0 : ℚ) < c.Dhi := by exact_mod_cast (by omega : 0 < c.Dhi)
      exact this)
    push_cast at hLm hLp
    have hI : Iint X0 c.Dlo ≤ (st.I : ℝ) := hD ▸ hst.hI
    have hT : ∑ t ∈ Ico X0 c.Dlo, |M t| * Real.log (1 + 1 / (t : ℝ)) ≤ (st.T : ℝ) := hD ▸ hst.hT
    have hC : C0B = ((C0Bq : ℚ) : ℝ) := by unfold C0B C0Bq; norm_num
    have hI0 : I0B = ((I0Bq : ℚ) : ℝ) := by unfold I0B I0Bq; norm_num
    have hν' := (Rat.cast_le (K := ℝ)).mpr hν
    have hη' := (Rat.cast_le (K := ℝ)).mpr hη
    push_cast at hν' hη'
    rw [← hC] at hν' hη'
    have hLm1' : (1 : ℝ) < Lm := by exact_mod_cast hLm1
    have hν0' : (0 : ℝ) ≤ c.nu := by exact_mod_cast hν0
    have hstep := step_abstract h (ν := c.nu) (η := c.eta) (I := st.I) hX0 hlt hLm1' hLm hI
      (fun D hD1 hD2 => by have := hNM D hD1 hD2; push_cast at this; exact this) hν0'
      (by push_cast at hν'; linarith) hη'
    have hmb := cell_m_bound h (η := c.eta) (T := st.T) (Lp := Lp) hX0 hlt
      (fun n h1 h2 => (hstep n h1 h2).2) hT hLp
    have hm' := (Rat.cast_le (K := ℝ)).mpr hm
    push_cast at hm'
    rw [← hI0] at hm'
    have hDlopos : (0 : ℝ) < c.Dlo := by exact_mod_cast (by unfold X0 at hX0; omega : 0 < c.Dlo)
    refine
      { prof := ⟨?_, ?_, ?_, ?_⟩
        bnd := ?_
        hX := ?_
        hI := ?_
        hT := ?_
        nuBar := ?_
        nuInf := ?_
        mB := ?_ }
    · intro r hr u h1 h2
      simp only [nextState, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact (hstep u h1 h2).2
      · exact hst.prof.1 r hr u h1 h2
    · intro u h1 h2
      simp only [nextState] at h2 ⊢
      by_cases hu : u < c.Dlo
      · obtain ⟨r, hr, hr1, hr2⟩ := hst.prof.2.1 u h1 (hD ▸ hu)
        exact ⟨r, List.mem_cons_of_mem _ hr, hr1, hr2⟩
      · exact ⟨(c.Dlo, c.Dhi, c.eta), List.mem_cons_self, by simp; omega, h2⟩
    · simp only [nextState]
      rw [List.pairwise_cons]
      exact ⟨fun r hr => hD ▸ hst.bnd r hr, hst.prof.2.2.1⟩
    · intro r hr
      simp only [nextState, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact hlt.le
      · exact hst.prof.2.2.2 r hr
    · intro r hr
      simp only [nextState, List.mem_cons] at hr ⊢
      rcases hr with rfl | hr
      · exact le_rfl
      · exact le_trans (hst.bnd r hr) (hD ▸ hlt.le)
    · simp only [nextState]; omega
    · simp only [nextState]
      rw [Iint_add hX0 hlt.le]
      have h4 := Iint_le (a := c.Dlo) (b := c.Dhi) (by unfold X0 at hX0; omega) hlt.le hν0'
        (by exact_mod_cast hLm0) hLm (fun n h1 h2 => (hstep n h1 h2).1)
      have h5 := le_roundUp (st.I + c.nu * (c.Dhi - c.Dlo) / Lm ^ 2)
      have h5' := (Rat.cast_le (K := ℝ)).mpr h5
      push_cast at h5'
      linarith
    · simp only [nextState]
      rw [← sum_Ico_consecutive _ hX0 hlt.le]
      have h3 : ∑ t ∈ Ico c.Dlo c.Dhi, |M t| * Real.log (1 + 1 / (t : ℝ)) ≤ c.eta * ((c.Dhi : ℝ) - c.Dlo) := by
        have hcard : ((c.Dhi : ℝ) - c.Dlo) = ∑ t ∈ Ico c.Dlo c.Dhi, (1 : ℝ) := by
          simp [Nat.cast_sub hlt.le]
        rw [hcard, mul_sum]
        refine sum_le_sum fun t ht => ?_
        obtain ⟨ht1, ht2⟩ := mem_Ico.1 ht
        have htpos : (0 : ℝ) < t := by exact_mod_cast (by unfold X0 at hX0; omega : 0 < t)
        have hMt := (hstep t ht1 ht2).2
        have hl := log_one_add_inv_le t (by unfold X0 at hX0; omega)
        have hl0 : 0 ≤ Real.log (1 + 1 / (t : ℝ)) := by
          have : 0 ≤ 1 / (t : ℝ) := by positivity
          exact Real.log_nonneg (by linarith)
        calc |M t| * Real.log (1 + 1 / (t : ℝ)) ≤ (c.eta : ℝ) * t * (1 / t) :=
              mul_le_mul hMt hl hl0 (le_trans (abs_nonneg _) hMt)
          _ = c.eta * 1 := by field_simp
      have h5 := le_roundUp (st.T + c.eta * (c.Dhi - c.Dlo))
      have h5' := (Rat.cast_le (K := ℝ)).mpr h5
      push_cast at h5'
      linarith
    · intro n h1 h2
      simp only [nextState] at h2
      by_cases hn : n < c.Dlo
      · exact hst.nuBar n h1 (hD ▸ hn)
      · have := (hstep n (by omega) h2).1
        have hb : (c.nu : ℝ) ≤ 0.017 := by
          have := (Rat.cast_le (K := ℝ)).mpr hνbar; push_cast at this; norm_num at this ⊢; linarith
        have hn0 : (0 : ℝ) ≤ n := by positivity
        nlinarith
    · intro n h1 h2
      simp only [nextState] at h2
      by_cases hn : n < c.Dlo
      · exact hst.nuInf n h1 (hD ▸ hn)
      · have := (hstep n (by omega) h2).1
        rcases hνinf with hc | hc
        · exfalso; omega
        · have hb : (c.nu : ℝ) ≤ 0.014 := by
            have := (Rat.cast_le (K := ℝ)).mpr hc; push_cast at this; norm_num at this ⊢; linarith
          have hn0 : (0 : ℝ) ≤ n := by positivity
          nlinarith
    · intro n h1 h2
      simp only [nextState] at h2
      by_cases hn : n < c.Dlo
      · exact hst.mB n h1 (hD ▸ hn)
      · have := hmb n (by omega) h2
        refine this.trans ?_
        norm_num at hm' ⊢
        linarith
  · simp at hc
theorem checkCells_sound (h : Inputs) : ∀ (cells : List CellIn) (st : CState),
    StateOK st → checkCells st cells = true →
    (∀ n : ℕ, X0 ≤ n → n < Dend → |N n| ≤ 0.017 * n) ∧
    (∀ n : ℕ, Dmid ≤ n → n < Dend → |N n| ≤ 0.014 * n) ∧
    (∀ n : ℕ, X0 ≤ n → n < Dend → |msum n| * Real.log (n + 1) ≤ 0.03)
  | [], st, hst, hc => by
    simp only [checkCells, decide_eq_true_eq] at hc
    rw [← hc]
    exact ⟨hst.nuBar, hst.nuInf, hst.mB⟩
  | c :: rest, st, hst, hc => by
    simp only [checkCells, Bool.and_eq_true] at hc
    exact checkCells_sound h rest (nextState st c) (cellOk_sound h hst hc.1) hc.2
end TernaryGoldbach.RSBounds.Moebius003
end

section
namespace TernaryGoldbach.RSBounds.Moebius003
set_option maxHeartbeats 1000000 in
def cellData : List CellIn := [
  ⟨1000000000, 1648720000, 16384, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384], 16627613073, 819341943⟩,
  ⟨1648720000, 2718280000, 17782, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 17782], 14820965946, 727574232⟩,
  ⟨2718280000, 4481690000, 23713, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 23713], 13184502698, 640751483⟩,
  ⟨4481690000, 7389060000, 31622, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 31622], 12038343144, 576130187⟩,
  ⟨7389060000, 12182500000, 42169, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 42169], 11667785293, 547020944⟩,
  ⟨12182500000, 20085500000, 56234, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 56234], 11284904919, 518010272⟩,
  ⟨20085500000, 33115500000, 65536, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536], 11073576265, 497219861⟩,
  ⟨33115500000, 54598200000, 74989, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 74989], 10140854551, 446949354⟩,
  ⟨54598200000, 90017100000, 100000, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 100000], 10119782787, 435682084⟩,
  ⟨90017100000, 148413000000, 133352, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 133352], 10263656162, 431811150⟩,
  ⟨148413000000, 244692000000, 177827, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 177827], 9515839834, 393189379⟩,
  ⟨244692000000, 403429000000, 237137, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 237137], 9789660782, 395254406⟩,
  ⟨403429000000, 665142000000, 316227, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 316227], 10134221412, 400320230⟩,
  ⟨665142000000, 1096630000000, 421696, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 421696], 10524020311, 407159113⟩,
  ⟨1096630000000, 1808040000000, 524288, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288], 9887767566, 376400846⟩,
  ⟨1808040000000, 2980960000000, 562341, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 562341], 10301677391, 384060690⟩,
  ⟨2980960000000, 4914770000000, 749894, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 749894], 10795495374, 394552672⟩,
  ⟨4914770000000, 8103080000000, 1000000, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1000000], 10249136298, 368813134⟩,
  ⟨8103080000000, 13359700000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10838280738, 382299711⟩,
  ⟨13359700000000, 26635500000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11475981184, 398579471⟩,
  ⟨26635500000000, 53103600000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11944905200, 405217808⟩,
  ⟨53103600000000, 105873000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 12459063052, 412994421⟩,
  ⟨105873000000000, 211082000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 13008610720, 421553903⟩,
  ⟨211082000000000, 420837000000000, 100000, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 100000], 13042657663, 413899732⟩,
  ⟨420837000000000, 839029000000000, 133352, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 133352], 12685766532, 394548452⟩,
  ⟨839029000000000, 1672780000000000, 177827, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 177827], 12416318392, 378282308⟩,
  ⟨1672780000000000, 3335060000000000, 177827, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 177827], 12271708450, 366182820⟩,
  ⟨3335060000000000, 6649150000000000, 262144, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144], 12158081365, 355447645⟩,
  ⟨6649150000000000, 13256500000000000, 262144, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144], 12090907006, 346441517⟩,
  ⟨13256500000000000, 26429700000000000, 316227, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 316227], 12021632271, 337752338⟩,
  ⟨26429700000000000, 52693400000000000, 421696, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 421696], 12015582782, 331099631⟩,
  ⟨52693400000000000, 105056000000000000, 316227, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 316227], 12007083644, 324660652⟩,
  ⟨105056000000000000, 209451000000000000, 421696, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 421696], 12018533729, 318987212⟩,
  ⟨209451000000000000, 417586000000000000, 421696, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 421696], 12029530135, 313520646⟩,
  ⟨417586000000000000, 832547000000000000, 421696, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 421696], 12028750798, 307960442⟩,
  ⟨832547000000000000, 1659860000000000000, 421696, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 421696], 12022270085, 302453258⟩,
  ⟨1659860000000000000, 3309290000000000000, 421696, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 421696], 12017095931, 297163717⟩,
  ⟨3309290000000000000, 6597790000000000000, 421696, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 421696], 12000732615, 291785739⟩,
  ⟨6597790000000000000, 13154100000000000000, 421696, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 421696], 11968963409, 286222167⟩,
  ⟨13154100000000000000, 26225600000000000000, 421696, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 421696], 11919139171, 280418443⟩,
  ⟨26225600000000000000, 52286300000000000000, 421696, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 421696], 11850199332, 274359873⟩,
  ⟨52286300000000000000, 104244000000000000000, 421696, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 421696], 11764961175, 268119947⟩,
  ⟨104244000000000000000, 207833000000000000000, 421696, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 421696], 11664299616, 261726299⟩,
  ⟨207833000000000000000, 414360000000000000000, 421696, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 421696], 11554568690, 255323504⟩,
  ⟨414360000000000000000, 826115000000000000000, 421696, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 421696], 11464193827, 249518761⟩,
  ⟨826115000000000000000, 1647040000000000000000, 421696, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 421696], 11390102002, 244228819⟩,
  ⟨1647040000000000000000, 3283730000000000000000, 421696, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 421696], 11324348396, 239269995⟩,
  ⟨3283730000000000000000, 6546820000000000000000, 562341, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 562341], 11261092443, 234508727⟩,
  ⟨6546820000000000000000, 13052500000000000000000, 562341, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 562341], 11200605890, 229940669⟩,
  ⟨13052500000000000000000, 26023000000000000000000, 562341, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 562341], 11143695843, 225573062⟩,
  ⟨26023000000000000000000, 51882400000000000000000, 562341, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 562341], 11090531205, 221400755⟩,
  ⟨51882400000000000000000, 103439000000000000000000, 749894, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 749894], 11037215612, 217340563⟩,
  ⟨103439000000000000000000, 206227000000000000000000, 749894, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 749894], 10983398125, 213380436⟩,
  ⟨206227000000000000000000, 411159000000000000000000, 749894, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 749894], 10930151662, 209536196⟩,
  ⟨411159000000000000000000, 819733000000000000000000, 749894, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 749894], 10877274309, 205799419⟩,
  ⟨819733000000000000000000, 1634310000000000000000000, 749894, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 749894], 10825213486, 202174158⟩,
  ⟨1634310000000000000000000, 3258360000000000000000000, 749894, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 749894], 10774218406, 198660717⟩,
  ⟨3258360000000000000000000, 6496240000000000000000000, 749894, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 749894], 10723989084, 195249530⟩,
  ⟨6496240000000000000000000, 12951700000000000000000000, 749894, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 749894], 10674753100, 191940856⟩,
  ⟨12951700000000000000000000, 25821900000000000000000000, 749894, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 749894], 10626889498, 188737507⟩,
  ⟨25821900000000000000000000, 51481600000000000000000000, 749894, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 749894], 10580870331, 185643944⟩,
  ⟨51481600000000000000000000, 102640000000000000000000000, 1000000, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1000000], 10536953257, 182660657⟩,
  ⟨102640000000000000000000000, 204634000000000000000000000, 1000000, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1000000], 10492848964, 179745291⟩,
  ⟨204634000000000000000000000, 407982000000000000000000000, 1000000, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1000000], 10451831482, 176949720⟩,
  ⟨407982000000000000000000000, 813400000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10413935533, 174270629⟩,
  ⟨813400000000000000000000000, 1621690000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10379374591, 171707693⟩,
  ⟨1621690000000000000000000000, 3233190000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10347778328, 169251127⟩,
  ⟨3233190000000000000000000000, 6446060000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10318627632, 166889123⟩,
  ⟨6446060000000000000000000000, 12851600000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10291635937, 164613972⟩,
  ⟨12851600000000000000000000000, 25622400000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10266697149, 162421106⟩,
  ⟨25622400000000000000000000000, 51083800000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10243707092, 160306207⟩,
  ⟨51083800000000000000000000000, 101847000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10222546928, 158264920⟩,
  ⟨101847000000000000000000000000, 203053000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10203095729, 156293031⟩,
  ⟨203053000000000000000000000000, 404830000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10185338457, 154388165⟩,
  ⟨404830000000000000000000000000, 807117000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10169266715, 152548048⟩,
  ⟨807117000000000000000000000000, 1609160000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10154845962, 150770180⟩,
  ⟨1609160000000000000000000000000, 3208210000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10142047992, 149052269⟩,
  ⟨3208210000000000000000000000000, 6396260000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10130833267, 147391914⟩,
  ⟨6396260000000000000000000000000, 12752300000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10121158129, 145786779⟩,
  ⟨12752300000000000000000000000000, 25424500000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10112987448, 144234740⟩,
  ⟨25424500000000000000000000000000, 50689200000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10106281335, 142733657⟩,
  ⟨50689200000000000000000000000000, 101060000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10100993363, 141281428⟩,
  ⟨101060000000000000000000000000000, 201485000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10097067167, 139875856⟩,
  ⟨201485000000000000000000000000000, 401703000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10094442604, 138514800⟩,
  ⟨401703000000000000000000000000000, 800882000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10093111944, 137196901⟩,
  ⟨800882000000000000000000000000000, 1596730000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10092996070, 135919880⟩,
  ⟨1596730000000000000000000000000000, 3183430000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10094017572, 134681591⟩,
  ⟨3183430000000000000000000000000000, 6346840000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10096095655, 133479895⟩,
  ⟨6346840000000000000000000000000000, 12653800000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10099160238, 132312900⟩,
  ⟨12653800000000000000000000000000000, 25228100000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10103153068, 131178893⟩,
  ⟨25228100000000000000000000000000000, 50297600000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10108023202, 130076343⟩,
  ⟨50297600000000000000000000000000000, 100279000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10113723070, 129003816⟩,
  ⟨100279000000000000000000000000000000, 199928000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10120207987, 127959957⟩,
  ⟨199928000000000000000000000000000000, 398600000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10127436099, 126943487⟩,
  ⟨398600000000000000000000000000000000, 794695000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10135368676, 125953225⟩,
  ⟨794695000000000000000000000000000000, 1584390000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10143967683, 124988031⟩,
  ⟨1584390000000000000000000000000000000, 3158830000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10153196590, 124046838⟩,
  ⟨3158830000000000000000000000000000000, 6297810000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10163019029, 123128575⟩,
  ⟨6297810000000000000000000000000000000, 12556000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10173400118, 122232268⟩,
  ⟨12556000000000000000000000000000000000, 25033200000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10184306969, 121356995⟩,
  ⟨25033200000000000000000000000000000000, 49909100000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10195706685, 120501818⟩,
  ⟨49909100000000000000000000000000000000, 99504500000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10207568373, 119665914⟩,
  ⟨99504500000000000000000000000000000000, 198384000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10219862303, 118848468⟩,
  ⟨198384000000000000000000000000000000000, 395520000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10232559441, 118048692⟩,
  ⟨395520000000000000000000000000000000000, 788555000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10245633071, 117265882⟩,
  ⟨788555000000000000000000000000000000000, 1572150000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10259056971, 116499318⟩,
  ⟨1572150000000000000000000000000000000000, 3134430000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10272806363, 115748362⟩,
  ⟨3134430000000000000000000000000000000000, 6249160000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10286857121, 115012358⟩,
  ⟨6249160000000000000000000000000000000000, 12459000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10301187320, 114290737⟩,
  ⟨12459000000000000000000000000000000000000, 24839800000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10315777246, 113582961⟩,
  ⟨24839800000000000000000000000000000000000, 49523500000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10330607372, 112888473⟩,
  ⟨49523500000000000000000000000000000000000, 98735800000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10345660269, 112206810⟩,
  ⟨98735800000000000000000000000000000000000, 196851000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10360919241, 111537499⟩,
  ⟨196851000000000000000000000000000000000000, 392465000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10376368700, 110880101⟩,
  ⟨392465000000000000000000000000000000000000, 782463000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10391993784, 110234193⟩,
  ⟨782463000000000000000000000000000000000000, 1560010000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10407780715, 109599384⟩,
  ⟨1560010000000000000000000000000000000000000, 3110220000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10423716274, 108975290⟩,
  ⟨3110220000000000000000000000000000000000000, 6200880000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10439787885, 108361550⟩,
  ⟨6200880000000000000000000000000000000000000, 12362800000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10455984172, 107757835⟩,
  ⟨12362800000000000000000000000000000000000000, 24647900000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10472293962, 107163806⟩,
  ⟨24647900000000000000000000000000000000000000, 49140900000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10488706998, 106579162⟩,
  ⟨49140900000000000000000000000000000000000000, 97973000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10505213555, 106003605⟩,
  ⟨97973000000000000000000000000000000000000000, 195330000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10521804473, 105436855⟩,
  ⟨195330000000000000000000000000000000000000000, 389433000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10538471432, 104878653⟩,
  ⟨389433000000000000000000000000000000000000000, 776419000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10555206250, 104328734⟩,
  ⟨776419000000000000000000000000000000000000000, 1547960000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10572001538, 103786862⟩,
  ⟨1547960000000000000000000000000000000000000000, 3086190000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10588850192, 103252804⟩,
  ⟨3086190000000000000000000000000000000000000000, 6152980000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10605745758, 102726343⟩,
  ⟨6152980000000000000000000000000000000000000000, 12267300000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10622682189, 102207269⟩,
  ⟨12267300000000000000000000000000000000000000000, 24457500000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10639653704, 101695376⟩,
  ⟨24457500000000000000000000000000000000000000000, 48761300000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10656655046, 101190478⟩,
  ⟨48761300000000000000000000000000000000000000000, 97216100000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10673681178, 100692388⟩,
  ⟨97216100000000000000000000000000000000000000000, 193821000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10690727488, 100200931⟩,
  ⟨193821000000000000000000000000000000000000000000, 386425000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10707789825, 99715944⟩,
  ⟨386425000000000000000000000000000000000000000000, 770421000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10724863788, 99237252⟩,
  ⟨770421000000000000000000000000000000000000000000, 1536000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10741945760, 98764714⟩,
  ⟨1536000000000000000000000000000000000000000000000, 3062350000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10759032210, 98298175⟩,
  ⟨3062350000000000000000000000000000000000000000000, 6105450000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10776119687, 97837490⟩,
  ⟨6105450000000000000000000000000000000000000000000, 12172500000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10793205093, 97382525⟩,
  ⟨12172500000000000000000000000000000000000000000000, 24268600000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10810285884, 96933155⟩,
  ⟨24268600000000000000000000000000000000000000000000, 48384600000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10827358801, 96489231⟩,
  ⟨48384600000000000000000000000000000000000000000000, 96465100000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10844421652, 96050653⟩,
  ⟨96465100000000000000000000000000000000000000000000, 192324000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10861472013, 95617292⟩,
  ⟨192324000000000000000000000000000000000000000000000, 383439000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10878507626, 95189035⟩,
  ⟨383439000000000000000000000000000000000000000000000, 764469000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10895526553, 94765776⟩,
  ⟨764469000000000000000000000000000000000000000000000, 1524130000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10912526653, 94347401⟩,
  ⟨1524130000000000000000000000000000000000000000000000, 3038690000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10929506498, 93933821⟩,
  ⟨3038690000000000000000000000000000000000000000000000, 6058280000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10946464057, 93524921⟩,
  ⟨6058280000000000000000000000000000000000000000000000, 12078500000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10963397992, 93120617⟩,
  ⟨12078500000000000000000000000000000000000000000000000, 24081100000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10980306740, 92720811⟩,
  ⟨24081100000000000000000000000000000000000000000000000, 48010800000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 10997188920, 92325415⟩,
  ⟨48010800000000000000000000000000000000000000000000000, 95719900000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11014043400, 91934345⟩,
  ⟨95719900000000000000000000000000000000000000000000000, 190838000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11030868874, 91547511⟩,
  ⟨190838000000000000000000000000000000000000000000000000, 380477000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11047664397, 91164838⟩,
  ⟨380477000000000000000000000000000000000000000000000000, 758563000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11064428831, 90786241⟩,
  ⟨758563000000000000000000000000000000000000000000000000, 1512360000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11081161279, 90411648⟩,
  ⟨1512360000000000000000000000000000000000000000000000000, 3015210000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11097860737, 90040979⟩,
  ⟨3015210000000000000000000000000000000000000000000000000, 6011480000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11114526613, 89674171⟩,
  ⟨6011480000000000000000000000000000000000000000000000000, 11985200000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11131158007, 89311145⟩,
  ⟨11985200000000000000000000000000000000000000000000000000, 23895000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11147754031, 88951833⟩,
  ⟨23895000000000000000000000000000000000000000000000000000, 47639900000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11164314396, 88596179⟩,
  ⟨47639900000000000000000000000000000000000000000000000000, 94980400000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11180838231, 88244106⟩,
  ⟨94980400000000000000000000000000000000000000000000000000, 189364000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11197325078, 87895558⟩,
  ⟨189364000000000000000000000000000000000000000000000000000, 377538000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11213774360, 87550472⟩,
  ⟨377538000000000000000000000000000000000000000000000000000, 752703000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11230185589, 87208789⟩,
  ⟨752703000000000000000000000000000000000000000000000000000, 1500680000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11246558467, 86870454⟩,
  ⟨1500680000000000000000000000000000000000000000000000000000, 2991920000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11262892234, 86535401⟩,
  ⟨2991920000000000000000000000000000000000000000000000000000, 5965040000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11279186872, 86203590⟩,
  ⟨5965040000000000000000000000000000000000000000000000000000, 11892600000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11295441888, 85874955⟩,
  ⟨11892600000000000000000000000000000000000000000000000000000, 23710400000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11311656861, 85549447⟩,
  ⟨23710400000000000000000000000000000000000000000000000000000, 47271900000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11327831783, 85227022⟩,
  ⟨47271900000000000000000000000000000000000000000000000000000, 94246700000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11343966118, 84907618⟩,
  ⟨94246700000000000000000000000000000000000000000000000000000, 187901000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11360059711, 84591195⟩,
  ⟨187901000000000000000000000000000000000000000000000000000000, 374621000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11376112356, 84277705⟩,
  ⟨374621000000000000000000000000000000000000000000000000000000, 746888000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11392123879, 83967100⟩,
  ⟨746888000000000000000000000000000000000000000000000000000000, 1489080000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11408094004, 83659334⟩,
  ⟨1489080000000000000000000000000000000000000000000000000000000, 2968810000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11424022792, 83354369⟩,
  ⟨2968810000000000000000000000000000000000000000000000000000000, 5918960000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11439909836, 83052151⟩,
  ⟨5918960000000000000000000000000000000000000000000000000000000, 11800700000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11455755087, 82752647⟩,
  ⟨11800700000000000000000000000000000000000000000000000000000000, 23527300000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11471558631, 82455816⟩,
  ⟨23527300000000000000000000000000000000000000000000000000000000, 46906700000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11487320100, 82161610⟩,
  ⟨46906700000000000000000000000000000000000000000000000000000000, 93518600000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11503039575, 81869997⟩,
  ⟨93518600000000000000000000000000000000000000000000000000000000, 186449000000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11518716870, 81580935⟩,
  ⟨186449000000000000000000000000000000000000000000000000000000000, 371727000000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11534352179, 81294392⟩,
  ⟨371727000000000000000000000000000000000000000000000000000000000, 741118000000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11549945236, 81010322⟩,
  ⟨741118000000000000000000000000000000000000000000000000000000000, 1477580000000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11565496113, 80728695⟩,
  ⟨1477580000000000000000000000000000000000000000000000000000000000, 2945870000000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11581004677, 80449473⟩,
  ⟨2945870000000000000000000000000000000000000000000000000000000000, 5873230000000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11596471070, 80172627⟩,
  ⟨5873230000000000000000000000000000000000000000000000000000000000, 11709600000000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11611895350, 79898118⟩,
  ⟨11709600000000000000000000000000000000000000000000000000000000000, 23345500000000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11627277104, 79625908⟩,
  ⟨23345500000000000000000000000000000000000000000000000000000000000, 46544300000000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11642616828, 79355980⟩,
  ⟨46544300000000000000000000000000000000000000000000000000000000000, 92796100000000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11657914364, 79088289⟩,
  ⟨92796100000000000000000000000000000000000000000000000000000000000, 185009000000000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11673169749, 78822808⟩,
  ⟨185009000000000000000000000000000000000000000000000000000000000000, 368856000000000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11688383100, 78559508⟩,
  ⟨368856000000000000000000000000000000000000000000000000000000000000, 735393000000000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11703554303, 78298354⟩,
  ⟨735393000000000000000000000000000000000000000000000000000000000000, 1466160000000000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11718683461, 78039322⟩,
  ⟨1466160000000000000000000000000000000000000000000000000000000000000, 2923110000000000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11733770830, 77782386⟩,
  ⟨2923110000000000000000000000000000000000000000000000000000000000000, 5827860000000000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11748816345, 77527510⟩,
  ⟨5827860000000000000000000000000000000000000000000000000000000000000, 11619100000000000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11763820026, 77274669⟩,
  ⟨11619100000000000000000000000000000000000000000000000000000000000000, 23165200000000000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11778782016, 77023838⟩,
  ⟨23165200000000000000000000000000000000000000000000000000000000000000, 46184800000000000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11793702341, 76774988⟩,
  ⟨46184800000000000000000000000000000000000000000000000000000000000000, 92079300000000000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11808581123, 76528097⟩,
  ⟨92079300000000000000000000000000000000000000000000000000000000000000, 183580000000000000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11823418493, 76283136⟩,
  ⟨183580000000000000000000000000000000000000000000000000000000000000000, 366006000000000000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11838214479, 76040080⟩,
  ⟨366006000000000000000000000000000000000000000000000000000000000000000, 729712000000000000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11852969251, 75798907⟩,
  ⟨729712000000000000000000000000000000000000000000000000000000000000000, 1454840000000000000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11867682908, 75559590⟩,
  ⟨1454840000000000000000000000000000000000000000000000000000000000000000, 2900530000000000000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11882355421, 75322105⟩,
  ⟨2900530000000000000000000000000000000000000000000000000000000000000000, 3069850000000000000000000000000000000000000000000000000000000000000000, 1048576, [2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576], 11878020727, 74761666⟩]
end TernaryGoldbach.RSBounds.Moebius003
end

section
namespace TernaryGoldbach.RSBounds.Moebius003
set_option maxRecDepth 1000000 in
theorem cells_check : checkCells st0 cellData = true := by decide +kernel
theorem cells (h : Inputs) : CellsResult := by
  obtain ⟨h1, h2, h3⟩ := checkCells_sound h cellData st0 st0_ok cells_check
  exact ⟨h1, h2, h3⟩
end TernaryGoldbach.RSBounds.Moebius003
end

section
namespace TernaryGoldbach.RSBounds.Moebius003
open ArithmeticFunction Finset Real
open scoped ArithmeticFunction.Moebius
theorem log_Dend_ge : (160 : ℝ) ≤ Real.log Dend := by
  have h2 : (160 : ℚ) ≤ LogCert.logLo Dend := by unfold Dend; decide +kernel
  calc (160 : ℝ) = ((160 : ℚ) : ℝ) := by norm_num
    _ ≤ ((LogCert.logLo Dend : ℚ) : ℝ) := Rat.cast_le.mpr h2
    _ ≤ Real.log ((Dend : ℚ) : ℝ) := LogCert.logLo_le (by unfold Dend; norm_num)
    _ = Real.log Dend := by norm_num
theorem log_Dmid_le : Real.log Dmid ≤ (135.8 : ℝ) := by
  have h2 : LogCert.logHi Dmid ≤ (135.8 : ℚ) := by unfold Dmid; decide +kernel
  calc Real.log Dmid = Real.log ((Dmid : ℚ) : ℝ) := by norm_num
    _ ≤ ((LogCert.logHi Dmid : ℚ) : ℝ) := LogCert.le_logHi (by unfold Dmid; norm_num)
    _ ≤ ((135.8 : ℚ) : ℝ) := Rat.cast_le.mpr h2
    _ = 135.8 := by norm_num
theorem log_20_17_le : Real.log (20 / 17) ≤ (0.162519 : ℝ) := by
  have h2 : LogCert.logHi (20 / 17) ≤ (0.162519 : ℚ) := by decide +kernel
  calc Real.log (20 / 17) = Real.log (((20 / 17 : ℚ)) : ℝ) := by norm_num
    _ ≤ ((LogCert.logHi (20 / 17) : ℚ) : ℝ) := LogCert.le_logHi (by norm_num)
    _ ≤ ((0.162519 : ℚ) : ℝ) := Rat.cast_le.mpr h2
    _ = 0.162519 := by norm_num
def r0 : ℚ := 1 / (3 / 20 - 1 / (160 * 10 ^ 9))
theorem log_r0_le : Real.log (r0 : ℝ) ≤ (1.89712 : ℝ) := by
  have h2 : LogCert.logHi r0 ≤ (1.89712 : ℚ) := by unfold r0; decide +kernel
  calc Real.log (r0 : ℝ) ≤ ((LogCert.logHi r0 : ℚ) : ℝ) := LogCert.le_logHi (by unfold r0; norm_num)
    _ ≤ ((1.89712 : ℚ) : ℝ) := Rat.cast_le.mpr h2
    _ = 1.89712 := by norm_num
theorem exp2_le_Dmid : Real.exp 2 ≤ (Dmid : ℝ) := by
  have : Real.exp 2 ≤ 2.7182818286 ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 2
  have h2 : (2.7182818286 : ℝ) ^ 2 ≤ Dmid := by unfold Dmid; norm_num
  linarith
theorem X0_le_Dmid : X0 ≤ Dmid := by unfold X0 Dmid; norm_num
theorem Dmid_le_Dend : Dmid ≤ Dend := by unfold Dmid Dend; norm_num
theorem tail_numeric {L l ε : ℝ} (hL : 160 ≤ L) (hl1 : 3 / 20 * L - 1 / 10 ^ 9 ≤ l)
    (hl2 : l ≤ 3 / 20 * L) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 10 ^ 8) :
    2 * 0.014 * (Real.log L - Real.log (L - l)) + 2 * (0.017 * lam0) * (1 / (L - l) - 1 / L) +
      C5 * (0.014 / (l * (L - l)) + 0.017 * lam0 / (l * (L - l) ^ 2)) +
      C5 * (κ * (Real.log (L / l) + 2 / l ^ 2) + (eHi - eLo) / l + eLo / L) +
      0.017 * lam0 / L ^ 2 + ε ≤ 0.014 * (1 - 1 / L) := by
  have hL0 : 0 < L := by linarith
  have hl0 : (24 : ℝ) - 1 / 10 ^ 9 ≤ l := by linarith
  have hlpos : 0 < l := lt_of_lt_of_le (by norm_num) hl0
  have ha : 17 / 20 * L ≤ L - l := by linarith
  have ha136 : (136 : ℝ) ≤ L - l := by linarith
  have hapos : 0 < L - l := by linarith
  -- each term
  have t1 : Real.log L - Real.log (L - l) ≤ 0.162519 := by
    rw [← Real.log_div hL0.ne' hapos.ne']
    refine le_trans (Real.log_le_log (div_pos hL0 hapos) ?_) log_20_17_le
    rw [div_le_div_iff₀ hapos (by norm_num)]; linarith
  have t2 : 1 / (L - l) - 1 / L ≤ (3 / 17) / 160 := by
    have h1 : 1 / (L - l) ≤ 1 / (17 / 20 * L) := one_div_le_one_div_of_le (by positivity) ha
    have e : 1 / (17 / 20 * L) - 1 / L = (3 / 17) / L := by field_simp; ring
    have h2 : (3 / 17) / L ≤ (3 / 17) / 160 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
    linarith
  have t3 : 1 / (l * (L - l)) ≤ 1 / ((24 - 1 / 10 ^ 9) * 136) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul hl0 ha136 (by norm_num) hlpos.le)
  have t4 : 1 / (l * (L - l) ^ 2) ≤ 1 / ((24 - 1 / 10 ^ 9) * 136 ^ 2) :=
    one_div_le_one_div_of_le (by positivity)
      (mul_le_mul hl0 (pow_le_pow_left₀ (by norm_num) ha136 2) (by norm_num) hlpos.le)
  have t5 : Real.log (L / l) ≤ 1.89712 := by
    refine le_trans (Real.log_le_log (div_pos hL0 hlpos) ?_) log_r0_le
    have : L * (3 / 20 - 1 / (160 * 10 ^ 9)) ≤ l := by nlinarith
    rw [div_le_iff₀ hlpos]
    unfold r0; push_cast
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by norm_num)]
    linarith
  have t5' : 0 ≤ Real.log (L / l) := Real.log_nonneg (by rw [le_div_iff₀ hlpos]; linarith)
  have t6 : 2 / l ^ 2 ≤ 2 / (24 - 1 / 10 ^ 9) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hl0 2)
  have t7 : (eHi - eLo) / l ≤ 0.21 / (24 - 1 / 10 ^ 9) := by
    rw [show eHi - eLo = 0.21 by norm_num [eHi, eLo]]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hl0
  have t8 : eLo / L ≤ 0.96 / 160 := by
    rw [show eLo = 0.96 by norm_num [eLo]]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
  have t9 : 0.017 * 1.107 / L ^ 2 ≤ 0.017 * 1.107 / 160 ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) hL 2)
  have t10 : 0.014 * (1 - 1 / 160) ≤ 0.014 * (1 - 1 / L) := by
    have : 1 / L ≤ 1 / 160 := one_div_le_one_div_of_le (by norm_num) hL
    linarith
  have hκ := κ_hi
  have hκ0 := κ_pos
  have hC5 : C5 = 0.0077629 := rfl
  have hlam : lam0 = 1.107 := rfl
  -- assemble
  have e1 : 0.014 / (l * (L - l)) = 0.014 * (1 / (l * (L - l))) := by ring
  have e2 : 0.017 * lam0 / (l * (L - l) ^ 2) = 0.017 * lam0 * (1 / (l * (L - l) ^ 2)) := by ring
  rw [e1, e2]
  have hk : κ * (Real.log (L / l) + 2 / l ^ 2) ≤ 0.6079274 * (1.89712 + 2 / (24 - 1 / 10 ^ 9) ^ 2) :=
    mul_le_mul hκ (add_le_add t5 t6) (by positivity) (by norm_num)
  rw [hC5, hlam]
  have hB : (0.0077629 : ℝ) * (0.014 * (1 / (l * (L - l))) + 0.017 * 1.107 * (1 / (l * (L - l) ^ 2))) ≤
      0.0077629 * (0.014 * (1 / ((24 - 1 / 10 ^ 9) * 136)) + 0.017 * 1.107 * (1 / ((24 - 1 / 10 ^ 9) * 136 ^ 2))) := by
    gcongr
  have hJ : (0.0077629 : ℝ) * (κ * (Real.log (L / l) + 2 / l ^ 2) + (eHi - eLo) / l + eLo / L) ≤
      0.0077629 * (0.6079274 * (1.89712 + 2 / (24 - 1 / 10 ^ 9) ^ 2) + 0.21 / (24 - 1 / 10 ^ 9) + 0.96 / 160) := by
    gcongr
  have hA : 2 * 0.014 * (Real.log L - Real.log (L - l)) + 2 * (0.017 * 1.107) * (1 / (L - l) - 1 / L) ≤
      2 * 0.014 * 0.162519 + 2 * (0.017 * 1.107) * ((3 / 17) / 160) := by
    gcongr
  have hnum : 2 * 0.014 * 0.162519 + 2 * (0.017 * 1.107) * ((3 / 17) / 160) +
      0.0077629 * (0.014 * (1 / ((24 - 1 / 10 ^ 9) * 136)) + 0.017 * 1.107 * (1 / ((24 - 1 / 10 ^ 9) * 136 ^ 2))) +
      0.0077629 * (0.6079274 * (1.89712 + 2 / (24 - 1 / 10 ^ 9) ^ 2) + 0.21 / (24 - 1 / 10 ^ 9) + 0.96 / 160) +
      0.017 * 1.107 / 160 ^ 2 + 1 / 10 ^ 8 ≤ (0.014 : ℝ) * (1 - 1 / 160) := by norm_num
  linarith [hA, hB, hJ, t9, hε, hnum, t10]
theorem klog_mono {D : ℝ} {k : ℕ} (hk : 1 ≤ k) (hD : 0 < D)
    (hB : 4 ≤ Real.log (D / ((k : ℝ) + 1))) :
    (k : ℝ) * Real.log (D / k) ≤ ((k : ℝ) + 1) * Real.log (D / ((k : ℝ) + 1)) ∧
      (k : ℝ) * Real.log (D / k) ^ 2 ≤ ((k : ℝ) + 1) * Real.log (D / ((k : ℝ) + 1)) ^ 2 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set B := Real.log (D / k)
  set B' := Real.log (D / ((k : ℝ) + 1))
  have hδ : B - B' = Real.log ((k : ℝ) + 1) - Real.log k := by
    simp only [B, B']
    rw [Real.log_div hD.ne' (by linarith), Real.log_div hD.ne' (by linarith)]; ring
  have hδ1 : B - B' ≤ 1 / k := by rw [hδ]; exact log_succ_sub_le hk
  have hδ0 : 0 ≤ B - B' := by rw [hδ]; exact sub_nonneg.2 (Real.log_le_log (by linarith) (by linarith))
  have hkδ : (k : ℝ) * (B - B') ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hδ1 (by linarith : (0 : ℝ) ≤ k)
    rwa [mul_one_div_cancel (by linarith)] at this
  constructor
  · nlinarith
  · nlinarith [mul_nonneg hδ0 (by linarith : (0 : ℝ) ≤ B')]
theorem ksum_tail (h : Inputs) {D Y : ℕ} (hY2 : 2 ≤ Y) (hYD : (Y : ℝ) < D)
    (hDY : Dmid ≤ D / Y) (hN0 : ∀ t : ℕ, X0 ≤ t → t < D → |N t| ≤ 0.017 * t)
    (hN1 : ∀ t : ℕ, Dmid ≤ t → t < D → |N t| ≤ 0.014 * t) (hB : 4 ≤ Real.log ((D : ℝ) / Y)) :
    ∑ k ∈ Icc 2 Y, |Λ k - 1| * |M (D / k)| ≤ 2 * C0B * Y +
      D * (2 * 0.014 * (Real.log (Real.log D) - Real.log (Real.log ((D : ℝ) / Y))) +
        2 * (0.017 * lam0) * (1 / Real.log ((D : ℝ) / Y) - 1 / Real.log D)) := by
  have hDpos : (0 : ℝ) < D := lt_trans (by positivity) hYD
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
  set g1 : ℕ → ℝ := fun k => 1 / (k * Real.log ((D : ℝ) / k)) with hg1
  set g2 : ℕ → ℝ := fun k => 1 / (k * Real.log ((D : ℝ) / k) ^ 2) with hg2
  have hlogk : ∀ k : ℕ, 1 ≤ k → k ≤ Y → 4 ≤ Real.log ((D : ℝ) / k) := by
    intro k hk1 hk2
    refine hB.trans (Real.log_le_log (by positivity) ?_)
    exact div_le_div_of_nonneg_left hDpos.le (by exact_mod_cast hk1) (by exact_mod_cast hk2)
  have hpt : ∀ k ∈ Icc 2 Y, |Λ k - 1| * |M (D / k)| ≤
      |Λ k - 1| * C0B + 0.014 * D * (|Λ k - 1| * g1 k) + 0.017 * lam0 * D * (|Λ k - 1| * g2 k) := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := mem_Icc.1 hk
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    set u := D / k with hu
    have hu1 : Dmid ≤ u := le_trans hDY (Nat.div_le_div_left hk2 (by omega))
    have hu2 : u < D := Nat.div_lt_self (by exact_mod_cast hDpos) (by omega)
    have hX : X0 ≤ u := le_trans X0_le_Dmid hu1
    have hM := M_tail h hN0 hX hu2.le
    have hNu := hN1 u hu1 hu2
    have hupos : (0 : ℝ) < u := by exact_mod_cast (by unfold X0 at hX; omega : 0 < u)
    have hue2 : Real.exp 2 ≤ (u : ℝ) := exp2_le_Dmid.trans (by exact_mod_cast hu1)
    have hue1 : Real.exp 1 ≤ (u : ℝ) := le_trans (Real.exp_le_exp.2 (by norm_num)) hue2
    have hlogu : 0 < Real.log (u : ℝ) := lt_of_lt_of_le one_pos (one_le_log_of hue1)
    have hur : (u : ℝ) ≤ D / k := by rw [hu]; exact Nat.cast_div_le
    have h1 : |N u| / Real.log u ≤ 0.014 * (u / Real.log u) := by
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hNu hlogu.le
    have h2 := div_log_mono hue1 hur
    have h3 := div_log_sq_mono hue2 hur
    have e1 : ((D : ℝ) / k) / Real.log (D / k) = D * g1 k := by simp only [hg1]; field_simp
    have e2 : ((D : ℝ) / k) / Real.log (D / k) ^ 2 = D * g2 k := by simp only [hg2]; field_simp
    have hMu : |M u| ≤ C0B + 0.014 * D * g1 k + 0.017 * lam0 * D * g2 k := by
      have hl : (0 : ℝ) ≤ 0.017 * lam0 := by unfold lam0; norm_num
      have : 0.017 * lam0 * u / Real.log u ^ 2 ≤ 0.017 * lam0 * (D * g2 k) := by
        rw [mul_div_assoc, ← e2]; exact mul_le_mul_of_nonneg_left h3 hl
      have : 0.014 * (u / Real.log u) ≤ 0.014 * (D * g1 k) := by
        rw [← e1]; exact mul_le_mul_of_nonneg_left h2 (by norm_num)
      nlinarith
    have ha0 : 0 ≤ |Λ k - 1| := abs_nonneg _
    calc |Λ k - 1| * |M u| ≤ |Λ k - 1| * (C0B + 0.014 * D * g1 k + 0.017 * lam0 * D * g2 k) :=
          mul_le_mul_of_nonneg_left hMu ha0
      _ = _ := by ring
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, ← mul_sum]
  have hA := A_le h (n := Y) (by omega)
  have hAY : ∑ k ∈ Icc 2 Y, |Λ k - 1| = A Y := rfl
  have hw1 := sum_weight_le h (K := Y) g1 (fun k hk1 hk2 => by
      simp only [hg1]
      have := (klog_mono (D := D) (k := k) (by omega) hDpos (by
        have := hlogk (k + 1) (by omega) (by omega); push_cast at this; exact this)).1
      apply one_div_le_one_div_of_le _ (by push_cast; exact this)
      have := hlogk k (by omega) hk2.le
      have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      positivity)
    (by simp only [hg1]; have := hlogk Y (by omega) le_rfl; positivity)
  have hw2 := sum_weight_le h (K := Y) g2 (fun k hk1 hk2 => by
      simp only [hg2]
      have := (klog_mono (D := D) (k := k) (by omega) hDpos (by
        have := hlogk (k + 1) (by omega) (by omega); push_cast at this; exact this)).2
      apply one_div_le_one_div_of_le _ (by push_cast; exact this)
      have := hlogk k (by omega) hk2.le
      have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      positivity)
    (by simp only [hg2]; have := hlogk Y (by omega) le_rfl; positivity)
  have hs1 := sum_inv_klog_le (D := D) hY2 hYD hB
  have hs2 := sum_inv_klog_sq_le (D := D) hY2 hYD hB
  have hC0 : (0 : ℝ) ≤ C0B := by unfold C0B; norm_num
  have hl : (0 : ℝ) ≤ 0.017 * lam0 := by unfold lam0; norm_num
  have t1 : (∑ k ∈ Icc 2 Y, |Λ k - 1|) * C0B ≤ 2 * C0B * Y := by
    rw [hAY]; nlinarith
  have t2 : 0.014 * D * ∑ k ∈ Icc 2 Y, |Λ k - 1| * g1 k ≤
      D * (2 * 0.014 * (Real.log (Real.log D) - Real.log (Real.log ((D : ℝ) / Y)))) := by
    have := mul_le_mul_of_nonneg_left (hw1.trans (mul_le_mul_of_nonneg_left hs1 (by norm_num)))
      (by positivity : (0 : ℝ) ≤ 0.014 * D)
    linarith
  have t3 : 0.017 * lam0 * D * ∑ k ∈ Icc 2 Y, |Λ k - 1| * g2 k ≤
      D * (2 * (0.017 * lam0) * (1 / Real.log ((D : ℝ) / Y) - 1 / Real.log D)) := by
    have := mul_le_mul_of_nonneg_left (hw2.trans (mul_le_mul_of_nonneg_left hs2 (by norm_num)))
      (by positivity : (0 : ℝ) ≤ 0.017 * lam0 * D)
    linarith
  rw [mul_add]
  linarith
theorem bdry_tail (h : Inputs) {D Y : ℕ} (hYe : Real.exp 22 ≤ Y) (hYD : (Y : ℝ) < D)
    (hDY : Dmid ≤ D / Y) (hN0 : ∀ t : ℕ, X0 ≤ t → t < D → |N t| ≤ 0.017 * t)
    (hN1 : ∀ t : ℕ, Dmid ≤ t → t < D → |N t| ≤ 0.014 * t) :
    |ρ Y| * |M (D / Y)| ≤ C5 * Y / Real.log Y *
      (C0B + 0.014 * (((D : ℝ) / Y) / Real.log ((D : ℝ) / Y)) +
        0.017 * lam0 * (((D : ℝ) / Y) / Real.log ((D : ℝ) / Y) ^ 2)) := by
  have hρ := rho_S_nat h hYe
  have hDpos : (0 : ℝ) < D := lt_trans (lt_of_lt_of_le (Real.exp_pos 22) hYe) hYD
  have hYpos : (0 : ℝ) < Y := lt_of_lt_of_le (Real.exp_pos 22) hYe
  set u := D / Y with hu
  have hu2 : u < D := Nat.div_lt_self (by exact_mod_cast hDpos) (by
    have : (1 : ℝ) < Y := lt_of_lt_of_le (Real.one_lt_exp_iff.2 (by norm_num)) hYe
    exact_mod_cast this)
  have hX : X0 ≤ u := le_trans X0_le_Dmid hDY
  have hM := M_tail h hN0 hX hu2.le
  have hNu := hN1 u hDY hu2
  have hupos : (0 : ℝ) < u := by exact_mod_cast (by unfold X0 at hX; omega : 0 < u)
  have hue2 : Real.exp 2 ≤ (u : ℝ) := exp2_le_Dmid.trans (by exact_mod_cast hDY)
  have hue1 : Real.exp 1 ≤ (u : ℝ) := le_trans (Real.exp_le_exp.2 (by norm_num)) hue2
  have hlogu : 0 < Real.log (u : ℝ) := lt_of_lt_of_le one_pos (one_le_log_of hue1)
  have hur : (u : ℝ) ≤ D / Y := by rw [hu]; exact Nat.cast_div_le
  have h1 : |N u| / Real.log u ≤ 0.014 * (u / Real.log u) := by
    rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hNu hlogu.le
  have h2 := div_log_mono hue1 hur
  have h3 := div_log_sq_mono hue2 hur
  have hl : (0 : ℝ) ≤ 0.017 * lam0 := by unfold lam0; norm_num
  have hMu : |M u| ≤ C0B + 0.014 * (((D : ℝ) / Y) / Real.log ((D : ℝ) / Y)) +
      0.017 * lam0 * (((D : ℝ) / Y) / Real.log ((D : ℝ) / Y) ^ 2) := by
    have : 0.017 * lam0 * u / Real.log u ^ 2 ≤ 0.017 * lam0 * (((D : ℝ) / Y) / Real.log ((D : ℝ) / Y) ^ 2) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h3 hl
    have : 0.014 * (u / Real.log u) ≤ 0.014 * (((D : ℝ) / Y) / Real.log ((D : ℝ) / Y)) :=
      mul_le_mul_of_nonneg_left h2 (by norm_num)
    linarith
  exact mul_le_mul hρ hMu (abs_nonneg _) (by
    have : 0 < Real.log (Y : ℝ) := Real.log_pos (lt_of_lt_of_le (Real.one_lt_exp_iff.2 (by norm_num)) hYe)
    unfold C5; positivity)
theorem jsum_tail (h : Inputs) {D Y : ℕ} (hYe : Real.exp 22 ≤ Y) (hYD : (Y : ℝ) < D) :
    |∑ j ∈ Icc 1 (D / Y), (μ j : ℝ) * ρ (D / j)| ≤
      C5 * D * (κ * (Real.log (Real.log D / Real.log Y) + 2 / Real.log Y ^ 2) +
        (eHi - eLo) / Real.log Y + eLo / Real.log D) +
      (κ * (D / Y) + 2 * Real.sqrt ((D : ℝ) / Y) + 1) := by
  have hYpos : (0 : ℝ) < Y := lt_of_lt_of_le (Real.exp_pos 22) hYe
  have hDpos : (0 : ℝ) < D := lt_trans hYpos hYD
  have hY1 : (1 : ℝ) < Y := lt_of_lt_of_le (Real.one_lt_exp_iff.2 (by norm_num)) hYe
  have hYn : 0 < Y := by exact_mod_cast hYpos
  have hYDn : Y ≤ D := by exact_mod_cast hYD.le
  set J := D / Y with hJ
  have hJ1 : 1 ≤ J := (Nat.le_div_iff_mul_le hYn).2 (by omega)
  have hJr : (J : ℝ) ≤ D / Y := by rw [hJ]; exact Nat.cast_div_le
  have hpt : ∀ j ∈ Icc 1 J, |(μ j : ℝ) * ρ (D / j)| ≤
      C5 * D * ((μ j : ℝ) ^ 2 / (j * Real.log (D / j))) + (μ j : ℝ) ^ 2 := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := mem_Icc.1 hj
    have hjpos : (0 : ℝ) < j := by exact_mod_cast hj1
    have hv : (Y : ℝ) ≤ (D : ℝ) / j := by
      rw [le_div_iff₀ hjpos]
      have := (Nat.le_div_iff_mul_le hYn).1 hj2
      exact_mod_cast (by linarith [mul_comm j Y] : Y * j ≤ D)
    have hfl : D / j = ⌊(D : ℝ) / j⌋₊ := (Nat.floor_div_eq_div (K := ℝ) D j).symm
    have hρ := rho_S h (hYe.trans hv)
    rw [← hfl] at hρ
    have hlog : 0 < Real.log ((D : ℝ) / j) := Real.log_pos (by linarith)
    rw [abs_mul, abs_moebius_eq_sq]
    have hμ0 : 0 ≤ (μ j : ℝ) ^ 2 := sq_nonneg _
    calc (μ j : ℝ) ^ 2 * |ρ (D / j)| ≤ (μ j : ℝ) ^ 2 * (C5 * (D / j) / Real.log (D / j) + 1) :=
          mul_le_mul_of_nonneg_left hρ hμ0
      _ = C5 * D * ((μ j : ℝ) ^ 2 / (j * Real.log (D / j))) + (μ j : ℝ) ^ 2 := by field_simp
  have hmain : |∑ j ∈ Icc 1 J, (μ j : ℝ) * ρ (D / j)| ≤
      C5 * D * ∑ j ∈ Icc 1 J, (μ j : ℝ) ^ 2 / (j * Real.log (D / j)) + Q J := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hpt).trans (le_of_eq ?_))
    rw [sum_add_distrib, ← mul_sum]; rfl
  refine hmain.trans ?_
  have hJD : (J : ℝ) < D := lt_of_le_of_lt hJr (by rw [div_lt_iff₀ hYpos]; nlinarith)
  have h5d := sum_sq_div_log_le (J := J) (D := D) (eLo := eLo) (eHi := eHi) hJ1 hJD
    (fun i hi1 _ => Q1_bounds hi1)
  set L := Real.log D
  set l := Real.log (Y : ℝ)
  have hl0 : 0 < l := Real.log_pos hY1
  have hℓ : Real.log (J : ℝ) ≤ L - l := by
    have := Real.log_le_log (by exact_mod_cast hJ1) hJr
    rwa [Real.log_div hDpos.ne' hYpos.ne'] at this
  have hW : l ≤ L - Real.log J := by linarith
  have hWpos : 0 < L - Real.log J := lt_of_lt_of_le hl0 hW
  have hℓ0 : 0 ≤ Real.log (J : ℝ) := Real.log_nonneg (by exact_mod_cast hJ1)
  have hL0 : 0 < L := by linarith
  have hκ0 := κ_pos
  have hbound : κ * (Real.log (L / (L - Real.log J)) + 2 / (L - Real.log J) ^ 2) +
      (eHi - eLo) / (L - Real.log J) + eLo / L ≤
      κ * (Real.log (L / l) + 2 / l ^ 2) + (eHi - eLo) / l + eLo / L := by
    have a1 : Real.log (L / (L - Real.log J)) ≤ Real.log (L / l) :=
      Real.log_le_log (div_pos hL0 hWpos) (div_le_div_of_nonneg_left hL0.le hl0 hW)
    have a2 : 2 / (L - Real.log J) ^ 2 ≤ 2 / l ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hl0.le hW 2)
    have a3 : (eHi - eLo) / (L - Real.log J) ≤ (eHi - eLo) / l :=
      div_le_div_of_nonneg_left (by norm_num [eHi, eLo]) hl0 hW
    have := mul_le_mul_of_nonneg_left (add_le_add a1 a2) hκ0.le
    linarith
  have hQ := Q_le J
  have hsJ : Real.sqrt (J : ℝ) ≤ Real.sqrt ((D : ℝ) / Y) := Real.sqrt_le_sqrt hJr
  have hC5 : (0 : ℝ) ≤ C5 * D := by unfold C5; positivity
  have := mul_le_mul_of_nonneg_left (h5d.trans hbound) hC5
  have hκJ : κ * J ≤ κ * (D / Y) := mul_le_mul_of_nonneg_left hJr hκ0.le
  linarith
theorem exp22_ge : (10 ^ 9 : ℝ) ≤ Real.exp 22 := by
  have h := Real.exp_one_gt_d9
  have : Real.exp 22 = Real.exp 1 ^ 22 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  calc (10 ^ 9 : ℝ) ≤ 2.7182818283 ^ 22 := by norm_num
    _ ≤ Real.exp 1 ^ 22 := pow_le_pow_left₀ (by norm_num) h.le 22
theorem exp136_ge_Dmid : (Dmid : ℝ) ≤ Real.exp 136 := by
  have h1 := log_Dmid_le
  have hD : (0 : ℝ) < Dmid := by unfold Dmid; norm_num
  calc (Dmid : ℝ) = Real.exp (Real.log Dmid) := (Real.exp_log hD).symm
    _ ≤ Real.exp 136 := Real.exp_le_exp.2 (by linarith)
theorem eps_small {D Y : ℝ} {l : ℝ} (hD : (Dend : ℝ) ≤ D) (hY : 10 ^ 9 ≤ Y) (hl : 1 ≤ l)
    (hDY : (Dmid : ℝ) ≤ D / Y) :
    (2 + C0B) / D + 2 * C0B * Y / D + C5 * C0B * Y / (l * D) + κ / Y + 2 * Real.sqrt (D / Y) / D
      ≤ 1 / 10 ^ 8 := by
  have hC0B : C0B = 1743 := rfl
  have hC5 : C5 = 0.0077629 := rfl
  have hDend : (Dend : ℝ) = 306985 * 10 ^ 64 := by unfold Dend; norm_num
  have hDmid : (Dmid : ℝ) = 942467 * 10 ^ 53 := by unfold Dmid; norm_num
  rw [hC0B, hC5]
  rw [hDend] at hD
  rw [hDmid] at hDY
  have hDpos : (0 : ℝ) < D := lt_of_lt_of_le (by norm_num) hD
  have hYpos : (0 : ℝ) < Y := lt_of_lt_of_le (by norm_num) hY
  have hYD : Y / D ≤ 1 / (942467 * 10 ^ 53) := by
    rw [div_le_div_iff₀ hDpos (by norm_num), one_mul]
    rw [le_div_iff₀ hYpos] at hDY; linarith
  have h1 : (2 + 1743) / D ≤ (2 + 1743) / (306985 * 10 ^ 64 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD
  have h2 : 2 * 1743 * Y / D = 2 * 1743 * (Y / D) := by ring
  have h3 : 0.0077629 * 1743 * Y / (l * D) ≤ 0.0077629 * 1743 * (Y / D) := by
    rw [show 0.0077629 * 1743 * Y / (l * D) = 0.0077629 * 1743 * (Y / D) / l by
      field_simp]
    exact div_le_self (by positivity) hl
  have h4 : κ / Y ≤ 0.6079274 / 10 ^ 9 := div_le_div₀ (by norm_num) κ_hi (by norm_num) hY
  have h5 : 2 * Real.sqrt (D / Y) / D ≤ 2 / Real.sqrt D := by
    have hsD : Real.sqrt (D / Y) ≤ Real.sqrt D :=
      Real.sqrt_le_sqrt (div_le_self hDpos.le (by linarith))
    have hsDpos : 0 < Real.sqrt D := Real.sqrt_pos.2 hDpos
    have hsq : Real.sqrt D * Real.sqrt D = D := Real.mul_self_sqrt hDpos.le
    calc 2 * Real.sqrt (D / Y) / D ≤ 2 * Real.sqrt D / D := by gcongr
      _ = 2 / Real.sqrt D := by
          rw [div_eq_div_iff hDpos.ne' hsDpos.ne', mul_assoc, hsq]
  have h6 : (10 ^ 20 : ℝ) ≤ Real.sqrt D := by
    rw [Real.le_sqrt (by norm_num) hDpos.le]; nlinarith
  have h7 : 2 / Real.sqrt D ≤ 2 / 10 ^ 20 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) h6
  have h8 : 2 * 1743 * (Y / D) ≤ 2 * 1743 * (1 / (942467 * 10 ^ 53)) :=
    mul_le_mul_of_nonneg_left hYD (by norm_num)
  have h9 : 0.0077629 * 1743 * (Y / D) ≤ 0.0077629 * 1743 * (1 / (942467 * 10 ^ 53)) :=
    mul_le_mul_of_nonneg_left hYD (by norm_num)
  have : (2 + 1743) / (306985 * 10 ^ 64 : ℝ) + 2 * 1743 * (1 / (942467 * 10 ^ 53)) +
      0.0077629 * 1743 * (1 / (942467 * 10 ^ 53)) + 0.6079274 / 10 ^ 9 + 2 / 10 ^ 20 ≤
      (1 / 10 ^ 8 : ℝ) := by norm_num
  linarith
theorem prop10 (h : Inputs) (hc : CellsResult) : ∀ D : ℕ, Dend ≤ D → |N D| ≤ 0.014 * D := by
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
  intro hD
  have hN0 : ∀ t : ℕ, X0 ≤ t → t < D → |N t| ≤ 0.017 * t := by
    intro t h1 h2
    by_cases ht : t < Dend
    · exact hc.nuBar t h1 ht
    · have := ih t h2 (by omega)
      have : (0 : ℝ) ≤ t := by positivity
      nlinarith
  have hN1 : ∀ t : ℕ, Dmid ≤ t → t < D → |N t| ≤ 0.014 * t := by
    intro t h1 h2
    by_cases ht : t < Dend
    · exact hc.nuInf t h1 ht
    · exact ih t h2 (by omega)
  have hDe : (Dend : ℝ) ≤ D := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < D := lt_of_lt_of_le (by unfold Dend; norm_num) hDe
  set L := Real.log D with hLdef
  have hL : 160 ≤ L := log_Dend_ge.trans (Real.log_le_log (by unfold Dend; norm_num) hDe)
  have hDexp : (D : ℝ) = Real.exp L := (Real.exp_log hDpos).symm
  set Y := ⌊(D : ℝ) ^ ((3 : ℝ) / 20)⌋₊ with hYdef
  have hrp : (D : ℝ) ^ ((3 : ℝ) / 20) = Real.exp (3 / 20 * L) := by
    rw [Real.rpow_def_of_pos hDpos, ← hLdef]; congr 1; ring
  have hY1 : (Y : ℝ) ≤ Real.exp (3 / 20 * L) := by
    rw [← hrp]; exact Nat.floor_le (by positivity)
  have hY2 : Real.exp (3 / 20 * L) < Y + 1 := by rw [← hrp]; exact Nat.lt_floor_add_one _
  have he24 : Real.exp 24 ≤ Real.exp (3 / 20 * L) := Real.exp_le_exp.2 (by linarith)
  have he22 : Real.exp 22 + 1 ≤ Real.exp 24 := by
    have : Real.exp 24 = Real.exp 22 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    have h2 : 3 ≤ Real.exp 2 := by
      have := Real.add_one_le_exp 2; linarith
    have : 1 ≤ Real.exp 22 := Real.one_le_exp (by norm_num)
    nlinarith
  have hYe : Real.exp 22 ≤ Y := by linarith
  have hY9 : (10 ^ 9 : ℝ) ≤ Y := exp22_ge.trans hYe
  have hYpos : (0 : ℝ) < Y := lt_of_lt_of_le (by norm_num) hY9
  have hYn : 2 ≤ Y := by
    have : (2 : ℝ) ≤ Y := le_trans (by norm_num) hY9
    exact_mod_cast this
  set l := Real.log (Y : ℝ) with hldef
  have hl2 : l ≤ 3 / 20 * L := by
    rw [hldef, show 3 / 20 * L = Real.log (Real.exp (3 / 20 * L)) by rw [Real.log_exp]]
    exact Real.log_le_log hYpos hY1
  have hl1 : 3 / 20 * L - 1 / 10 ^ 9 ≤ l := by
    have h1 : 3 / 20 * L < Real.log ((Y : ℝ) + 1) := by
      rw [show 3 / 20 * L = Real.log (Real.exp (3 / 20 * L)) by rw [Real.log_exp]]
      exact Real.log_lt_log (Real.exp_pos _) hY2
    have h2 : Real.log ((Y : ℝ) + 1) - l ≤ 1 / Y := log_succ_sub_le (by omega)
    have h3 : 1 / (Y : ℝ) ≤ 1 / 10 ^ 9 := one_div_le_one_div_of_le (by norm_num) hY9
    linarith
  have hl0 : 1 ≤ l := by linarith
  have hYD : (Y : ℝ) < D := by
    rw [hDexp]; exact lt_of_le_of_lt hY1 (Real.exp_lt_exp.2 (by linarith))
  have hDYr : (Dmid : ℝ) ≤ (D : ℝ) / Y := by
    refine exp136_ge_Dmid.trans ?_
    rw [le_div_iff₀ hYpos, hDexp]
    calc Real.exp 136 * Y ≤ Real.exp (17 / 20 * L) * Real.exp (3 / 20 * L) :=
          mul_le_mul (Real.exp_le_exp.2 (by linarith)) hY1 hYpos.le (Real.exp_pos _).le
      _ = Real.exp L := by rw [← Real.exp_add]; ring_nf
  have hDY : Dmid ≤ D / Y := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]; exact Nat.le_floor hDYr
  have hlogDY : Real.log ((D : ℝ) / Y) = L - l := Real.log_div hDpos.ne' hYpos.ne'
  have hB : 4 ≤ Real.log ((D : ℝ) / Y) := by rw [hlogDY]; linarith
  have hLl : 0 < L - l := by linarith
  -- Lemma 1 at `(D, Y)`
  have hYDn : Y ≤ D := by exact_mod_cast hYD.le
  have hS := schoenfeld_identity (x := D) (y := Y) (by omega) hYDn
  have hk := ksum_tail h hYn hYD hDY hN0 hN1 hB
  have hb := bdry_tail h hYe hYD hDY hN0 hN1
  have hj := jsum_tail h hYe hYD
  have hMD := M_tail h hN0 (le_trans X0_le_Dmid (le_trans Dmid_le_Dend hD)) le_rfl
  rw [hlogDY] at hk hb
  rw [← hldef, ← hLdef] at hj
  have hksum : |∑ k ∈ Icc 2 Y, (Λ k - 1) * M (D / k)| ≤ ∑ k ∈ Icc 2 Y, |Λ k - 1| * |M (D / k)| :=
    (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun k _ => abs_mul _ _))
  have hNtri : |N D| ≤ |M D| + 1 + |∑ k ∈ Icc 2 Y, (Λ k - 1) * M (D / k)| +
      |∑ j ∈ Icc 1 (D / Y), (μ j : ℝ) * ρ (D / j)| + |ρ Y| * |M (D / Y)| := by
    have e : N D = M D - ∑ k ∈ Icc 2 Y, (Λ k - 1) * M (D / k) -
        ∑ j ∈ Icc 1 (D / Y), (μ j : ℝ) * ρ (D / j) + ρ Y * M (D / Y) - 1 := by linarith
    rw [e, ← abs_mul]
    have a1 := abs_sub (M D - ∑ k ∈ Icc 2 Y, (Λ k - 1) * M (D / k) -
      ∑ j ∈ Icc 1 (D / Y), (μ j : ℝ) * ρ (D / j) + ρ Y * M (D / Y)) 1
    have a2 := abs_add_le (M D - ∑ k ∈ Icc 2 Y, (Λ k - 1) * M (D / k) -
      ∑ j ∈ Icc 1 (D / Y), (μ j : ℝ) * ρ (D / j)) (ρ Y * M (D / Y))
    have a3 := abs_sub (M D - ∑ k ∈ Icc 2 Y, (Λ k - 1) * M (D / k))
      (∑ j ∈ Icc 1 (D / Y), (μ j : ℝ) * ρ (D / j))
    have a4 := abs_sub (M D) (∑ k ∈ Icc 2 Y, (Λ k - 1) * M (D / k))
    rw [abs_one] at a1
    linarith
  -- rewrite the boundary bound in units of `D`
  have hb' : |ρ Y| * |M (D / Y)| ≤ C5 * C0B * Y / l +
      D * (C5 * (0.014 / (l * (L - l)) + 0.017 * lam0 / (l * (L - l) ^ 2))) := by
    rw [← hldef] at hb
    refine hb.trans (le_of_eq ?_)
    have hl' : l ≠ 0 := by linarith
    have hLl' : L - l ≠ 0 := hLl.ne'
    have hYne : (Y : ℝ) ≠ 0 := hYpos.ne'
    field_simp
    ring
  -- the numerical lemma
  set ε := (2 + C0B) / D + 2 * C0B * Y / D + C5 * C0B * Y / (l * D) + κ / Y +
    2 * Real.sqrt ((D : ℝ) / Y) / D with hε
  have hε1 := eps_small (D := D) (Y := Y) (l := l) hDe hY9 hl0 hDYr
  have hε0 : 0 ≤ ε := by
    rw [hε]
    have hk0 := κ_pos.le
    have hc0 : (0 : ℝ) ≤ C0B := by norm_num [C0B]
    have hc5 : (0 : ℝ) ≤ C5 := by norm_num [C5]
    have hlD : 0 ≤ l * (D : ℝ) := mul_nonneg (by linarith) hDpos.le
    have t1 : 0 ≤ (2 + C0B) / (D : ℝ) := div_nonneg (by linarith) hDpos.le
    have t2 : 0 ≤ 2 * C0B * (Y : ℝ) / D :=
      div_nonneg (mul_nonneg (mul_nonneg two_pos.le hc0) hYpos.le) hDpos.le
    have t3 : 0 ≤ C5 * C0B * (Y : ℝ) / (l * D) :=
      div_nonneg (mul_nonneg (mul_nonneg hc5 hc0) hYpos.le) hlD
    have t4 : 0 ≤ κ / (Y : ℝ) := div_nonneg hk0 hYpos.le
    have t5 : 0 ≤ 2 * Real.sqrt ((D : ℝ) / Y) / D :=
      div_nonneg (mul_nonneg two_pos.le (Real.sqrt_nonneg _)) hDpos.le
    linarith
  have hnum := tail_numeric hL hl1 hl2 hε0 hε1
  -- assemble: `|N(D)| (1 − 1/L) ≤ D · 0.014 (1 − 1/L)`
  have hM' : |M D| ≤ C0B + |N D| / L + 0.017 * lam0 * D / L ^ 2 := hMD
  have hL0 : 0 < L := by linarith
  have key : |N D| * (1 - 1 / L) ≤ D * (2 * 0.014 * (Real.log L - Real.log (L - l)) +
      2 * (0.017 * lam0) * (1 / (L - l) - 1 / L) +
      C5 * (0.014 / (l * (L - l)) + 0.017 * lam0 / (l * (L - l) ^ 2)) +
      C5 * (κ * (Real.log (L / l) + 2 / l ^ 2) + (eHi - eLo) / l + eLo / L) +
      0.017 * lam0 / L ^ 2 + ε) := by
    have e1 : |N D| * (1 - 1 / L) = |N D| - |N D| / L := by ring
    have e2 : D * ε = (2 + C0B) + 2 * C0B * Y + C5 * C0B * Y / l + κ * (D / Y) +
        2 * Real.sqrt ((D : ℝ) / Y) := by
      rw [hε]; field_simp
    have e3 : (0.017 * lam0 * D / L ^ 2 : ℝ) = D * (0.017 * lam0 / L ^ 2) := by ring
    rw [← hLdef] at hk
    linarith only [hNtri, hM', hksum, hk, hj, hb', e1, e2, e3]
  have hfac : 0 < 1 - 1 / L := by
    rw [sub_pos, div_lt_one hL0]; linarith
  have := le_trans key (mul_le_mul_of_nonneg_left hnum hDpos.le)
  have h2 : |N D| * (1 - 1 / L) ≤ 0.014 * D * (1 - 1 / L) := by
    have e4 : (D : ℝ) * (0.014 * (1 - 1 / L)) = 0.014 * D * (1 - 1 / L) := by ring
    linarith only [this, e4]
  exact le_of_mul_le_mul_right h2 hfac
theorem log_Dend_le : Real.log Dend ≤ (160.1 : ℝ) := by
  have h2 : LogCert.logHi Dend ≤ (160.1 : ℚ) := by unfold Dend; decide +kernel
  calc Real.log Dend = Real.log ((Dend : ℚ) : ℝ) := by norm_num
    _ ≤ ((LogCert.logHi Dend : ℚ) : ℝ) := LogCert.le_logHi (by unfold Dend; norm_num)
    _ ≤ ((160.1 : ℚ) : ℝ) := Rat.cast_le.mpr h2
    _ = 160.1 := by norm_num
theorem exp5_le_Dmid : Real.exp 5 ≤ (Dmid : ℝ) := by
  have : Real.exp 5 ≤ 3 ^ 5 := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) 5
  have h2 : (3 : ℝ) ^ 5 ≤ Dmid := by unfold Dmid; norm_num
  linarith
theorem exp1_le_Dend : Real.exp 1 ≤ (Dend : ℝ) := by
  have h2 : (3 : ℝ) ≤ Dend := by unfold Dend; norm_num
  linarith [Real.exp_one_lt_d9]
theorem S_split {n : ℕ} (hn : X0 ≤ n) : S n ≤ S X0 + ∑ t ∈ Ico X0 n, |M t| / t := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm1 : 1 ≤ m := le_trans (by unfold X0; norm_num) hm
    rw [S_succ hm1, sum_Ico_succ_top hm]
    have h1 := log_one_add_inv_le m hm1
    have h2 : |M m| * Real.log (1 + 1 / (m : ℝ)) ≤ |M m| / m := by
      rw [show |M m| / (m : ℝ) = |M m| * (1 / m) by ring]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    linarith
theorem sum_inv_le_two_log {a n : ℕ} (ha : 1 ≤ a) (han : a ≤ n) :
    ∑ t ∈ Ico a n, 1 / (t : ℝ) ≤ 2 * (Real.log n - Real.log a) := by
  induction n, han using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Ico_succ_top hm]
    have hm1 : 1 ≤ m := le_trans ha hm
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have h1 := log_one_add_ge (v := 1 / (m : ℝ)) (by positivity)
    have h2 := log_succ_sub_log hm1
    have e : 2 * (1 / (m : ℝ)) / (2 + 1 / m) = 2 / (2 * m + 1) := by
      field_simp
    rw [e] at h1
    have h3 : 1 / (m : ℝ) ≤ 2 * (2 / (2 * m + 1)) := by
      rw [div_le_iff₀ hmpos, show 2 * (2 / (2 * (m : ℝ) + 1)) * m = 4 * m / (2 * m + 1) by ring,
        le_div_iff₀ (by positivity)]
      linarith
    push_cast
    linarith
theorem sum_inv_log_const {n : ℕ} (hn : X0 ≤ n) :
    ∑ t ∈ Ico X0 n, 1 / Real.log t ≤ n / 20.72 := by
  induction n, hn using Nat.le_induction with
  | base => simp; positivity
  | succ m hm ih =>
    rw [sum_Ico_succ_top hm]
    have hl : 20.72 ≤ Real.log m :=
      log_X0_ge.trans (Real.log_le_log (by unfold X0; norm_num) (by exact_mod_cast hm))
    have : 1 / Real.log m ≤ 1 / 20.72 := one_div_le_one_div_of_le (by norm_num) hl
    push_cast
    have e : ((m : ℝ) + 1) / 20.72 = m / 20.72 + 1 / 20.72 := by ring
    rw [e]
    linarith
theorem log_sq_div_le {x : ℝ} (hx : (Dend : ℝ) ≤ x) : Real.log x ^ 2 / x ≤ 16 / 10 ^ 34 := by
  have hx0 : 0 < x := lt_of_lt_of_le (by unfold Dend; norm_num) hx
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx0.le]; ring
  have h2 := log_le_two_sqrt hs
  have h3 : Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by linarith
  have hL0 : 0 ≤ Real.log x := by
    have : (1 : ℝ) ≤ x := le_trans (by unfold Dend; norm_num) hx
    exact Real.log_nonneg this
  have h4 : Real.log x ^ 2 ≤ 16 * Real.sqrt x := by
    have := Real.sq_sqrt hs.le
    nlinarith
  have h5 : (10 ^ 34 : ℝ) ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by norm_num) hx0.le]
    have : (Dend : ℝ) = 306985 * 10 ^ 64 := by unfold Dend; norm_num
    rw [this] at hx
    nlinarith
  have h6 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  calc Real.log x ^ 2 / x ≤ 16 * Real.sqrt x / x := div_le_div_of_nonneg_right h4 hx0.le
    _ = 16 / Real.sqrt x := by rw [div_eq_div_iff hx0.ne' hs.ne', mul_assoc, h6]
    _ ≤ 16 / 10 ^ 34 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) h5
theorem tail (h : Inputs) (hc : CellsResult) {n : ℕ} (hn : Dend ≤ n) :
    |msum n| * Real.log (n + 1) ≤ 0.03 := by
  have hP := prop10 h hc
  have hN0 : ∀ t : ℕ, X0 ≤ t → t < n → |N t| ≤ 0.017 * t := by
    intro t h1 h2
    by_cases ht : t < Dend
    · exact hc.nuBar t h1 ht
    · have := hP t (by omega)
      have : (0 : ℝ) ≤ t := by positivity
      linarith
  have hDmn : Dmid ≤ n := le_trans Dmid_le_Dend hn
  have hX0n : X0 ≤ n := le_trans X0_le_Dmid hDmn
  have hxe : (Dend : ℝ) ≤ n := by exact_mod_cast hn
  have hDend0 : (0 : ℝ) < Dend := by unfold Dend; norm_num
  have hx : (0 : ℝ) < n := lt_of_lt_of_le hDend0 hxe
  have hC0B : (0 : ℝ) ≤ C0B := by norm_num [C0B]
  have hlam : lam0 = 1.107 := rfl
  set L := Real.log (n : ℝ) with hLdef
  have hL : 160 ≤ L := log_Dend_ge.trans (Real.log_le_log hDend0 hxe)
  have hL0 : 0 < L := by linarith
  -- `|M(n)|`
  have hMn : |M n| ≤ C0B + 0.014 * n / L + 0.017 * lam0 * n / L ^ 2 := by
    have h1 := M_tail h hN0 hX0n le_rfl
    have h2 := hP n hn
    have h3 : |N n| / L ≤ 0.014 * n / L := div_le_div_of_nonneg_right h2 hL0.le
    rw [← hLdef] at h1
    linarith
  -- `S(n)`
  have hS : S n ≤ I0B + 2 * C0B * L + 0.017 * (Dmid / 20.72) + 0.014 * ((n : ℝ) / (L - 2)) +
      0.017 * lam0 * (lam0 * n / L ^ 2) := by
    have h1 := S_split hX0n
    have h2 := S_X0_le h
    have hpt : ∀ t ∈ Ico X0 n, |M t| / t ≤ C0B * (1 / (t : ℝ)) +
        0.017 * lam0 * (1 / Real.log t ^ 2) + |N t| / t * (1 / Real.log t) := by
      intro t ht
      rw [mem_Ico] at ht
      have hM := M_tail h hN0 ht.1 ht.2.le
      have ht1 : 1 < t := lt_of_lt_of_le (by unfold X0; norm_num) ht.1
      have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
      have hlt : 0 < Real.log t := Real.log_pos (by exact_mod_cast ht1)
      rw [div_le_iff₀ htpos]
      have e : (C0B * (1 / (t : ℝ)) + 0.017 * lam0 * (1 / Real.log t ^ 2) +
          |N t| / t * (1 / Real.log t)) * t =
          C0B + |N t| / Real.log t + 0.017 * lam0 * t / Real.log t ^ 2 := by
        field_simp
        ring
      linarith
    have hsum := sum_le_sum hpt
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
    have hA1 : ∑ t ∈ Ico X0 n, 1 / (t : ℝ) ≤ 2 * L := by
      have h3 := sum_inv_le_two_log (a := X0) (n := n) (by unfold X0; norm_num) hX0n
      have h4 : 0 ≤ Real.log (X0 : ℝ) := by linarith [log_X0_ge]
      rw [← hLdef] at h3
      linarith
    have hA4 : ∑ t ∈ Ico X0 n, 1 / Real.log t ^ 2 ≤ lam0 * n / L ^ 2 := sum_inv_log_sq_le hX0n
    have hsplit := sum_Ico_consecutive (fun t : ℕ => |N t| / t * (1 / Real.log t)) X0_le_Dmid hDmn
    have hB1 : ∑ t ∈ Ico X0 Dmid, |N t| / t * (1 / Real.log t) ≤ 0.017 * (Dmid / 20.72) := by
      calc _ ≤ ∑ t ∈ Ico X0 Dmid, 0.017 * (1 / Real.log t) := by
            refine sum_le_sum fun t ht => ?_
            rw [mem_Ico] at ht
            have ht1 : 1 < t := lt_of_lt_of_le (by unfold X0; norm_num) ht.1
            have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
            have hlt : 0 < Real.log t := Real.log_pos (by exact_mod_cast ht1)
            apply mul_le_mul_of_nonneg_right _ (one_div_pos.2 hlt).le
            rw [div_le_iff₀ htpos]; exact hN0 t ht.1 (by omega)
        _ = 0.017 * ∑ t ∈ Ico X0 Dmid, 1 / Real.log t := by rw [mul_sum]
        _ ≤ 0.017 * (Dmid / 20.72) :=
            mul_le_mul_of_nonneg_left (sum_inv_log_const X0_le_Dmid) (by norm_num)
    have hB2 : ∑ t ∈ Ico Dmid n, |N t| / t * (1 / Real.log t) ≤ 0.014 * ((n : ℝ) / (L - 2)) := by
      calc _ ≤ ∑ t ∈ Ico Dmid n, 0.014 * (1 / Real.log t) := by
            refine sum_le_sum fun t ht => ?_
            rw [mem_Ico] at ht
            have ht1 : 1 < t := lt_of_lt_of_le (by unfold Dmid; norm_num) ht.1
            have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
            have hlt : 0 < Real.log t := Real.log_pos (by exact_mod_cast ht1)
            apply mul_le_mul_of_nonneg_right _ (one_div_pos.2 hlt).le
            rw [div_le_iff₀ htpos]
            by_cases htD : t < Dend
            · exact hc.nuInf t ht.1 htD
            · exact hP t (by omega)
        _ = 0.014 * ∑ t ∈ Ico Dmid n, 1 / Real.log t := by rw [mul_sum]
        _ ≤ 0.014 * ((n : ℝ) / (L - 2)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            have h3 := sum_inv_log_le exp5_le_Dmid hDmn
            rw [← hLdef] at h3
            have h4 : 20.72 ≤ Real.log (Dmid : ℝ) :=
              log_X0_ge.trans (Real.log_le_log (by unfold X0; norm_num)
                (by exact_mod_cast X0_le_Dmid))
            have h5 : 0 ≤ (Dmid : ℝ) / (Real.log Dmid - 2) :=
              div_nonneg (Nat.cast_nonneg Dmid) (by linarith only [h4])
            linarith only [h3, h5]
    have hc1 : C0B * ∑ t ∈ Ico X0 n, 1 / (t : ℝ) ≤ C0B * (2 * L) :=
      mul_le_mul_of_nonneg_left hA1 hC0B
    have hc2 : 0.017 * lam0 * ∑ t ∈ Ico X0 n, 1 / Real.log t ^ 2 ≤
        0.017 * lam0 * (lam0 * n / L ^ 2) :=
      mul_le_mul_of_nonneg_left hA4 (by rw [hlam]; norm_num)
    linarith
  -- El Marraki
  have hn1 : 1 ≤ n := le_trans (by unfold Dend; norm_num) hn
  have hel := el_marraki (x := n) hn1
  rw [← hLdef] at hel
  set K : ℝ := C0B + I0B + 0.017 * (Dmid / 20.72) with hK
  set A : ℝ := 0.014 / L + 0.014 / (L - 2) + 0.017 * lam0 * (1 + lam0) / L ^ 2 + K / n +
    (2 * C0B + 1) * (L / n) with hA
  have hL2 : L - 2 ≠ 0 := by linarith
  have hmA : |msum n| ≤ A := by
    have hsum : |M n| + S n + L ≤ n * A := by
      have e : (n : ℝ) * A = 0.014 * n / L + 0.014 * ((n : ℝ) / (L - 2)) +
          0.017 * lam0 * n / L ^ 2 + 0.017 * lam0 * (lam0 * n / L ^ 2) + K + (2 * C0B + 1) * L := by
        rw [hA]
        field_simp
        ring
      rw [e, hK]
      linarith
    have e2 : |M n| / n + S n / n + L / n = (|M n| + S n + L) / n := by ring
    have h3 : (|M n| + S n + L) / n ≤ A := by
      rw [div_le_iff₀ hx]; linarith
    linarith
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hmA
  have hlog1 : Real.log ((n : ℝ) + 1) ≤ L + 1 / n := by
    have := log_succ_sub_le (t := n) hn1
    rw [← hLdef] at this
    linarith
  have hlog1pos : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  have step1 : |msum n| * Real.log (n + 1) ≤ A * (L + 1 / n) :=
    mul_le_mul hmA hlog1 hlog1pos hA0
  -- the pieces
  have hK0 : 0 ≤ K := by rw [hK]; unfold C0B I0B Dmid; norm_num
  have q4 : L / n ≤ 160.1 / Dend :=
    (log_div_anti exp1_le_Dend hxe).trans (div_le_div_of_nonneg_right log_Dend_le hDend0.le)
  have q5 : L ^ 2 / n ≤ 16 / 10 ^ 34 := log_sq_div_le hxe
  have q6 : 1 / (n : ℝ) ≤ 1 / Dend := one_div_le_one_div_of_le hDend0 hxe
  have q7 : K / n ≤ K / Dend := div_le_div_of_nonneg_left hK0 hDend0 hxe
  have q2 : L * (0.014 / (L - 2)) ≤ 0.014 * (1 + 2 / 158) := by
    have e : L * (0.014 / (L - 2)) = 0.014 * (1 + 2 / (L - 2)) := by
      field_simp; ring
    have : 2 / (L - 2) ≤ 2 / 158 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    rw [e]; linarith
  have q2' : 0.014 / (L - 2) ≤ 0.014 / 158 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have q1' : 0.014 / L ≤ 0.014 / 160 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
  have hc3 : 0.017 * lam0 * (1 + lam0) = 0.017 * 1.107 * 2.107 := by rw [hlam]; norm_num
  have q3 : L * (0.017 * lam0 * (1 + lam0) / L ^ 2) ≤ 0.017 * 1.107 * 2.107 / 160 := by
    have e : L * (0.017 * lam0 * (1 + lam0) / L ^ 2) = 0.017 * 1.107 * 2.107 / L := by
      rw [hc3]; field_simp
    rw [e]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
  have q3' : 0.017 * lam0 * (1 + lam0) / L ^ 2 ≤ 0.017 * 1.107 * 2.107 / 160 ^ 2 := by
    rw [hc3]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
  have hC1 : (0 : ℝ) ≤ 2 * C0B + 1 := by linarith
  have q8 : (2 * C0B + 1) * (L / n) ≤ (2 * C0B + 1) * (160.1 / Dend) :=
    mul_le_mul_of_nonneg_left q4 hC1
  have hA1 : A ≤ 1 := by
    have : 0.014 / 160 + 0.014 / 158 + 0.017 * 1.107 * 2.107 / 160 ^ 2 + K / Dend +
        (2 * C0B + 1) * (160.1 / Dend) ≤ (1 : ℝ) := by
      rw [hK]; unfold C0B I0B Dend Dmid; norm_num
    rw [hA]; linarith
  have e3 : A * (L + 1 / n) = 0.014 + L * (0.014 / (L - 2)) +
      L * (0.017 * lam0 * (1 + lam0) / L ^ 2) + K * (L / n) + (2 * C0B + 1) * (L ^ 2 / n) +
      A * (1 / n) := by
    rw [hA]; field_simp
  have q9 : K * (L / n) ≤ K * (160.1 / Dend) := mul_le_mul_of_nonneg_left q4 hK0
  have q10 : (2 * C0B + 1) * (L ^ 2 / n) ≤ (2 * C0B + 1) * (16 / 10 ^ 34) :=
    mul_le_mul_of_nonneg_left q5 hC1
  have q11 : A * (1 / n) ≤ 1 * (1 / Dend) :=
    mul_le_mul hA1 q6 (by positivity) zero_le_one
  have hfin : 0.014 + 0.014 * (1 + 2 / 158) + 0.017 * 1.107 * 2.107 / 160 + K * (160.1 / Dend) +
      (2 * C0B + 1) * (16 / 10 ^ 34) + 1 * (1 / Dend) ≤ (0.03 : ℝ) := by
    rw [hK]; unfold C0B I0B Dend Dmid; norm_num
  linarith
end TernaryGoldbach.RSBounds.Moebius003
end

section
namespace GoldbachPackedLambdaCheckpoints
open TernaryGoldbach.RSBounds.LambdaInputs Finset Real
open scoped ArithmeticFunction.vonMangoldt
def packed : ℕ := 3575474930652524780006684762677817401764658687626146362839956475215826268916022191494300459075338890372010597408338271677095830279206716475235785192634084415708213610644461268611143346180989528815852353560010115589451431959188464086899030098495849331036876123806536844347600701324090318591795485695343764361686235470748277036506711786671240090374179833729291739221819824087658130489117273551171525444515606586140603096793194690604887536081899305346853473869802335797893160076800041827147779898135076682896650820415942733903034627926488380092890830668986611543845831009979930768200874760620625762651165205217124011462063822335235247002672137782541783289198239973991404171300640416285899976788645974236835456682990486859243791134080307498400445161338423186215623605791371249948403548866287214400803925801555260065349441645659023109145412104151123775393968172922632808579513123404711145433180854025615575505157112384738596720564980049875057692067638652331668932053790695714326605036405958938343213540828297959918757185090922599752985993263622731606560295878658
def word (i : ℕ) : ℕ := packed / 2^(78*i)
def atN (i : ℕ) : ℕ := word i % 2^21
def lowG (i : ℕ) : ℕ := word i / 2^21 % 2^25
def lowH (i : ℕ) : ℕ := word i / 2^46 % 2^32
def row (i : ℕ) : GHRow := ⟨atN i,lowG i,lowG i+3,lowH i,lowH i+3⟩
set_option maxRecDepth 4000 in
theorem rows_eq : (List.range 45).map row = ghTable := by rfl
def Points : Prop := ∀ i : ℕ, i<45 → ∀ b : Bool,
  let q := if b then lowH i else lowG i
  let x := ∑ k ∈ Icc 2 (atN i), |Λ k-1| / (if b then sqrt k else (k:ℝ))
  (q:ℝ)/10^6 ≤ x ∧ x ≤ (q+3:ℕ)/10^6
theorem points_iff : Points ↔ GHBounds := by
  constructor
  · intro checked r member
    rw [←rows_eq] at member
    obtain ⟨i,inside,rfl⟩ := List.mem_map.mp member
    have g := checked i (List.mem_range.mp inside) false
    have h := checked i (List.mem_range.mp inside) true
    exact ⟨g.1,g.2,h.1,h.2⟩
  · intro checked i inside b
    have member : row i ∈ ghTable := by
      rw [←rows_eq]
      exact List.mem_map.mpr ⟨i,List.mem_range.mpr inside,rfl⟩
    have h := checked (row i) member
    cases b
    · exact ⟨h.1,h.2.1⟩
    · exact ⟨h.2.2.1,h.2.2.2⟩
end GoldbachPackedLambdaCheckpoints
end

open TernaryGoldbach.RSBounds
open TernaryGoldbach.RSBounds.Moebius003

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R2_H4_R1.H2 := by
  intro x hx weights far finite mertens small
  have h : Inputs := ⟨far, finite, mertens, weights.1, GoldbachPackedLambdaCheckpoints.points_iff.mp weights.2⟩
  have hn : 11815 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have estimate : |msum ⌊x⌋₊| * Real.log ((⌊x⌋₊ : ℝ) + 1) ≤ 0.03 := by
    by_cases low : ⌊x⌋₊ ≤ 600000
    · exact small _ hn low
    by_cases mid : ⌊x⌋₊ < X0
    · exact range2 h (by omega) mid
    have cellsDone := cells h
    by_cases high : ⌊x⌋₊ < Dend
    · exact cellsDone.mBound _ (le_of_not_gt mid) high
    · exact tail h cellsDone (le_of_not_gt high)
  change |msum ⌊x⌋₊| ≤ 0.03 / Real.log x
  have logs := Real.log_le_log (by linarith : 0 < x) (Nat.lt_floor_add_one x).le
  exact (le_div_iff₀ (Real.log_pos (by linarith : 1 < x))).mpr
    ((mul_le_mul_of_nonneg_left logs (abs_nonneg _)).trans estimate)
