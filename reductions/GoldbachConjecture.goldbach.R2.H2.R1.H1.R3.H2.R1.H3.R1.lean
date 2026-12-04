import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1

/-! The 208 intervals in Helfgott's Möbius estimate supply bounds on Mertens sums and
their accumulated logarithmic weight. A uniform El Marraki estimate interpolates each
interval from the seed at one billion and its two endpoints. -/
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1
open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, 10^9 ≤ n → n < 306985 * 10^64 →
    ∃ a b : ℕ, ∃ eta T L : ℝ, 10^9 ≤ a ∧ a ≤ n ∧ n < b ∧
      ((∀ t : ℕ, a ≤ t → t < b → |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| ≤ eta*t) ∧
      (∑ t ∈ Ico (10^9) a, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1/(t:ℝ))) ≤ T ∧ Real.log b ≤ L) ∧ L*(eta + max ((36113+T)/a) ((36113+T+eta*((b:ℝ)-a))/b) + L/a) ≤ 0.03

def H2 : Prop :=
  (∑ t ∈ Ico 1 (10^9), |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1/(t:ℝ))) ≤ 36113

def H3 : Prop :=
  ∀ a b n : ℕ, ∀ eta T L : ℝ, 10^9 ≤ a → a ≤ n → n < b →
    (∑ t ∈ Ico 1 (10^9), |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1/(t:ℝ))) ≤ 36113 → ((∀ t : ℕ, a ≤ t → t < b → |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| ≤ eta*t) ∧
      (∑ t ∈ Ico (10^9) a, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1/(t:ℝ))) ≤ T ∧ Real.log b ≤ L) → |(∑ k ∈ Icc 1 n, (moebius k : ℝ)/k)| * Real.log ((n:ℝ)+1) ≤ L*(eta + max ((36113+T)/a) ((36113+T+eta*((b:ℝ)-a))/b) + L/a)

theorem main : H1 → H2 → H3 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1.H3 := by
  intro cover seed step n lo hi
  obtain ⟨a,b,eta,T,L,ha,han,hnb,hcell,hbudget⟩ := cover n lo hi
  exact (step a b n eta T L ha han hnb seed hcell).trans hbudget

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1
