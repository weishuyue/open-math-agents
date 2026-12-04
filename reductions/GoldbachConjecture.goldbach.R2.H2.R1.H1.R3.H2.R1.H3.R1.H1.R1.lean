import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1

/-! Summing the three Mertens envelopes gives the logarithmic cell budget. Beyond the
second breakpoint, discrete partial summation bounds the accumulated weight at each integer. -/
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1
open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ t : ℕ, 10^9≤t → t<2718280000 → |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| ≤ 0.00082*t

def H2 : Prop :=
  ∀ t : ℕ, 2718280000≤t → t<4481690000 → |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| ≤ 0.000641*t

def H3 : Prop :=
  ∀ t : ℕ, 4481690000≤t → t<306985*10^64 → |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log t ≤ 0.014*t

def H4 : Prop :=
  ∀ f : ℕ→ℝ, (∀ t, 0≤f t) →
    (∀ t : ℕ, 10^9≤t → t<2718280000 → f t ≤ 0.00082*t) →
    (∀ t : ℕ, 2718280000≤t → t<4481690000 → f t ≤ 0.000641*t) →
    (∀ t : ℕ, 4481690000≤t → t<306985*10^64 → f t * Real.log t ≤ 0.014*t) →
    ∀ n : ℕ, 10^9≤n → n<306985*10^64 →
    ∃ a b : ℕ, ∃ eta T L : ℝ, 10^9≤a ∧ a≤n ∧ n<b ∧
      ((∀ t : ℕ, a≤t → t<b → f t≤eta*t) ∧
       (∑ t ∈ Ico (10^9) a, f t * Real.log (1 + 1/(t:ℝ))) ≤ T ∧ Real.log b≤L) ∧
      L*(eta + max ((36113+T)/a) ((36113+T+eta*((b:ℝ)-a))/b) + L/a) ≤ 0.03

theorem main : H1 → H2 → H3 → H4 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1.H1 := by
  intro lo mid hi transfer
  exact transfer (fun t => |(∑ k ∈ Icc 1 t, (moebius k : ℝ))|) (fun t => abs_nonneg _) lo mid hi

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1
