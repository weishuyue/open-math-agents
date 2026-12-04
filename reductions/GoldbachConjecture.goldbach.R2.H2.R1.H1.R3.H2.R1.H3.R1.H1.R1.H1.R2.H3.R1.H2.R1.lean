import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H1_R2_H3_R1

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H1_R2_H3_R1_H2_R1
open Finset ArithmeticFunction

def H1 : Prop :=
  |(∑ k ∈ Icc 1 1430519807, moebius k) - (3828 : ℤ)| ≤ 20000 →
    |(∑ k ∈ Icc 1 1537736703, moebius k) - (-11924 : ℤ)| ≤ 20000 ∧
    ∀ n : ℕ, 1430519808 ≤ n → n < 1537736704 → (1000000:ℤ) * |(∑ k ∈ Icc 1 n, moebius k)| ≤ (820:ℤ)*n

def H2 : Prop :=
  |(∑ k ∈ Icc 1 1537736703, moebius k) - (-11924 : ℤ)| ≤ 20000 →
    |(∑ k ∈ Icc 1 1645215743, moebius k) - (-3854 : ℤ)| ≤ 20000 ∧
    ∀ n : ℕ, 1537736704 ≤ n → n < 1645215744 → (1000000:ℤ) * |(∑ k ∈ Icc 1 n, moebius k)| ≤ (820:ℤ)*n

def H3 : Prop :=
  |(∑ k ∈ Icc 1 1645215743, moebius k) - (-3854 : ℤ)| ≤ 20000 →
    |(∑ k ∈ Icc 1 1752694783, moebius k) - (-2354 : ℤ)| ≤ 20000 ∧
    ∀ n : ℕ, 1645215744 ≤ n → n < 1752694784 → (1000000:ℤ) * |(∑ k ∈ Icc 1 n, moebius k)| ≤ (820:ℤ)*n

def H4 : Prop :=
  |(∑ k ∈ Icc 1 1752694783, moebius k) - (-2354 : ℤ)| ≤ 20000 →
    |(∑ k ∈ Icc 1 1860173823, moebius k) - (-4175 : ℤ)| ≤ 20000 ∧
    ∀ n : ℕ, 1752694784 ≤ n → n < 1860173824 → (1000000:ℤ) * |(∑ k ∈ Icc 1 n, moebius k)| ≤ (820:ℤ)*n

theorem main : H1 → H2 → H3 → H4 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H1_R2_H3_R1.H2 := by
  intro c1 c2 c3 c4 start
  obtain ⟨m1,h1⟩ := c1 start
  obtain ⟨m2,h2⟩ := c2 m1
  obtain ⟨m3,h3⟩ := c3 m2
  obtain ⟨m4,h4⟩ := c4 m3
  refine ⟨m4,?_⟩
  intro n lo hi
  by_cases e1 : n < 1537736704
  · exact h1 n (by omega) e1
  by_cases e2 : n < 1645215744
  · exact h2 n (by omega) e2
  by_cases e3 : n < 1752694784
  · exact h3 n (by omega) e3
  exact h4 n (by omega) hi
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H1_R2_H3_R1_H2_R1
