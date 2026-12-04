import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H1_R2

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H1_R2_H3_R1
open Finset ArithmeticFunction

def H1 : Prop :=
  |(∑ k ∈ Icc 1 1002097151, moebius k) - (846 : ℤ)| ≤ 20000 →
    |(∑ k ∈ Icc 1 1430519807, moebius k) - (3828 : ℤ)| ≤ 20000 ∧
    ∀ n : ℕ, 1002097152 ≤ n → n < 1430519808 → (1000000:ℤ) * |(∑ k ∈ Icc 1 n, moebius k)| ≤ (820:ℤ)*n

def H2 : Prop :=
  |(∑ k ∈ Icc 1 1430519807, moebius k) - (3828 : ℤ)| ≤ 20000 →
    |(∑ k ∈ Icc 1 1860173823, moebius k) - (-4175 : ℤ)| ≤ 20000 ∧
    ∀ n : ℕ, 1430519808 ≤ n → n < 1860173824 → (1000000:ℤ) * |(∑ k ∈ Icc 1 n, moebius k)| ≤ (820:ℤ)*n

def H3 : Prop :=
  |(∑ k ∈ Icc 1 1860173823, moebius k) - (-4175 : ℤ)| ≤ 20000 →
    |(∑ k ∈ Icc 1 2289827839, moebius k) - (-5517 : ℤ)| ≤ 20000 ∧
    ∀ n : ℕ, 1860173824 ≤ n → n < 2289827840 → (1000000:ℤ) * |(∑ k ∈ Icc 1 n, moebius k)| ≤ (820:ℤ)*n

def H4 : Prop :=
  |(∑ k ∈ Icc 1 2289827839, moebius k) - (-5517 : ℤ)| ≤ 20000 →
    |(∑ k ∈ Icc 1 2718279999, moebius k) - (-9225 : ℤ)| ≤ 20000 ∧
    ∀ n : ℕ, 2289827840 ≤ n → n < 2718280000 → (1000000:ℤ) * |(∑ k ∈ Icc 1 n, moebius k)| ≤ (820:ℤ)*n

theorem main : H1 → H2 → H3 → H4 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H1_R2.H3 := by
  intro c1 c2 c3 c4 start
  obtain ⟨m1,h1⟩ := c1 start
  obtain ⟨m2,h2⟩ := c2 m1
  obtain ⟨m3,h3⟩ := c3 m2
  obtain ⟨m4,h4⟩ := c4 m3
  intro n lo hi
  by_cases e1 : n < 1430519808
  · exact h1 n (by omega) e1
  by_cases e2 : n < 1860173824
  · exact h2 n (by omega) e2
  by_cases e3 : n < 2289827840
  · exact h3 n (by omega) e3
  exact h4 n (by omega) hi
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H1_R2_H3_R1
