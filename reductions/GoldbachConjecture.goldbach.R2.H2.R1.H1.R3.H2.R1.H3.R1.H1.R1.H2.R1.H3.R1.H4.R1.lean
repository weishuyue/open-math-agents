import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
open Finset ArithmeticFunction

def H1 : Prop :=
  |(∑ k ∈ Icc 1 4043680063, moebius k) - (1996 : ℤ)| ≤ 20000 →
    |(∑ k ∈ Icc 1 4153780543, moebius k) - (-3519 : ℤ)| ≤ 20000 ∧
    ∀ n : ℕ, 4043680064 ≤ n → n < 4153780544 → (1000000:ℤ) * |(∑ k ∈ Icc 1 n, moebius k)| ≤ (641:ℤ)*n

def H2 : Prop :=
  |(∑ k ∈ Icc 1 4153780543, moebius k) - (-3519 : ℤ)| ≤ 20000 →
    |(∑ k ∈ Icc 1 4264143167, moebius k) - (2330 : ℤ)| ≤ 20000 ∧
    ∀ n : ℕ, 4153780544 ≤ n → n < 4264143168 → (1000000:ℤ) * |(∑ k ∈ Icc 1 n, moebius k)| ≤ (641:ℤ)*n

def H3 : Prop :=
  |(∑ k ∈ Icc 1 4264143167, moebius k) - (2330 : ℤ)| ≤ 20000 →
    |(∑ k ∈ Icc 1 4372824063, moebius k) - (-9089 : ℤ)| ≤ 20000 ∧
    ∀ n : ℕ, 4264143168 ≤ n → n < 4372824064 → (1000000:ℤ) * |(∑ k ∈ Icc 1 n, moebius k)| ≤ (641:ℤ)*n

def H4 : Prop :=
  |(∑ k ∈ Icc 1 4372824063, moebius k) - (-9089 : ℤ)| ≤ 20000 →
    |(∑ k ∈ Icc 1 4481689999, moebius k) - (2734 : ℤ)| ≤ 20000 ∧
    ∀ n : ℕ, 4372824064 ≤ n → n < 4481690000 → (1000000:ℤ) * |(∑ k ∈ Icc 1 n, moebius k)| ≤ (641:ℤ)*n

theorem main : H1 → H2 → H3 → H4 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro c1 c2 c3 c4 start
  obtain ⟨m1,h1⟩ := c1 start
  obtain ⟨m2,h2⟩ := c2 m1
  obtain ⟨m3,h3⟩ := c3 m2
  obtain ⟨m4,h4⟩ := c4 m3
  refine ⟨m4,?_⟩
  intro n lo hi
  by_cases e1 : n < 4153780544
  · exact h1 n (by omega) e1
  by_cases e2 : n < 4264143168
  · exact h2 n (by omega) e2
  by_cases e3 : n < 4372824064
  · exact h3 n (by omega) e3
  exact h4 n (by omega) hi
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1
