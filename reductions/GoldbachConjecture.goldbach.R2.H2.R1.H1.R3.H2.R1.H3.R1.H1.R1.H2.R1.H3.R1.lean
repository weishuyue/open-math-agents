import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H2_R1

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
open Finset ArithmeticFunction

def H1 : Prop :=
  |(∑ k ∈ Icc 1 2720377151, moebius k) - (-9864 : ℤ)| ≤ 20000 →
    |(∑ k ∈ Icc 1 3161303359, moebius k) - (10271 : ℤ)| ≤ 20000 ∧
    ∀ n : ℕ, 2720377152 ≤ n → n < 3161303360 → (1000000:ℤ) * |(∑ k ∈ Icc 1 n, moebius k)| ≤ (641:ℤ)*n

def H2 : Prop :=
  |(∑ k ∈ Icc 1 3161303359, moebius k) - (10271 : ℤ)| ≤ 20000 →
    |(∑ k ∈ Icc 1 3602491711, moebius k) - (-996 : ℤ)| ≤ 20000 ∧
    ∀ n : ℕ, 3161303360 ≤ n → n < 3602491712 → (1000000:ℤ) * |(∑ k ∈ Icc 1 n, moebius k)| ≤ (641:ℤ)*n

def H3 : Prop :=
  |(∑ k ∈ Icc 1 3602491711, moebius k) - (-996 : ℤ)| ≤ 20000 →
    |(∑ k ∈ Icc 1 4043680063, moebius k) - (1996 : ℤ)| ≤ 20000 ∧
    ∀ n : ℕ, 3602491712 ≤ n → n < 4043680064 → (1000000:ℤ) * |(∑ k ∈ Icc 1 n, moebius k)| ≤ (641:ℤ)*n

def H4 : Prop :=
  |(∑ k ∈ Icc 1 4043680063, moebius k) - (1996 : ℤ)| ≤ 20000 →
    |(∑ k ∈ Icc 1 4481689999, moebius k) - (2734 : ℤ)| ≤ 20000 ∧
    ∀ n : ℕ, 4043680064 ≤ n → n < 4481690000 → (1000000:ℤ) * |(∑ k ∈ Icc 1 n, moebius k)| ≤ (641:ℤ)*n

theorem main : H1 → H2 → H3 → H4 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro c1 c2 c3 c4 start
  obtain ⟨m1,h1⟩ := c1 start
  obtain ⟨m2,h2⟩ := c2 m1
  obtain ⟨m3,h3⟩ := c3 m2
  obtain ⟨m4,h4⟩ := c4 m3
  intro n lo hi
  by_cases e1 : n < 3161303360
  · exact h1 n (by omega) e1
  by_cases e2 : n < 3602491712
  · exact h2 n (by omega) e2
  by_cases e3 : n < 4043680064
  · exact h3 n (by omega) e3
  exact h4 n (by omega) hi
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
