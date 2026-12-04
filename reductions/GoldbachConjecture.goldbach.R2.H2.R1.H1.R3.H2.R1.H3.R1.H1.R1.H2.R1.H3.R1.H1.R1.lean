import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
open Finset ArithmeticFunction

def H1 : Prop :=
  |(∑ k ∈ Icc 1 2720377151, moebius k) - (-9864 : ℤ)| ≤ 20000 →
    |(∑ k ∈ Icc 1 2830477631, moebius k) - (-10689 : ℤ)| ≤ 20000 ∧
    ∀ n : ℕ, 2720377152 ≤ n → n < 2830477632 → (1000000:ℤ) * |(∑ k ∈ Icc 1 n, moebius k)| ≤ (641:ℤ)*n

def H2 : Prop :=
  |(∑ k ∈ Icc 1 2830477631, moebius k) - (-10689 : ℤ)| ≤ 20000 →
    |(∑ k ∈ Icc 1 2940840255, moebius k) - (-12336 : ℤ)| ≤ 20000 ∧
    ∀ n : ℕ, 2830477632 ≤ n → n < 2940840256 → (1000000:ℤ) * |(∑ k ∈ Icc 1 n, moebius k)| ≤ (641:ℤ)*n

def H3 : Prop :=
  |(∑ k ∈ Icc 1 2940840255, moebius k) - (-12336 : ℤ)| ≤ 20000 →
    |(∑ k ∈ Icc 1 3050940735, moebius k) - (10395 : ℤ)| ≤ 20000 ∧
    ∀ n : ℕ, 2940840256 ≤ n → n < 3050940736 → (1000000:ℤ) * |(∑ k ∈ Icc 1 n, moebius k)| ≤ (641:ℤ)*n

def H4 : Prop :=
  |(∑ k ∈ Icc 1 3050940735, moebius k) - (10395 : ℤ)| ≤ 20000 →
    |(∑ k ∈ Icc 1 3161303359, moebius k) - (10271 : ℤ)| ≤ 20000 ∧
    ∀ n : ℕ, 3050940736 ≤ n → n < 3161303360 → (1000000:ℤ) * |(∑ k ∈ Icc 1 n, moebius k)| ≤ (641:ℤ)*n

theorem main : H1 → H2 → H3 → H4 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro c1 c2 c3 c4 start
  obtain ⟨m1,h1⟩ := c1 start
  obtain ⟨m2,h2⟩ := c2 m1
  obtain ⟨m3,h3⟩ := c3 m2
  obtain ⟨m4,h4⟩ := c4 m3
  refine ⟨m4,?_⟩
  intro n lo hi
  by_cases e1 : n < 2830477632
  · exact h1 n (by omega) e1
  by_cases e2 : n < 2940840256
  · exact h2 n (by omega) e2
  by_cases e3 : n < 3050940736
  · exact h3 n (by omega) e3
  exact h4 n (by omega) hi
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
