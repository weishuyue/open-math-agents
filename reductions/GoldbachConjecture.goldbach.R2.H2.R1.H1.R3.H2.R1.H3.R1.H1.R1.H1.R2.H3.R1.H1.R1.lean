import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H1_R2_H3_R1

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H1_R2_H3_R1_H1_R1
open Finset ArithmeticFunction

def H1 : Prop :=
  |(∑ k ∈ Icc 1 1002097151, moebius k) - (846 : ℤ)| ≤ 20000 →
    |(∑ k ∈ Icc 1 1108082687, moebius k) - (-13600 : ℤ)| ≤ 20000 ∧
    ∀ n : ℕ, 1002097152 ≤ n → n < 1108082688 → (1000000:ℤ) * |(∑ k ∈ Icc 1 n, moebius k)| ≤ (820:ℤ)*n

def H2 : Prop :=
  |(∑ k ∈ Icc 1 1108082687, moebius k) - (-13600 : ℤ)| ≤ 20000 →
    |(∑ k ∈ Icc 1 1215561727, moebius k) - (7436 : ℤ)| ≤ 20000 ∧
    ∀ n : ℕ, 1108082688 ≤ n → n < 1215561728 → (1000000:ℤ) * |(∑ k ∈ Icc 1 n, moebius k)| ≤ (820:ℤ)*n

def H3 : Prop :=
  |(∑ k ∈ Icc 1 1215561727, moebius k) - (7436 : ℤ)| ≤ 20000 →
    |(∑ k ∈ Icc 1 1323040767, moebius k) - (7356 : ℤ)| ≤ 20000 ∧
    ∀ n : ℕ, 1215561728 ≤ n → n < 1323040768 → (1000000:ℤ) * |(∑ k ∈ Icc 1 n, moebius k)| ≤ (820:ℤ)*n

def H4 : Prop :=
  |(∑ k ∈ Icc 1 1323040767, moebius k) - (7356 : ℤ)| ≤ 20000 →
    |(∑ k ∈ Icc 1 1430519807, moebius k) - (3828 : ℤ)| ≤ 20000 ∧
    ∀ n : ℕ, 1323040768 ≤ n → n < 1430519808 → (1000000:ℤ) * |(∑ k ∈ Icc 1 n, moebius k)| ≤ (820:ℤ)*n

theorem main : H1 → H2 → H3 → H4 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H1_R2_H3_R1.H1 := by
  intro c1 c2 c3 c4 start
  obtain ⟨m1,h1⟩ := c1 start
  obtain ⟨m2,h2⟩ := c2 m1
  obtain ⟨m3,h3⟩ := c3 m2
  obtain ⟨m4,h4⟩ := c4 m3
  refine ⟨m4,?_⟩
  intro n lo hi
  by_cases e1 : n < 1108082688
  · exact h1 n (by omega) e1
  by_cases e2 : n < 1215561728
  · exact h2 n (by omega) e2
  by_cases e3 : n < 1323040768
  · exact h3 n (by omega) e3
  exact h4 n (by omega) hi
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H1_R2_H3_R1_H1_R1
