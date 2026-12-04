import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H2_R2
open Finset ArithmeticFunction

def H1 : Prop :=
  (∑ k ∈ Icc 1 0, moebius k) = 0 →
    (∑ k ∈ Icc 1 1048575, moebius k) = 257 ∧
    1073741824 * (∑ t ∈ Ico 1 1048576, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 1087407881721

def H2 : Prop :=
  (∑ k ∈ Icc 1 1048575, moebius k) = 257 →
    (∑ k ∈ Icc 1 268435455, moebius k) = (-1703 : ℤ) ∧
    1073741824 * (∑ t ∈ Ico 1048576 268435456, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 16201377760701

def H3 : Prop :=
  (∑ k ∈ Icc 1 268435455, moebius k) = (-1703 : ℤ) →
    (∑ k ∈ Icc 1 536870911, moebius k) = 6222 ∧
    1073741824 * (∑ t ∈ Ico 268435456 536870912, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 8094548729921

def H4 : Prop :=
  (∑ k ∈ Icc 1 536870911, moebius k) = 6222 →
    (∑ k ∈ Icc 1 999999999, moebius k) = (-222 : ℤ) ∧
    1073741824 * (∑ t ∈ Ico 536870912 1000000000, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 7798585880452

theorem main : H1 → H2 → H3 → H4 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1.H2 := by
  intro a b c d
  obtain ⟨ma,h1⟩ := a (by simp)
  obtain ⟨mb,h2⟩ := b ma
  obtain ⟨mc,h3⟩ := c mb
  obtain ⟨_,h4⟩ := d mc
  let f : ℕ → ℝ := fun t => |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))
  change 1073741824 * (∑ t ∈ Ico 1 1048576, f t) ≤ _ at h1
  change 1073741824 * (∑ t ∈ Ico 1048576 268435456, f t) ≤ _ at h2
  change 1073741824 * (∑ t ∈ Ico 268435456 536870912, f t) ≤ _ at h3
  change 1073741824 * (∑ t ∈ Ico 536870912 1000000000, f t) ≤ _ at h4
  change (∑ t ∈ Ico 1 1000000000, f t) ≤ _
  rw [← sum_Ico_consecutive f (by decide : 1 ≤ 536870912) (by decide : 536870912 ≤ 1000000000)]
  rw [← sum_Ico_consecutive f (by decide : 1 ≤ 268435456) (by decide : 268435456 ≤ 536870912)]
  rw [← sum_Ico_consecutive f (by decide : 1 ≤ 1048576) (by decide : 1048576 ≤ 268435456)]
  linarith
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H2_R2
