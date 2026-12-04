import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H2_R2

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H2_R2_H4_R1
open Finset ArithmeticFunction

def H1 : Prop :=
  (∑ k ∈ Icc 1 536870911, moebius k) = 6222 →
    (∑ k ∈ Icc 1 805306367, moebius k) = 408 ∧
    1073741824 * (∑ t ∈ Ico 536870912 805306368, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 5117283920999

def H2 : Prop :=
  (∑ k ∈ Icc 1 805306367, moebius k) = 408 →
    (∑ k ∈ Icc 1 939524095, moebius k) = 7474 ∧
    1073741824 * (∑ t ∈ Ico 805306368 939524096, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 1871810704105

def H3 : Prop :=
  (∑ k ∈ Icc 1 939524095, moebius k) = 7474 →
    (∑ k ∈ Icc 1 999817215, moebius k) = (-194 : ℤ) ∧
    1073741824 * (∑ t ∈ Ico 939524096 999817216, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 807857431682

def H4 : Prop :=
  (∑ k ∈ Icc 1 999817215, moebius k) = (-194 : ℤ) →
    (∑ k ∈ Icc 1 999999999, moebius k) = (-222 : ℤ) ∧
    1073741824 * (∑ t ∈ Ico 999817216 1000000000, |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))) ≤ 1633823666

theorem main : H1 → H2 → H3 → H4 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H2_R2.H4 := by
  intro cell1 cell2 cell3 cell4 init
  obtain ⟨m1,h1⟩ := cell1 init
  obtain ⟨m2,h2⟩ := cell2 m1
  obtain ⟨m3,h3⟩ := cell3 m2
  obtain ⟨m4,h4⟩ := cell4 m3
  refine ⟨m4,?_⟩
  let f : ℕ → ℝ := fun t => |(∑ k ∈ Icc 1 t, (moebius k : ℝ))| * Real.log (1 + 1 / (t : ℝ))
  change 1073741824 * (∑ t ∈ Ico 536870912 805306368, f t) ≤ _ at h1
  change 1073741824 * (∑ t ∈ Ico 805306368 939524096, f t) ≤ _ at h2
  change 1073741824 * (∑ t ∈ Ico 939524096 999817216, f t) ≤ _ at h3
  change 1073741824 * (∑ t ∈ Ico 999817216 1000000000, f t) ≤ _ at h4
  change 1073741824 * (∑ t ∈ Ico 536870912 1000000000, f t) ≤ _
  rw [← sum_Ico_consecutive f (by decide : 536870912 ≤ 999817216) (by decide : 999817216 ≤ 1000000000)]
  rw [← sum_Ico_consecutive f (by decide : 536870912 ≤ 939524096) (by decide : 939524096 ≤ 999817216)]
  rw [← sum_Ico_consecutive f (by decide : 536870912 ≤ 805306368) (by decide : 805306368 ≤ 939524096)]
  linarith
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H2_R2_H4_R1
