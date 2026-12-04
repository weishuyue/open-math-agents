import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1
import Mathlib

/-! Based on Levent Alpöge with Claude, with the grh-compact edition shortened
by Luke Sernau and colleagues, commit 72fead102f663d5c7a407964a13dc0cf9d977207.
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0. -/
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H1_R1
open Filter Real IntermediateField Finset
open scoped Classical

/-- Pigeonhole in the ideal class group of the imaginary quadratic field transfers the split generators. -/
def H1 : Prop := ∀ d : ℕ, d.Prime → d % 8 = 7 → ∃ h : ℕ,
  ∀ g : Fin (h + 1) → ℕ, (∀ i, (g i).Prime ∧ g i ≡ 1 [MOD d]) →
  ∃ i j, i ≠ j ∧ ∃ z : ℂ, z ∈ ℚ⟮Complex.I * √(d : ℝ)⟯ ∧ IsIntegral ℤ z ∧
    z * star z = (g i : ℂ) * g j

/-- Short progression windows supply any fixed number of separated primes at the required scale. -/
def H2 : Prop := ∀ (m h : ℕ), 2 ≤ m →
  (∀ A : ℕ, ∀ᶠ W : ℝ in atTop, ∀ k > 1, m ^ k ≤ W ^ A → ∀ U ∈ Set.Icc W (W ^ A),
    ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD m ^ k] ∧ log p ∈ Set.Icc U (U + W)) →
  ∀ ε : ℝ, 0 < ε / 6 → ∀ᶠ x : ℝ in atTop, ∀ s : ℕ, (s : ℝ) ≤ 32 * log x →
  let B := x ^ ε
  let b := exp B
  let L := m ^ ((s + 6) * 2)
  (∃ g : Fin (h + 1) → ℕ, g.Injective ∧ ∀ i, (g i).Prime ∧ g i ≡ 1 [MOD L] ∧
    (g i : ℝ) ∈ Set.Icc (b ^ 10) (b ^ 11)) ∧ ∀ U ∈ Set.Icc (100 * B) (2 ^ s),
    ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD L] ∧ log p ∈ Set.Icc U (U + √B)

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1.H1 := by
  intro principal clusters M d _ hd hM hMd windows ε e0 _
  have m0 := NeZero.pos M
  have d0 := hd.out.two_le
  have dm : d % 8 = 7 := by
    have h8 : 16 ∣ 2 * (d + 1) := ((by decide : 16 ∣ 18480).trans hM).trans hMd.1
    omega
  obtain ⟨h, cross⟩ := principal d hd.out dm
  filter_upwards [clusters (M * d) h (by nlinarith) (fun A => by simpa only [Nat.cast_mul] using windows A) ε e0] with x choosePrimes
  intro e
  dsimp only
  intro hm hs
  let s := (e + 1) * 22
  obtain ⟨⟨g, hg, spec⟩, localPrimes⟩ := choosePrimes s hs
  have dd : d ∣ (M * d) ^ ((s + 6) * 2) :=
    (dvd_mul_left d M).trans (dvd_pow_self _ (by omega))
  obtain ⟨i, j, hij, z, hz, integrality, norm⟩ := cross g fun i =>
    ⟨(spec i).1, (spec i).2.1.of_dvd dd⟩
  have distinct : Function.Injective (![i, j] : Fin 2 → Fin (h + 1)) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  refine ⟨⟨g ∘ ![i, j], hg.comp distinct, fun k => spec (![i, j] k), z, hz, integrality, ?_⟩, localPrimes⟩
  simpa using norm

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H1_R1
