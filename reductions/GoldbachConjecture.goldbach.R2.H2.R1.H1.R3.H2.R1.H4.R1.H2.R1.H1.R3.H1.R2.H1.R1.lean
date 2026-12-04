import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2
import Mathlib

/-! Based on Levent Alpöge with Claude, with the grh-compact edition shortened
by Luke Sernau and colleagues, commit 72fead102f663d5c7a407964a13dc0cf9d977207.
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0. -/
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1
open ArithmeticFunction.vonMangoldt DirichletCharacter Filter Finset Real
open scoped Classical

/-- Uniform short logarithmic prime windows for powers of a fixed modulus. -/
def H1 : Prop := ∀ (m A : ℕ) [NeZero m], 4 ∣ m → ∀ᶠ W : ℝ in atTop, ∀ k > 1,
  m ^ k ≤ W ^ A → ∀ U ∈ Set.Icc W (W ^ A), ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD m ^ k] ∧
    log p ∈ Set.Icc U (U + W)

/-- Using this supply of split primes for the single modulus M times d,
choose auxiliary integral data and compare the same rows at both ends. -/
def H2 : Prop := ∀ (M d : ℕ) [NeZero M] [Fact d.Prime], 18480 ∣ M → (M ∣ 2 * (d + 1) ∧ ¬ M ∣ d + 1) →
  (∀ A : ℕ, ∀ᶠ W : ℝ in atTop, ∀ k > 1, (M * d) ^ k ≤ W ^ A →
  ∀ U ∈ Set.Icc W (W ^ A), ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD (M * d) ^ k] ∧
  log p ∈ Set.Icc U (U + W)) →
  ∀ ε : ℝ, 0 < ε / 6 → ε < 1 / 100 → ∀ᶠ x : ℝ in atTop, ∀ e : ℕ,
  let m : ℕ := 2 ^ (e + 1)
  let s := (e + 1) * 22
  let A := 3 ^ (Nat.log 3 s + 5)
  let q : ℕ := A * 2 ^ s
  let B := x ^ ε
  let b := exp B
  (m : ℝ) ∈ Set.Icc (√x) (2 * √x) → (s : ℝ) ≤ 32 * log x →
  ∀ (p : 2 ^ (s + 1) ∣ M * A * 2 ^ s) (T : Finset (ZMod (M * A * 2 ^ s))ˣ),
  (∀ σ ∈ T, ZMod.unitsMap (dvd_mul_right (M * A) (2 ^ s)) σ = -1) →
  (∀ i j : ℕ, 0 < i → i < j → j ≤ 324 * s → ∀ σ ∈ T, ∀ τ ∈ T, ∀ ρ ∈ T,
  ZMod.unitsMap p (τ / σ) ^ j = ZMod.unitsMap p (ρ / σ) ^ i → ZMod.unitsMap p (τ / σ) = 1) →
  ∀ u : ℝ, 100 * log B ≤ log x → 1e6 * log x ≤ u → 1e6 * u ≤ B → 6 * log u ≤ log B →
  ∃ a : ℕ, b ≤ a ∧ (a : ℝ) ≤ b ^ 2 ∧
  let χ := quadraticChar (ZMod d)
  let κ := (logDeriv (DirichletCharacter.LFunction (χ.ringHomComp (Int.castRingHom ℂ))) 1).re -
  eulerMascheroniConstant - 1
  let Q := M * A * 2 ^ s
  let tops := univ.filter fun τ : (ZMod Q)ˣ ↦ ZMod.unitsMap (dvd_mul_of_dvd_left
  (dvd_mul_right M A) (2 ^ s)) τ = 1
  let place (n : ℕ) : (ZMod Q)ˣ := if h : IsUnit (-(n : ZMod Q)) then h.unit else 1
  let W (σ : (ZMod Q)ˣ) := (a : ℝ) / (if σ ∈ T then x else exp u)
  let ask τ := ∑ n ∈ Icc 1 a, residueClass (1 : ZMod 1) n *
  (1 - (χ n : ℝ)) * ((a : ℝ) / n - W (place n * τ))⁺
  let avg := a * (log a + κ - (∑ σ, log (W σ)) / (M.totient * (q : ℝ)))
  let rem := ∑ τ ∈ tops, (ask τ - avg)
  let budget := (M.totient : ℝ) * q * a * B ^ 3
  ∃ h V r δ : ℝ, r ∈ Set.Icc (1 - 4 / b ^ 2) 1 ∧ |h| ≤ b ^ 2 * x ^ 98 ∧
  δ ≤ 5 * log (1 + b ^ 2) * budget ∧ V ≤ r * (h - m * rem + B * budget) ∧
  h - 3 * (B * budget) ≤ V + 2 * δ

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2.H1 := by
  intro windows geometry M d _ hd hM hMd
  letI : NeZero (M * d) := ⟨Nat.mul_ne_zero (NeZero.ne M) hd.out.ne_zero⟩
  apply geometry M d hM hMd
  intro A
  simpa only [Nat.cast_mul] using windows (M * d) A (dvd_mul_of_dvd_left ((by decide : 4 ∣ 18480).trans hM) d)

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1
