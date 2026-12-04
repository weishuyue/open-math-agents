import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1
import Mathlib

/-! Based on Levent Alpöge with Claude, with the grh-compact edition shortened
by Luke Sernau and colleagues, commit 72fead102f663d5c7a407964a13dc0cf9d977207.
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0. -/
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1
open ArithmeticFunction.vonMangoldt DirichletCharacter Filter Finset Real
open scoped Classical

open IntermediateField

/-- Obtain two split primes with principal cross-product and uniform residual windows. -/
def H1 : Prop := ∀ (M d : ℕ) [NeZero M] [Fact d.Prime], 18480 ∣ M → (M ∣ 2 * (d + 1) ∧ ¬ M ∣ d + 1) →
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
  let L := (M * d) ^ ((s + 6) * 2)
  let prime (U W : ℝ) := ∃ n : ℕ, n.Prime ∧ n ≡ 1 [MOD L] ∧ log n ∈ Set.Icc U (U + W)
  let pair (g : Fin 2 → ℕ) := g.Injective ∧ (∀ i, (g i).Prime ∧ g i ≡ 1 [MOD L] ∧
    (g i : ℝ) ∈ Set.Icc (b ^ 10) (b ^ 11)) ∧ ∃ z : ℂ, z ∈ ℚ⟮Complex.I * √(d : ℝ)⟯ ∧
    IsIntegral ℤ z ∧ z * star z = (g 0 : ℂ) * g 1
  (∃ g, pair g) ∧ ∀ U ∈ Set.Icc (100 * B) (2 ^ s), prime U (√B)

/-- Compare the same family of rows using explicit arithmetic witnesses at the chosen scale. -/
def H2 : Prop := ∀ (M d : ℕ) [NeZero M] [Fact d.Prime], 18480∣M → (M∣2*(d+1) ∧ ¬M∣d+1) →
  ∀ ε : ℝ, 0<ε/6 → ε<1/100 → ∀ᶠ x : ℝ in atTop, ∀ e : ℕ,
  let m : ℕ := 2^(e+1)
  let s := (e+1)*22
  let A := 3^(Nat.log 3 s+5)
  let q : ℕ := A*2^s
  let B := x^ε
  let b := exp B
  (m : ℝ) ∈ Set.Icc (√x) (2*√x) → (s : ℝ) ≤ 32*log x →
  let L := (M*d)^((s+6)*2)
  (∃ g : Fin 2 → ℕ, g.Injective ∧ (∀ i, (g i).Prime ∧ g i ≡ 1 [MOD L] ∧
    (g i : ℝ) ∈ Set.Icc (b^10) (b^11)) ∧ ∃ z : ℂ, z ∈ ℚ⟮Complex.I*√(d : ℝ)⟯ ∧
    IsIntegral ℤ z ∧ z*star z = (g 0 : ℂ)*g 1) → (∀ U ∈ Set.Icc (100*B) (2^s), ∃ n : ℕ, n.Prime ∧ n ≡ 1 [MOD L] ∧ log n ∈ Set.Icc U (U+√B)) →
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
  let tops := univ.filter fun τ : (ZMod Q)ˣ ↦ ZMod.unitsMap (dvd_mul_of_dvd_left (dvd_mul_right M A) (2 ^ s)) τ = 1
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

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1.H2 := by
  intro seeds row M d _ _ hM hMd windows ε h0 h1
  refine ((seeds M d hM hMd windows ε h0 h1).and (row M d hM hMd ε h0 h1)).mono ?_
  rintro x ⟨arithmetic, geometry⟩ e m s A q B b hm hs p T hc h3 u hu0 hu1 hu2 hu3
  obtain ⟨g, localPrimes⟩ := arithmetic e hm hs
  exact geometry e hm hs g localPrimes p T hc h3 u hu0 hu1 hu2 hu3

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1
