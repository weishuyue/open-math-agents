import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1
import Mathlib

/-! Based on Levent Alpöge with Claude, with the grh-compact edition shortened
by Luke Sernau and colleagues, commit 72fead102f663d5c7a407964a13dc0cf9d977207.
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0. -/
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H2_R1
open ArithmeticFunction.vonMangoldt DirichletCharacter Filter Finset IntermediateField Real
open ZMod (unitsMap)
open Complex (I)
open scoped Classical

/-- At fixed logarithmic scales, one field constant suffices for the common row comparison.
A ternary auxiliary level, two principal split primes and the local windows are supplied. -/
def H1 : Prop := ∀ (M d : ℕ) [NeZero M] [Fact d.Prime], 18480∣M → (M∣2*(d+1) ∧ ¬M∣d+1) →
  ∃ C : ℝ, ∀ X B : ℝ, 1≤X → C≤log B → ∀ j : ℕ,
  (3:ℝ)^(j+1) ∈ Set.Icc (exp (5*X)) (3*exp (5*X)) → ∀ e : ℕ,
  let x := exp X
  let m : ℕ := 2^(e+1)
  let s := (e+1)*22
  let A := 3^(Nat.log 3 s+5)
  let q : ℕ := A*2^s
  let b := exp B
  let Q := M*A*2^s
  (m : ℝ) ∈ Set.Icc (√x) (2*√x) → (s : ℝ) ≤ 32*log x →
  let L := (M*d)^((s+6)*2)
  (∃ g : Fin 2 → ℕ, g.Injective ∧ (∀ i, (g i).Prime ∧ g i ≡ 1 [MOD L] ∧
    (g i : ℝ) ∈ Set.Icc (b^10) (b^11)) ∧ ∃ z : ℂ, z ∈ ℚ⟮I*√(d : ℝ)⟯ ∧
    IsIntegral ℤ z ∧ z*star z = (g 0 : ℂ)*g 1) → (∀ U ∈ Set.Icc (100*B) (2^s), ∃ n : ℕ, n.Prime ∧ n ≡ 1 [MOD L] ∧ log n ∈ Set.Icc U (U+√B)) →
  ∀ (p : 2 ^ (s + 1) ∣ Q) (T : Finset (ZMod (Q))ˣ),
  (∀ σ ∈ T, unitsMap (dvd_mul_right (M * A) (2 ^ s)) σ = -1) →
  (∀ i j : ℕ, 0 < i → i < j → j ≤ 324 * s → ∀ σ ∈ T, ∀ τ ∈ T, ∀ ρ ∈ T,
  unitsMap p (τ / σ) ^ j = unitsMap p (ρ / σ) ^ i → unitsMap p (τ / σ) = 1) →
  ∀ u : ℝ, 100 * log B ≤ log x → 1e6 * log x ≤ u → 1e6 * u ≤ B → 6 * log u ≤ log B →
  ∃ a : ℕ, b ≤ a ∧ (a : ℝ) ≤ b ^ 2 ∧
  let χ := quadraticChar (ZMod d)
  let κ := (logDeriv (LFunction (χ.ringHomComp (Int.castRingHom ℂ))) 1).re -
  eulerMascheroniConstant - 1
  let tops := univ.filter fun τ : (ZMod Q)ˣ ↦ unitsMap (dvd_mul_of_dvd_left (dvd_mul_right M A) (2 ^ s)) τ = 1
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

/-- The moving logarithmic scales eventually meet any fixed threshold and admit a ternary level. -/
def H2 : Prop := ∀ C ε : ℝ, 0 < ε / 6 → ∀ᶠ X : ℝ in atTop, 1 ≤ X ∧
  C ≤ log (exp X ^ ε) ∧ ∃ j : ℕ, (3 : ℝ) ^ (j + 1) ∈ Set.Icc (exp (5 * X)) (3 * exp (5 * X))

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1.H2 := by
  intro fixed scales M d _ _ hM hMd ε small _
  obtain ⟨C, compareRows⟩ := fixed M d hM hMd
  rw [← map_exp_atTop, eventually_map]
  refine (scales C ε small).mono ?_
  rintro X ⟨one_le, admissible, j, hj⟩
  exact compareRows X (exp X ^ ε) one_le admissible j hj

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H2_R1
