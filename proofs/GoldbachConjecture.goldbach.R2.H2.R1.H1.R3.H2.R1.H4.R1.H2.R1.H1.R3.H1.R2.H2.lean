import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2
import Mathlib

/-! The one-sided prime estimate and the Dirichlet strip argument are reused
from open-math-agents' merged ERH.extended_riemann_hypothesis.R2.H2.R1
sources at 23e87db405465498ddc674904f9b2640ded11096. The source reduction,
credited to @deepqntm, adapts grh-compact at commit
72fead102f663d5c7a407964a13dc0cf9d977207 by Levent Alpöge with Claude,
shortened by Luke Sernau and colleagues. The original copyright and Apache-2.0
notices are retained in the components. This adaptation singles out the
remaining geometric covolume comparison and specializes the final result to zeta. -/

/-
Copyright 2026 Anthropic, PBC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Reduction credit: @deepqntm.
Adapted from lsernau/grh-lean, grh-compact, commit 72fead102f663d5c7a407964a13dc0cf9d977207.
Based on Levent Alpöge's proof with Claude, shortened by Luke Sernau and colleagues.
This reduction expresses the prime error, quadratic twists and Landau criterion in the pinned
Mathlib vocabulary and proves the change of level and primitive reflection in this file.
-/

/-!
# Primitive strip zeros from a one-sided prime estimate and quadratic twists

At level `18480 * q`, choose a prime whose twists are zero-free through the height of the
putative zero. Apply Landau's criterion with the prime estimate, then use the Euler factors
for change of level and the primitive functional equation.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1

open ArithmeticFunction.vonMangoldt DirichletCharacter Filter
open scoped Classical

/-- One-sided estimate for the smoothed, centered von Mangoldt sum over the class 1 modulo M.
The Legendre symbol weights the non-split primes. The logarithmic derivatives fix the constant C. -/
def H1 : Prop :=
  ∀ (M d : ℕ) [NeZero M] [Fact d.Prime], 18480 ∣ M → d ≡ M / 2 - 1 [MOD M] →
    let κ : DirichletCharacter ℂ d := (quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ)
    let twist (ξ : DirichletCharacter ℂ M) :=
      ξ.changeLevel (dvd_mul_right M d) * κ.changeLevel (dvd_mul_left d M)
    let L₀ {N : ℕ} [NeZero N] (ξ : DirichletCharacter ℂ N) :=
      if ξ = 1 then LFunctionTrivChar₁ N else ξ.LFunction
    let diff (ξ : DirichletCharacter ℂ M) := logDeriv (L₀ (twist ξ)) 1 - logDeriv (L₀ ξ) 1
    let C := (((∑ ξ, diff ξ) - 1) / (M.totient : ℂ)).re
    let weight (n : ℕ) := residueClass (1 : ZMod M) n * (1 - (legendreSym d n : ℝ))
    ∀ β : ℝ, 1 / 2 < β → β < 1 → ∀ᶠ x : ℝ in atTop,
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, weight n * ((n : ℝ)⁻¹ - x⁻¹)) - Real.log x / M.totient - C ≤
        x ^ (β - 1)

/-- A prime in the prescribed progression makes every quadratic twist simultaneously zero-free
to the right of β, up to height T, including the boundary. -/
def H2 : Prop :=
  ∀ (M : ℕ) [NeZero M], 18480 ∣ M → ∀ β T : ℝ, 1 / 2 < β →
    ∃ (d : ℕ) (_ : Fact d.Prime), d ≡ M / 2 - 1 [MOD M] ∧
      let κ : DirichletCharacter ℂ d := (quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ)
      let twist (ξ : DirichletCharacter ℂ M) :=
        ξ.changeLevel (dvd_mul_right M d) * κ.changeLevel (dvd_mul_left d M)
      ∀ (ξ : DirichletCharacter ℂ M) (z : ℂ),
        β ≤ z.re → |z.im| ≤ T → (twist ξ).LFunction z ≠ 0

/-- Landau's criterion for one fixed prime d. The one-sided bound and the zero-free twists
through height |Im s| exclude an untwisted zero at s. -/
def H3 : Prop :=
  ∀ (M d : ℕ) [NeZero M] [Fact d.Prime], d % 8 = 7 → M.Coprime d →
    let κ : DirichletCharacter ℂ d := (quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ)
    let twist (ξ : DirichletCharacter ℂ M) :=
      ξ.changeLevel (dvd_mul_right M d) * κ.changeLevel (dvd_mul_left d M)
    let L₀ {N : ℕ} [NeZero N] (ξ : DirichletCharacter ℂ N) :=
      if ξ = 1 then LFunctionTrivChar₁ N else ξ.LFunction
    let diff (ξ : DirichletCharacter ℂ M) := logDeriv (L₀ (twist ξ)) 1 - logDeriv (L₀ ξ) 1
    let C := (((∑ ξ, diff ξ) - 1) / (M.totient : ℂ)).re
    let weight (n : ℕ) := residueClass (1 : ZMod M) n * (1 - (legendreSym d n : ℝ))
    ∀ (β : ℝ) (s : ℂ), 1 / 2 < β → β < s.re → s.re < 1 →
      (∀ᶠ x : ℝ in atTop,
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, weight n * ((n : ℝ)⁻¹ - x⁻¹)) - Real.log x / M.totient - C ≤
          x ^ (β - 1)) →
      (∀ (ξ : DirichletCharacter ℂ M) (z : ℂ),
        β ≤ z.re → |z.im| ≤ |s.im| → (twist ξ).LFunction z ≠ 0) →
      ∀ χ : DirichletCharacter ℂ M, χ.LFunction s ≠ 0

/-- The progression used in the prime estimate meets the arithmetic conditions of Landau's criterion. -/
theorem prime_class_conditions {M d : ℕ} [NeZero M] (hM : 18480 ∣ M)
    (hc : d ≡ M / 2 - 1 [MOD M]) : d % 8 = 7 ∧ M.Coprime d := by
  have hpos := NeZero.pos M
  obtain ⟨q, rfl⟩ := hM
  let a := 18480 * q / 2 - 1
  have h8 : 8 ∣ 18480 * q := (show 8 ∣ 18480 by decide).trans (dvd_mul_right _ _)
  have ha8 : a % 8 = 7 := by dsimp [a]; omega
  have hda : d % 8 = a % 8 := hc.of_dvd h8
  have ha : a.Coprime (18480 * q) := by
    have hfactor : 18480 * q = 2 * (a + 1) := by dsimp [a]; omega
    rw [hfactor, Nat.coprime_mul_iff_right, Nat.coprime_two_right, Nat.coprime_self_add_right]
    exact ⟨Nat.odd_iff.mpr (by omega), Nat.coprime_one_right _⟩
  have hcop : d.Coprime (18480 * q) := hc.gcd_eq.trans ha
  exact ⟨hda.trans ha8, hcop.symm⟩

theorem right_strip_nonzero (hbound : H1) (hprime : H2) (hlandau : H3)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hhalf : 1 / 2 < s.re) (hlt : s.re < 1) : χ.LFunction s ≠ 0 := by
  let M := 18480 * q
  have : NeZero M := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne q)⟩
  have hM : 18480 ∣ M := dvd_mul_right 18480 q
  have hq : q ∣ M := dvd_mul_left q 18480
  obtain ⟨β, hβ, hsβ⟩ := exists_between hhalf
  obtain ⟨d, hd, hclass, htwist⟩ := hprime M hM β |s.im| hβ
  obtain ⟨hd8, hcop⟩ := prime_class_conditions hM hclass
  have herror := hbound M d hM hclass β hβ (hsβ.trans hlt)
  have hnz := hlandau M d hd8 hcop β s hβ hsβ hlt herror htwist (χ.changeLevel hq)
  intro hz
  have hs : s ≠ 1 := fun e ↦ by simp [e] at hlt
  apply hnz
  rw [LFunction_changeLevel hq χ (.inr hs), hz, zero_mul]
end OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1

/-
Copyright 2026 Anthropic, PBC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Reduction credit: @deepqntm.
Adapted from lsernau/grh-lean, grh-compact, commit 72fead102f663d5c7a407964a13dc0cf9d977207.
Based on Levent Alpöge's proof with Claude, shortened by Luke Sernau and colleagues.
-/

/-!
# A one-sided prime-error estimate from a second scale

Regularity of the Laplace transforms gives a point in every sufficiently long window where
the weighted difference of the prime errors at levels `M` and `1` is small. Admissible
data fix a lift count and a ratio of place counts before that point is chosen. Evaluating
the covolume inequality there eliminates the error at the second scale.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1

open ArithmeticFunction.vonMangoldt DirichletCharacter Filter MeasureTheory
open scoped Classical

/-- The transform of the centered prime error at one level. Its exponential growth bound
controls the defining integral to the right of 2. Analyticity of the product with `s - 1`
on `Re s ≥ 1` gives a removable singularity at 1, since that product vanishes there. -/
def H1 : Prop :=
  ∀ (N d : ℕ) [NeZero N] [Fact d.Prime], d % 8 = 7 → N.Coprime d →
    let χK : DirichletCharacter ℤ d := quadraticChar (ZMod d)
    let twist (ξ : DirichletCharacter ℂ N) :=
      ξ.changeLevel (dvd_mul_right N d) *
        DirichletCharacter.changeLevel (dvd_mul_left d N) (χK.ringHomComp (Int.castRingHom ℂ))
    let L₀ {n : ℕ} [NeZero n] (ξ : DirichletCharacter ℂ n) :=
      if ξ = 1 then LFunctionTrivChar₁ n else ξ.LFunction
    let C := (((∑ ξ : DirichletCharacter ℂ N,
      (logDeriv (L₀ (twist ξ)) 1 - logDeriv (L₀ ξ) 1)) - 1) / (N.totient : ℂ)).re
    let w (n : ℕ) := residueClass (1 : ZMod N) n * (1 - (χK n : ℝ))
    let S (r : ℕ) (x : ℝ) := (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n / n * (n : ℝ) ^ r) / x ^ r
    let R (x : ℝ) := S 0 x - S 1 x - Real.log x / N.totient - C
    let E (v : ℝ) := R (Real.exp v)
    Measurable E ∧ ∃ (C₀ : ℝ) (Φ : ℂ → ℂ),
      (∀ v ≥ (0 : ℝ), |E v| ≤ C₀ * Real.exp v) ∧
      (∀ s : ℂ, 2 < s.re → Φ s = ∫ v : ℝ in Set.Ioi 0, E v * Complex.exp ((1 - s) * v)) ∧
      AnalyticOnNhd ℂ (fun s ↦ (s - 1) * Φ s) {s | 1 ≤ s.re}

/-- A good second scale for two functions with regularized Laplace transforms. The threshold
for `t` works for every coefficient up to `exp t`. The point `u` may depend on the coefficient. -/
def H2 : Prop :=
  let regular (E : ℝ → ℝ) := Measurable E ∧ ∃ (C₀ : ℝ) (Φ : ℂ → ℂ),
    (∀ v ≥ (0 : ℝ), |E v| ≤ C₀ * Real.exp v) ∧
    (∀ s : ℂ, 2 < s.re → Φ s = ∫ v : ℝ in Set.Ioi 0, E v * Complex.exp ((1 - s) * v)) ∧
    AnalyticOnNhd ℂ (fun s ↦ (s - 1) * Φ s) {s | 1 ≤ s.re}
  ∀ E F : ℝ → ℝ, regular E → regular F → ∀ᶠ t : ℝ in atTop,
    ∀ c ∈ Set.Icc 0 (Real.exp t), ∃ u ∈ Set.Icc t (t ^ 2), E u - c * F u ≤ Real.exp (-t)

/-- The uniform two-scale inequality from admissible data. Here `m` counts the lifts,
`c = #tops / #thick` and `log b = x ^ ε`. Divide (⋆) by `a * #thick` and use
`f = φ(M) * #tops`. Replacing `log x₁` by any `u` in the window preserves the data bounds. -/
def H3 : Prop :=
  ∀ (M d : ℕ) [NeZero M] [Fact d.Prime], 18480 ∣ M → (M ∣ 2 * (d + 1) ∧ ¬ M ∣ d + 1) →
    let χK : DirichletCharacter ℤ d := quadraticChar (ZMod d)
    let L₀ {n : ℕ} [NeZero n] (ξ : DirichletCharacter ℂ n) :=
      if ξ = 1 then LFunctionTrivChar₁ n else ξ.LFunction
    let C (N : ℕ) [NeZero N] :=
      let twist (ξ : DirichletCharacter ℂ N) :=
        ξ.changeLevel (dvd_mul_right N d) *
          DirichletCharacter.changeLevel (dvd_mul_left d N) (χK.ringHomComp (Int.castRingHom ℂ))
      (((∑ ξ : DirichletCharacter ℂ N,
        (logDeriv (L₀ (twist ξ)) 1 - logDeriv (L₀ ξ) 1)) - 1) / (N.totient : ℂ)).re
    let w (N n : ℕ) := residueClass (1 : ZMod N) n * (1 - (χK n : ℝ))
    let S (N r : ℕ) (x : ℝ) := (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w N n / n * (n : ℝ) ^ r) / x ^ r
    let R (N : ℕ) [NeZero N] (x : ℝ) := S N 0 x - S N 1 x - Real.log x / N.totient - C N
    ∀ ε : ℝ, 0 < ε / 6 → ε < 1 / 100 → ∀ᶠ x : ℝ in atTop,
      let t := 1e6 * Real.log x
      ∃ (m : ℕ) (c : ℝ), Real.sqrt x ≤ m ∧ c ∈ Set.Icc 0 (x ^ ε) ∧
        ∀ u ∈ Set.Icc t (t ^ 2),
          (m : ℝ) * (R M x - R M (Real.exp u) + c * R 1 (Real.exp u)) ≤
            (M.totient : ℝ) * c * (x ^ ε) ^ 5

/-- Subtracting the two partial sums gives the parent's triangular smoothing kernel. -/
theorem smoothing_identity (w : ℕ → ℝ) (x : ℝ) :
    let S (r : ℕ) := (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n / n * (n : ℝ) ^ r) / x ^ r
    S 0 - S 1 = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, w n * ((n : ℝ)⁻¹ - x⁻¹) := by
  dsimp only
  simp only [pow_zero, pow_one, mul_one, div_one, Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
  rw [div_mul_cancel₀ _ hn0]
  ring

/-- The prime class gives exactly the divisibility conditions in the reference parameters. -/
theorem parameter_congruence {M d : ℕ} [NeZero M] (hM : 18480 ∣ M)
    (hc : d ≡ M / 2 - 1 [MOD M]) : M ∣ 2 * (d + 1) ∧ ¬ M ∣ d + 1 := by
  have hpos := NeZero.pos M
  obtain ⟨q, rfl⟩ := hM
  have hadd : d + 1 ≡ 18480 * q / 2 [MOD 18480 * q] := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ 18480 * q / 2)] using hc.add_right 1
  have hdouble := hadd.mul_left 2
  rw [show 2 * (18480 * q / 2) = 18480 * q by omega] at hdouble
  refine ⟨Nat.modEq_zero_iff_dvd.mp (hdouble.trans Nat.modulus_modEq_zero), fun h ↦ ?_⟩
  have hsmall := Nat.modEq_zero_iff_dvd.mp (hadd.symm.trans h.modEq_zero_nat)
  have := Nat.le_of_dvd (by omega : 0 < 18480 * q / 2) hsmall
  omega

/-- Combine the two-scale inequality with the good window at `t = 10^6 log x`.
The ratio costs at most one power of `x^ε` and the lift count saves a square root. -/
theorem eventually_le_of_window {R E F : ℝ → ℝ} {A ε : ℝ} (hA : 0 ≤ A)
    (hε : 0 < ε) (hsmall : ε < 1 / 100)
    (window : ∀ᶠ t : ℝ in atTop, ∀ c ∈ Set.Icc 0 (Real.exp t),
      ∃ u ∈ Set.Icc t (t ^ 2), E u - c * F u ≤ Real.exp (-t))
    (star : ∀ᶠ x : ℝ in atTop, let t := 1e6 * Real.log x
      ∃ (m : ℕ) (c : ℝ), Real.sqrt x ≤ m ∧ c ∈ Set.Icc 0 (x ^ ε) ∧
        ∀ u ∈ Set.Icc t (t ^ 2), (m : ℝ) * (R x - E u + c * F u) ≤ A * c * (x ^ ε) ^ 5) :
    ∀ᶠ x : ℝ in atTop, R x ≤ x ^ (8 * ε - 1 / 2) := by
  have ht : Tendsto (fun x : ℝ ↦ 1e6 * Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (by norm_num)
  have hlarge := (tendsto_rpow_atTop (by linarith : 0 < 2 * ε)).eventually_ge_atTop (A + 1)
  filter_upwards [star, ht.eventually window, eventually_ge_atTop (1 : ℝ), hlarge]
    with x ⟨m, c, hm, hc, hstar⟩ hw hx hAε
  have hx0 := zero_lt_one.trans_le hx
  have hm0 := (Real.sqrt_pos.2 hx0).trans_le hm
  have hcoeff : x ^ ε ≤ Real.exp (1e6 * Real.log x) := calc
    x ^ ε ≤ x ^ (1e6 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    _ = _ := by rw [Real.rpow_def_of_pos hx0, mul_comm]
  obtain ⟨u, hu, hwin⟩ := hw c ⟨hc.1, hc.2.trans hcoeff⟩
  have hcost : R x - E u + c * F u ≤ A * x ^ (6 * ε - 1 / 2) := calc
    _ ≤ A * c * (x ^ ε) ^ 5 / m := (le_div_iff₀ hm0).2 (by rw [mul_comm]; exact hstar u hu)
    _ ≤ A * (x ^ ε) * (x ^ ε) ^ 5 / Real.sqrt x := by
      apply div_le_div₀ (by positivity) _ (Real.sqrt_pos.2 hx0) hm
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc.2 hA) (by positivity)
    _ = _ := by
      rw [Real.rpow_sub hx0, Real.sqrt_eq_rpow, show 6 * ε = ε * (6 : ℝ) by ring,
        Real.rpow_mul hx0.le, Real.rpow_ofNat]
      ring
  have htail : Real.exp (-(1e6 * Real.log x)) ≤ x ^ (6 * ε - 1 / 2) := calc
    _ = x ^ (-1e6 : ℝ) := by rw [Real.rpow_def_of_pos hx0]; congr 1; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  calc R x = (R x - E u + c * F u) + (E u - c * F u) := by ring
    _ ≤ A * x ^ (6 * ε - 1 / 2) + x ^ (6 * ε - 1 / 2) := add_le_add hcost (hwin.trans htail)
    _ = (A + 1) * x ^ (6 * ε - 1 / 2) := by ring
    _ ≤ x ^ (2 * ε) * x ^ (6 * ε - 1 / 2) :=
      mul_le_mul_of_nonneg_right hAε (Real.rpow_nonneg hx0.le _)
    _ = x ^ (8 * ε - 1 / 2) := by rw [← Real.rpow_add hx0]; congr 1; ring

theorem main : H1 → H2 → H3 → OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1.H1 := by
  intro hpolar hwindow hstar M d _ _ hM hc
  have ⟨hd8, hcop⟩ := OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1.prime_class_conditions hM hc
  have hw := hwindow _ _ (hpolar M d hd8 hcop) (hpolar 1 d hd8 (Nat.coprime_one_left d))
  dsimp only
  intro β hhalf hone
  let ε := (β - 1 / 2) / 64
  have he : 0 < ε := by dsimp [ε]; linarith
  have he' : ε < 1 / 100 := by dsimp [ε]; linarith
  have hexp : 8 * ε - 1 / 2 ≤ β - 1 := by dsimp [ε]; linarith
  have hs := hstar M d hM (parameter_congruence hM hc) ε (by linarith) he'
  have hbound := eventually_le_of_window (A := (M.totient : ℝ)) (by positivity) he he' hw hs
  filter_upwards [hbound, eventually_ge_atTop (1 : ℝ)] with x h hx
  have hχ (n : ℕ) : quadraticChar (ZMod d) (n : ZMod d) = legendreSym d n := by
    simp [legendreSym]
  simp only [smoothing_identity, hχ] at h
  exact h.trans (Real.rpow_le_rpow_of_exponent_le hx hexp)

end OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1

/-
Copyright 2026 Anthropic, PBC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Reduction credit: @deepqntm.
Adapted from lsernau/grh-lean, grh-compact, commit 72fead102f663d5c7a407964a13dc0cf9d977207.
Based on Levent Alpöge's proof with Claude, shortened by Luke Sernau and colleagues.
-/

/-!
# The covolume comparison at two scales

Construct the thick places once in the unit group modulo the tower conductor. Lower the
second logarithmic scale within its window. The rank defect and the index of the short
family cost at most two powers of the logarithmic scale in the budget. Cancelling its
main height and evaluating the prime sums leaves the ratio of the two place counts.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1_H3_R1

open ArithmeticFunction.vonMangoldt DirichletCharacter Filter Finset Real
open scoped Classical

/-- A Behrend sphere in the coset of a cyclic subgroup. All ratios with
`0 < i < j ≤ L` are excluded simultaneously after projection. -/
def H1 : Prop :=
  ∀ {G H : Type} [CommGroup G] [CommGroup H] (φ : G →* H) (c g : G) (n K L : ℕ),
    0 < L → (L * K) ^ n ≤ orderOf (φ g) →
    ∃ T : Finset G, (∀ σ ∈ T, ∃ e : ℕ, σ = c * g ^ e) ∧
      (K : ℝ) ^ n / (n * (K : ℝ) ^ 2) ≤ #T ∧
      ∀ i j : ℕ, 0 < i → i < j → j ≤ L → ∀ σ ∈ T, ∀ τ ∈ T, ∀ ρ ∈ T,
        φ (τ / σ) ^ j = φ (ρ / σ) ^ i → φ (τ / σ) = 1

/-- Arithmetic parameters for the thick places. The lift count is dyadic, the tower
degree is `A * 2^s`, and the generator is trivial modulo `M*A`. Its projected order
accommodates the digit box, whose sphere supplies at least the tower degree divided by
`B = log b` places. Here `v` is the original value of `log x₁`. -/
def H2 : Prop :=
  ∀ (M : ℕ) [NeZero M], 18480 ∣ M → ∀ ε : ℝ, 0 < ε / 6 → ε < 1 / 100 →
    ∀ᶠ x : ℝ in atTop,
      let B := x ^ ε
      let v := x ^ (ε / 6)
      (1e6 * log x) ^ 2 ≤ v ∧ 100 * log B ≤ log x ∧ 1e6 * v ≤ B ∧ 6 * log v ≤ log B ∧
      ∃ e : ℕ, let s := (e + 1) * 22
        let A := 3 ^ (Nat.log 3 s + 5)
        let Q := M * A * 2 ^ s
        ((2 ^ (e + 1) : ℕ) : ℝ) ∈ Set.Icc (√x) (2 * √x) ∧ (s : ℝ) ≤ 32 * log x ∧
        ∃ (p : 2 ^ (s + 1) ∣ Q) (g : (ZMod Q)ˣ) (n K : ℕ),
          ZMod.unitsMap (dvd_mul_right (M * A) (2 ^ s)) g = 1 ∧
          (324 * s * K) ^ n ≤ orderOf (ZMod.unitsMap p g) ∧
          ((A * 2 ^ s : ℕ) : ℝ) / B ≤ (K : ℝ) ^ n / (n * (K : ℝ) ^ 2)

/-- Numerical covolume bounds for the same family of rows. Units label the infinite
places. The congruence and three-term conditions on `T` are the admissibility conditions
on the thick places. The order `a` and all geometric witnesses may vary with `u`.
Here `r` is the fraction of the row dimension spanned, `V` the logarithmic covolume
bound per dimension and `δ` the log index per dimension. The upper bound comes from
Theorems A and B, the lower from Theorem C. Each top contributes its original finite
prime sum less the mean ask computed from the nominal weights. -/
def H3 : Prop :=
  ∀ (M d : ℕ) [NeZero M] [Fact d.Prime], 18480 ∣ M → (M ∣ 2 * (d + 1) ∧ ¬ M ∣ d + 1) →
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
      ∃ a : ℕ, b ≤ a ∧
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
        ∃ h V r δ : ℝ, r ∈ Set.Icc (1 - 4 / b ^ 2) 1 ∧ |h| + m * |rem| ≤ b ^ 2 * x ^ 99 ∧
          δ ≤ 5 * log (1 + b ^ 2) * budget ∧ V ≤ r * (h - m * rem + B * budget) ∧
          h - 3 * (B * budget) ≤ V + 2 * δ

/-- Evaluate the original remainder over the tops. Translating a top by the place of
`-n` picks up the thick weight precisely in the selected residue class, for terms with
nonzero prime weight. Subtracting the mean leaves the two centered prime errors. -/
def H4 : Prop :=
  ∀ (M d : ℕ) [NeZero M] [Fact d.Prime], 18480 ∣ M → (M ∣ 2 * (d + 1) ∧ ¬ M ∣ d + 1) →
    let χ := quadraticChar (ZMod d)
    let L₀ {N : ℕ} [NeZero N] (ξ : DirichletCharacter ℂ N) :=
      if ξ = 1 then LFunctionTrivChar₁ N else ξ.LFunction
    let C (N : ℕ) [NeZero N] :=
      let twist (ξ : DirichletCharacter ℂ N) := ξ.changeLevel (dvd_mul_right N d) *
        DirichletCharacter.changeLevel (dvd_mul_left d N) (χ.ringHomComp (Int.castRingHom ℂ))
      (((∑ ξ : DirichletCharacter ℂ N,
        (logDeriv (L₀ (twist ξ)) 1 - logDeriv (L₀ ξ) 1)) - 1) / (N.totient : ℂ)).re
    let w (N n : ℕ) := residueClass (1 : ZMod N) n * (1 - (χ n : ℝ))
    let S (N r : ℕ) (z : ℝ) := (∑ n ∈ Icc 1 ⌊z⌋₊, w N n / n * (n : ℝ) ^ r) / z ^ r
    let R (N : ℕ) [NeZero N] (z : ℝ) := S N 0 z - S N 1 z - log z / N.totient - C N
    let κ := (logDeriv (DirichletCharacter.LFunction (χ.ringHomComp (Int.castRingHom ℂ))) 1).re -
      eulerMascheroniConstant - 1
    ∀ (s a : ℕ) (x u : ℝ), 0 < x → x ≤ a → exp u ≤ a →
      let A := 3 ^ (Nat.log 3 s + 5)
      let q : ℕ := A * 2 ^ s
      let Q := M * A * 2 ^ s
      let tops := univ.filter fun τ : (ZMod Q)ˣ ↦ ZMod.unitsMap (dvd_mul_of_dvd_left
        (dvd_mul_right M A) (2 ^ s)) τ = 1
      let place (n : ℕ) : (ZMod Q)ˣ := if h : IsUnit (-(n : ZMod Q)) then h.unit else 1
      ∀ T : Finset (ZMod Q)ˣ, (∀ σ ∈ T, ZMod.unitsMap (dvd_mul_right (M * A) (2 ^ s)) σ = -1) →
        let W (σ : (ZMod Q)ˣ) := (a : ℝ) / (if σ ∈ T then x else exp u)
        let ask τ := ∑ n ∈ Icc 1 a, w 1 n * ((a : ℝ) / n - W (place n * τ))⁺
        let avg := a * (log a + κ - (∑ σ, log (W σ)) / (M.totient * (q : ℝ)))
        ∑ τ ∈ tops, (ask τ - avg) =
          #T * (a * (R M x - R M (exp u))) + q * (a * R 1 (exp u))

/-- Remove the rank defect using the crude height bound, then cancel the common height. -/
theorem compare_covolume {B b U X m rem h V r δ : ℝ}
    (hb : 0 < b) (hm : 0 ≤ m) (hL : 0 ≤ B * U) (hX : 0 ≤ X)
    (hr : r ∈ Set.Icc (1 - 4 / b ^ 2) 1)
    (hcrude : |h| + m * |rem| ≤ b ^ 2 * X)
    (hindex : δ ≤ 5 * log (1 + b ^ 2) * U)
    (hupper : V ≤ r * (h - m * rem + B * U)) (hlower : h - 3 * (B * U) ≤ V + 2 * δ) :
    m * rem ≤ 4 * B * U + 4 * X + 10 * log (1 + b ^ 2) * U := by
  let H := h - m * rem + B * U
  have hneg : -H ≤ b ^ 2 * X := by
    dsimp [H]
    linarith [neg_le_abs h, mul_le_mul_of_nonneg_left (le_abs_self rem) hm]
  have hmiss : (1 - r) * (-H) ≤ 4 * X := calc
    _ ≤ (1 - r) * (b ^ 2 * X) := mul_le_mul_of_nonneg_left hneg (sub_nonneg.mpr hr.2)
    _ ≤ (4 / b ^ 2) * (b ^ 2 * X) :=
      mul_le_mul_of_nonneg_right (by linarith [hr.1]) (by positivity)
    _ = _ := by field_simp
  change V ≤ r * H at hupper
  have hV : V ≤ H + 4 * X := by linarith [show r * H = H + (1 - r) * (-H) by ring]
  dsimp [H] at hV
  linarith

/-- At the admissible scales the rank and index errors fit inside two powers of `log b`. -/
theorem absorb_errors {B U X : ℝ} (hB : 100 ≤ B) (hX : X ≤ U) (hU : 0 ≤ U) :
    4 * B * U + 4 * X + 10 * log (1 + (exp B) ^ 2) * U ≤ B ^ 2 * U := by
  have hb : 1 ≤ (exp B) ^ 2 := one_le_pow₀ (Real.one_le_exp (by linarith))
  have hlog : log (1 + (exp B) ^ 2) ≤ 3 * B := calc
    _ ≤ log (exp B * (exp B) ^ 2) := by
      apply Real.log_le_log (by positivity)
      calc
        1 + (exp B) ^ 2 ≤ 2 * (exp B) ^ 2 := by linarith only [hb]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp B, hB]) (sq_nonneg _)
    _ = 3 * B := by rw [Real.log_mul (exp_pos B).ne' (by positivity), Real.log_pow, log_exp]; ring
  have hcoef : 4 * B + 4 + 10 * (3 * B) ≤ B ^ 2 := by nlinarith [sq_nonneg (B - 50)]
  nlinarith only [mul_le_mul_of_nonneg_right hlog hU, mul_le_mul_of_nonneg_right hcoef hU, hX]

/-- Divide by the long order and the number of thick places, using
`f = φ(M) * #tops` and `budget = f * a * B^3`. -/
theorem normalize_remainder {a k q φ m B Δ R : ℝ} (ha : 0 < a) (hk : 0 < k)
    (h : m * (k * (a * Δ) + q * (a * R)) ≤ B ^ 2 * (φ * q * a * B ^ 3)) :
    m * (Δ + q / k * R) ≤ φ * (q / k) * B ^ 5 := by
  apply (mul_le_mul_iff_right₀ (mul_pos ha hk)).mp
  calc
    _ = m * (k * (a * Δ) + q * (a * R)) := by field_simp [hk.ne']
    _ ≤ _ := h
    _ = _ := by field_simp [hk.ne']

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1.H3 := by
  intro behrend parameters geometry evaluation M d _ _ hM hd
  dsimp only
  intro ε hε hsmall
  have log_large := Real.tendsto_log_atTop.eventually_ge_atTop 1
  filter_upwards [parameters M hM ε hε hsmall, geometry M d hM hd ε hε hsmall,
    log_large, eventually_ge_atTop (1 : ℝ)] with x data geom hxlog hx
  obtain ⟨hwindow, hfirst, hupper, hsix, e, hm, hs, p, g, n, K, hg, horder, hdensity⟩ := data
  let s := (e + 1) * 22
  let A := 3 ^ (Nat.log 3 s + 5)
  let q : ℕ := A * 2 ^ s
  let m : ℕ := 2 ^ (e + 1)
  let B := x ^ ε
  have hs0 : 0 < 324 * s := by dsimp [s]; positivity
  obtain ⟨T, hcoset, hcard, hsparse⟩ :=
    behrend (ZMod.unitsMap p) (-1) g n K (324 * s) hs0 horder
  have hclass : ∀ σ ∈ T, ZMod.unitsMap (dvd_mul_right (M * A) (2 ^ s)) σ = -1 := by
    intro σ hσ
    obtain ⟨j, rfl⟩ := hcoset σ hσ
    rw [map_mul, map_pow, hg, one_pow, mul_one]
    apply Units.ext
    simp [ZMod.unitsMap]
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hB0 : 0 < B := Real.rpow_pos_of_pos hx0 _
  have hq : 0 < (q : ℝ) := by dsimp [q, A]; positivity
  have hdens : (q : ℝ) / B ≤ #T := hdensity.trans hcard
  have hk : 0 < (#T : ℝ) := (div_pos hq hB0).trans_le hdens
  refine ⟨m, (q : ℝ) / #T, hm.1, ⟨(div_pos hq hk).le, (div_le_iff₀ hk).2 ?_⟩, ?_⟩
  · change (q : ℝ) ≤ B * #T
    rw [mul_comm B]
    exact (div_le_iff₀ hB0).1 hdens
  intro u hu
  have hu0 : 0 < u := lt_of_lt_of_le (by linarith only [hxlog] : 0 < 1e6 * log x) hu.1
  have huv := hu.2.trans hwindow
  have huB : 1e6 * u ≤ B := (mul_le_mul_of_nonneg_left huv (by norm_num)).trans hupper
  have hlog : 6 * log u ≤ log B :=
    (mul_le_mul_of_nonneg_left (Real.log_le_log hu0 huv) (by norm_num)).trans hsix
  obtain ⟨a, ha, h, V, r, δ, hr, hcrude, hindex, hshort, hlong⟩ :=
    geom e hm hs p T hclass hsparse u hfirst hu.1 huB hlog
  have hu1 : 1 ≤ u := by linarith only [hxlog, hu.1]
  have hB : 100 ≤ B := by linarith only [hu1, huB]
  have hu_a : exp u ≤ (a : ℝ) := (Real.exp_le_exp.mpr (by linarith only [hu1, huB])).trans ha
  have hx99 : x ^ 99 ≤ (a : ℝ) := calc
    x ^ 99 = exp (99 * log x) := by
      simpa only [Nat.cast_ofNat, Real.exp_log hx0] using (Real.exp_nat_mul (log x) 99).symm
    _ ≤ exp B := Real.exp_le_exp.mpr (by linarith only [hxlog, hu.1, huB])
    _ ≤ _ := ha
  have hxa := (le_self_pow₀ hx (by norm_num : (99 : ℕ) ≠ 0)).trans hx99
  have ha0 := (exp_pos B).trans_le ha
  have hφ : 1 ≤ (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos M)
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast (show 0 < q by exact_mod_cast hq)
  let U := (M.totient : ℝ) * q * a * B ^ 3
  have hU : x ^ 99 ≤ U := calc
    _ ≤ (a : ℝ) := hx99
    _ ≤ U := by
      dsimp [U]
      calc (a : ℝ) = 1 * 1 * a * 1 := by ring
           _ ≤ _ := by
             gcongr
             exact one_le_pow₀ (by linarith only [hB] : 1 ≤ B)
  have hraw := (compare_covolume (exp_pos B) (Nat.cast_nonneg m)
    (mul_nonneg hB0.le (show 0 ≤ U by dsimp [U]; positivity))
    (show 0 ≤ x ^ 99 by positivity) hr hcrude hindex hshort hlong).trans
    (absorb_errors hB hU (by dsimp [U]; positivity))
  have hsum := evaluation M d hM hd s a x u hx0 hxa hu_a T hclass
  rw [hsum] at hraw
  exact normalize_remainder ha0 hk hraw

end OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1_H3_R1

/-
Copyright 2026 Anthropic, PBC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Reduction credit: @deepqntm.
Adapted from lsernau/grh-lean, grh-compact, commit 72fead102f663d5c7a407964a13dc0cf9d977207
(`star_inequality` in `New/Main.lean`, `Data.abs_mainHeight_add_remainder_le` in
`New/Endgame/ShortAndEnough.lean`).
Based on Levent Alpöge's proof with Claude, shortened by Luke Sernau and colleagues.
-/

/-!
# The crude remainder bound, apart from the covolume comparison

The crude bound `|h| + m |rem| ≤ b² x⁹⁹` has two halves of different nature. The main height
`h = m k 𝖴` is a geometric quantity and stays with the covolume comparison (Theorems A, B, C),
whose witnesses are produced at one order `a` in the window `[b, b²]` (the construction takes
the least multiple of the conductor above `x b`). The remainder is a finite prime sum, and at
every order in the window it is crudely small: each ask is at most `2 a log a (1 + log a)`, the
mean ask is `a` times logarithms of the scales, there are at most `Q` tops, and `m`, `q` and the
logarithms are powers of `x` far below `x⁹⁸`. The two halves add up since `2 ≤ x`.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1_H3_R1_H3_R1

open ArithmeticFunction.vonMangoldt DirichletCharacter Filter Finset Real
open scoped Classical

/-- Theorems A, B and C for the rows at an order `a ∈ [b, b²]`: the fraction `r` of the row
dimension spanned, the logarithmic covolume bound `V` and the log index `δ` per dimension, with
the main height `h` crudely at most `b² x⁹⁸`. The upper bound comes from Theorems A and B, the
lower from Theorem C. -/
def H1 : Prop :=
  ∀ (M d : ℕ) [NeZero M] [Fact d.Prime], 18480 ∣ M → (M ∣ 2 * (d + 1) ∧ ¬ M ∣ d + 1) →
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

/-- The crude bound for the remainder at every order `a ∈ [b, b²]`, for any set `T` of thick
places and any second scale `u ∈ [10⁶ log x, B / 10⁶]`. -/
def H2 : Prop :=
  ∀ (M d : ℕ) [NeZero M] [Fact d.Prime], ∀ ε : ℝ, 0 < ε → ε < 1 / 100 →
    ∀ᶠ x : ℝ in atTop, ∀ e : ℕ,
      let m : ℕ := 2 ^ (e + 1)
      let s := (e + 1) * 22
      let A := 3 ^ (Nat.log 3 s + 5)
      let q : ℕ := A * 2 ^ s
      let B := x ^ ε
      let b := exp B
      (m : ℝ) ≤ 2 * √x → (s : ℝ) ≤ 32 * log x →
      ∀ (T : Finset (ZMod (M * A * 2 ^ s))ˣ) (u : ℝ), 1e6 * log x ≤ u → 1e6 * u ≤ B →
      ∀ a : ℕ, b ≤ a → (a : ℝ) ≤ b ^ 2 →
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
        m * |rem| ≤ b ^ 2 * x ^ 98

/-- Two crude halves of size `b² x⁹⁸` fit in `b² x⁹⁹` once `2 ≤ x`. -/
theorem add_halves {H R c x : ℝ} (hx : 2 ≤ x) (hc : 0 ≤ c) (hH : H ≤ c * x ^ 98)
    (hR : R ≤ c * x ^ 98) : H + R ≤ c * x ^ 99 := by
  have h98 : 0 ≤ c * x ^ 98 := mul_nonneg hc (pow_nonneg (by linarith) _)
  have : c * x ^ 99 = c * x ^ 98 * x := by ring
  rw [this]
  nlinarith

theorem main : H1 → H2 → OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1_H3_R1.H3 := by
  intro geometry crude M d _ _ hM hd ε hε hsmall
  have hε0 : 0 < ε := by linarith
  filter_upwards [geometry M d hM hd ε hε hsmall, crude M d ε hε0 hsmall,
    eventually_ge_atTop (2 : ℝ)] with x hgeom hcrude hx
  intro e
  dsimp only at hgeom hcrude ⊢
  intro hm hs p T hT hsparse u hfirst hu hub hlog
  obtain ⟨a, hba, hab, h, V, r, δ, hr, hh, hδ, hV, hC⟩ :=
    hgeom e hm hs p T hT hsparse u hfirst hu hub hlog
  have hrem := hcrude e hm.2 hs T u hu hub a hba hab
  exact ⟨a, hba, h, V, r, δ, hr, add_halves hx (by positivity) hh hrem, hδ, hV, hC⟩

end OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1_H3_R1_H3_R1

namespace GoldbachCovolumeBankH1R1H1
/-
Copyright 2026 Anthropic, PBC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Port of the selected-prime criterion in lsernau/grh-lean, commit
72fead102f663d5c7a407964a13dc0cf9d977207. Original proof by Levent Alpöge with Claude,
shortened by Luke Sernau and colleagues. The parent reduction is credited to @deepqntm.
Adapted for Lean 4.33.1 from the compact edition and the corresponding expanded arguments
in the readable edition. Both editions credit the Mathlib authors (Apache-2.0). The
relevant Mathlib sources for the adapted arguments are
AnalyticAt.tendsto_mul_logDeriv_simple_zero, ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux,
DirichletCharacter.continuousOn_neg_logDeriv_LFunctionTrivChar₁ and LSeries_eq_mul_integral_aux.
-/

/-!
# The Laplace transform of the centered prime error

We construct the continuation from logarithmic derivatives of Dirichlet L-functions.
The polar theorem supplies the growth estimate, the integral identity and analyticity
of the regularized transform.
-/

noncomputable section

open scoped Classical
namespace SelectedPrimeLandau

open ArithmeticFunction DirichletCharacter Complex Set Filter MeasureTheory Metric ProbabilityTheory
  Nat Topology ComplexOrder AnalyticOnNhd Real

section

section Characters

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

/- ### Characters and `L`-functions -/

/-- For a prime d, the Legendre symbol (·/d) as an integer-valued Dirichlet character modulo d; for
d ≡ 3 mod 4 it is the character χ_K of K = ℚ(√−d). -/
def chiK : DirichletCharacter ℤ d := quadraticChar (ZMod d)

lemma chiK_eq_legendreSym (n : ℕ) : chiK d n = legendreSym d n := by simp [chiK, legendreSym]

/-- The product of `χ`, a character modulo `N`, and the Legendre symbol `(·/d)`, as a character
modulo `N * d`. -/
def quadTwist : DirichletCharacter ℂ (N * d) :=
  χ.changeLevel (dvd_mul_right N d) * .changeLevel (dvd_mul_left d N) ((chiK d).ringHomComp (Int.castRingHom ℂ))

/-- The entire function equal to L(s, χ) if χ is not principal, and to the continuation of
(s − 1)L(s, χ) if χ is principal. -/
def entireL : ℂ → ℂ := if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ N else χ.LFunction

end Characters

variable {N : ℕ} (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

/- ### The quadratic twist of a character -/

/-- The twist of `χ` by the Legendre symbol takes the value `χ(n) (n/d)` at an integer `n`. -/
lemma quadTwist_apply (n : ℤ) : quadTwist χ d n = χ n * legendreSym d n := by
  -- Both sides vanish unless `n` is prime to `N` and to `d`; then the change of level keeps values.
  rw [show (legendreSym d n : ℂ) = (chiK d).ringHomComp (Int.castRingHom ℂ) n from rfl]
  by_cases h_cop : IsCoprime n (N * d : ℕ)
  · rw [quadTwist, MulChar.mul_apply, changeLevel_eq_cast_of_dvd' _ _ h_cop,
      changeLevel_eq_cast_of_dvd' _ _ h_cop]
  · rw [(apply_eq_zero_iff (quadTwist χ d) n).2 h_cop, zero_eq_mul, apply_eq_zero_iff,
      apply_eq_zero_iff]
    rwa [Nat.cast_mul, IsCoprime.mul_right_iff, not_and_or] at h_cop

/-- For a Dirichlet character `χ` mod `N` and an odd prime `d` coprime to `N`, the twist of `χ` by
the Legendre symbol `(·/d)`, a character mod `N * d`, is not principal. -/
lemma quadTwist_ne_one (hd : d ≠ 2) (hN : N.Coprime d) : quadTwist χ d ≠ 1 := by
  -- Take a non-residue `a` mod `d`, and `n` with `n ≡ 1` mod `N` and `n ≡ a` mod `d`. The twist is
  -- `-1` at `n`, while a value `x` of the trivial character satisfies `x * x = x`.
  intro h_one
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (F := ZMod d) (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨n, (hn_N : n ≡ 1 [MOD N]), (hn_d : n ≡ a.val [MOD d])⟩ := chineseRemainder hN 1 a.val
  have hn_one : (n : ZMod N) = 1 := by simpa [← ZMod.natCast_eq_natCast_iff] using hn_N
  have hn_a : (n : ZMod d) = a := by simpa [← ZMod.natCast_eq_natCast_iff] using hn_d
  have h_val : quadTwist χ d n = -1 := by
    simpa [hn_one, legendreSym, hn_a, ha] using quadTwist_apply χ d n
  have h_sq : quadTwist χ d n * quadTwist χ d n = quadTwist χ d n := by
    simp [← MulChar.mul_apply, h_one]
  norm_num [h_val] at h_sq

/- ### Polar functions and Laplace integrals -/

/-- `E` is measurable, `|E v| ≤ C e^v` for all `v ≥ 0`, and its transform
`∫₀^∞ E(v) e^{(1-s)v} dv` continues from `re s > 2` to a meromorphic function on `ℂ` whose poles in
`re s > 0` are at most simple; for `re ρ > 0`, `r ρ` is the residue at `ρ`, and `0` where there is
no pole. For `E(v) = R(e^v)` the transform is `∫₁^∞ R(y) y^{-s} dy`. -/
def IsPolar (E : ℝ → ℝ) (r : ℂ → ℂ) : Prop :=
  Measurable E ∧
  ∃ (C : ℝ) (Φ : ℂ → ℂ),
    Meromorphic Φ ∧
    -- (a) exponential growth
    (∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) ∧
    -- (b) `Φ` is the transform of `E` far to the right
    (∀ s : ℂ, 2 < re s → Φ s = ∫ v : ℝ in Ioi 0, E v * Complex.exp ((1 - s) * v)) ∧
    AnalyticOnNhd ℂ (fun s ↦ (s - 1) * Φ s) {s | 1 ≤ s.re} ∧
    -- At most simple poles in the right half-plane, with residues given by r.
    ∀ ρ : ℂ, 0 < re ρ → Tendsto (fun z ↦ (z - ρ) * Φ z) (𝓝[≠] ρ) (𝓝 (r ρ))

variable {E : ℝ → ℝ} [NeZero N] {s : ℂ}

/-- If `E` is measurable and `|E v| ≤ C e^v` for `v ≥ 0`, the transform
`∫₀^∞ E(v) e^{(1-s)v} dv` converges for `re s > 2`. -/
lemma integrableOn_laplace_of_abs_le {C : ℝ} (hE : Measurable E)
    (hE_growth : ∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) (hs : 2 < s.re) :
    IntegrableOn (fun v : ℝ ↦ E v * Complex.exp ((1 - s) * v)) (Ioi 0) := by
  -- The integrand is bounded by `C * exp ((2 - re s) * v)`, whose exponent is negative.
  refine ((integrableOn_exp_mul_Ioi (sub_neg.2 hs) 0).const_mul C).mono' (by fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_)
  calc
    ‖E v * cexp ((1 - s) * v)‖ = |E v| * ((1 - s.re) * v).exp := by simp [norm_exp]
    _ ≤ C * v.exp * ((1 - s.re) * v).exp := by grw [hE_growth v hv.le]
    _ = C * ((2 - s.re) * v).exp := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf

/-- For `re s > 0`, the Laplace transform of `t ^ k` at `s` is `k! / s ^ (k + 1)`. -/
lemma laplace_pow {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ∫ t : ℝ in Ioi 0, t ^ k * Complex.exp (-s * t) = k ! / s ^ (k + 1) := by
  -- Differentiate `∫₀^∞ exp (z t) dt = -1 / z` (for `re z < 0`) `k` times under the integral sign,
  -- reading the integral as a moment generating function, and put `z = -s`.
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hs_neg : (-s).re < 0 := neg_neg_of_pos hs
  have h_int : (-s).re ∈ interior (integrableExpSet id μ) :=
    interior_maximal (fun a ha ↦ integrableOn_exp_mul_Ioi ha 0) isOpen_Iio hs_neg
  have h_eq : EqOn (complexMGF id μ) (fun z ↦ -z⁻¹) {z | z.re < 0} :=
    fun z hz ↦ (integral_exp_mul_complex_Ioi hz 0).trans (by simp [neg_div])
  rw [show ∫ t : ℝ in Ioi 0, t ^ k * Complex.exp (-s * t) = iteratedDeriv k (complexMGF id μ) (-s)
      from (iteratedDeriv_complexMGF h_int k).symm,
    h_eq.iteratedDeriv_of_isOpen (isOpen_re_lt 0) k hs_neg]
  simp [iteratedDeriv_eq_iterate, zpow_sub₀ (neg_ne_zero.2 (ne_zero_of_re_pos hs)), neg_pow s,
    field, pow_succ]

/- ### The logarithmic derivative of a Dirichlet L-function -/

lemma analyticAt_entireL (s : ℂ) : AnalyticAt ℂ (entireL χ) s := by
  refine Differentiable.analyticAt ?_ s
  rw [entireL]
  split_ifs with hχ
  exacts [differentiable_LFunctionTrivChar₁ N, differentiable_LFunction hχ]

/-- `entireL χ` has no zero in `re s ≥ 1`. -/
lemma entireL_ne_zero (hs : 1 ≤ s.re) : entireL χ s ≠ 0 := by
  rw [entireL]
  split_ifs with hχ
  · obtain rfl | hs_ne := eq_or_ne s 1
    · exact LFunctionTrivChar₁_apply_one_ne_zero N
    · rw [LFunctionTrivChar₁, Function.update_of_ne hs_ne]
      exact mul_ne_zero (sub_ne_zero.2 hs_ne) (LFunction_ne_zero_of_one_le_re 1 (.inr hs_ne) hs)
  · exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

/-- For `re s > 1`, the series `∑ χ(n) Λ(n) n^{-s}` has the sum `-L'/L(s, χ)`, written through
`entireL χ`, which is `L(s, χ)`, or `(s - 1) L(s, χ)` for principal `χ`. The term `1 / (s - 1)` is
present only for `χ = 1`. -/
lemma LSeriesHasSum_mul_vonMangoldt (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ ↦ χ n * Λ n) s
      ((if χ = 1 then 1 else 0) / (s - 1) - logDeriv (entireL χ) s) := by
  refine LSeriesHasSum_iff.2 ⟨χ.LSeriesSummable_twist_vonMangoldt hs, ?_⟩
  -- The series is `-L' / L`; for `χ = 1` the factor `s - 1` of `entireL` adds `1 / (s - 1)` to the
  -- logarithmic derivative.
  have hs_ne : s ≠ 1 := ne_of_apply_ne re hs.ne'
  have h_series : LSeries (fun n : ℕ ↦ χ n * Λ n) s = -deriv χ.LFunction s / χ.LFunction s := by
    rw [χ.deriv_LFunction_eq_deriv_LSeries hs, χ.LFunction_eq_LSeries hs]
    exact χ.LSeries_twist_vonMangoldt_eq hs
  have hL_ne : χ.LFunction s ≠ 0 := χ.LFunction_ne_zero_of_one_le_re (.inr hs_ne) hs.le
  rw [h_series, entireL, logDeriv_apply]
  obtain rfl | hχ := eq_or_ne χ 1
  · rw [if_pos rfl, if_pos rfl, deriv_LFunctionTrivChar₁_apply_of_ne_one N hs_ne,
      LFunctionTrivChar₁, Function.update_of_ne hs_ne, LFunctionTrivChar]
    field_simp [sub_ne_zero.2 hs_ne]
    ring
  · simp [hχ, neg_div]

/-- A function continuous at `s` has residue zero there. -/
lemma tendsto_sub_mul_of_continuousAt {f : ℂ → ℂ} (hf : ContinuousAt f s) :
    Tendsto (fun z : ℂ ↦ (z - s) * f z) (𝓝[≠] s) (𝓝 0) := by
  simpa using ((tendsto_id.sub_const s).mul hf).mono_left nhdsWithin_le_nhds

lemma analyticOrderAt_entireL_ne_top (s : ℂ) : analyticOrderAt (entireL χ) s ≠ ⊤ := by
  -- An entire function of infinite order at a point is zero, but `entireL χ 1 ≠ 0`.
  exact fun h_top ↦ entireL_ne_zero χ le_rfl
    (congrFun ((analyticOrderAt_eq_top_iff_eq_zero s (analyticAt_entireL χ)).1 h_top) 1)

/-- The logarithmic derivative of `entireL χ`, which is `L(s, χ)`, or `(s - 1) L(s, χ)` for
principal `χ`, has at most a simple pole at `s`. Its residue is the order of vanishing of
`entireL χ` at `s`. -/
lemma tendsto_sub_mul_logDeriv_entireL_analyticOrderNatAt (s : ℂ) :
    Tendsto (fun z : ℂ ↦ (z - s) * logDeriv (entireL χ) z) (𝓝[≠] s)
      (𝓝 (analyticOrderNatAt (entireL χ) s : ℂ)) := by
  -- Near `s` the function `entireL χ` is `(z - s) ^ n • g z` with `g s ≠ 0`.
  set n : ℕ := analyticOrderNatAt (entireL χ) s
  obtain ⟨g, hg, hg_ne, h_eq⟩ :
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g s ∧ g s ≠ 0 ∧ entireL χ =ᶠ[𝓝 s] fun z ↦ (z - s) ^ n • g z :=
    (analyticAt_entireL χ s).analyticOrderAt_ne_top.1 (analyticOrderAt_entireL_ne_top χ s)
  -- The logarithmic derivative is `n / (z - s) + g' / g`, and `g' / g` is continuous at `s`.
  have h_lim : Tendsto (fun z : ℂ ↦ n + (z - s) * logDeriv g z) (𝓝[≠] s) (𝓝 (n : ℂ)) := by
    have h_cont : ContinuousAt (logDeriv g) s := (hg.deriv.div hg hg_ne).continuousAt
    simpa using (tendsto_sub_mul_of_continuousAt h_cont).const_add (n : ℂ)
  refine h_lim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds h_eq.deriv, nhdsWithin_le_nhds h_eq,
    nhdsWithin_le_nhds (hg.continuousAt.eventually_ne hg_ne),
    nhdsWithin_le_nhds hg.eventually_analyticAt, self_mem_nhdsWithin]
    with z hz_deriv hz hgz hg_an (hzs : z ≠ s)
  symm
  calc
    (z - s) * logDeriv (entireL χ) z = (z - s) * logDeriv (fun w : ℂ ↦ (w - s) ^ n * g w) z := by
      simp only [logDeriv_apply, hz, hz_deriv, smul_eq_mul]
    _ = (z - s) * (n / (z - s) + logDeriv g z) := by
      have h_mul : logDeriv (fun w : ℂ ↦ (w - s) ^ n * g w) z =
          logDeriv (fun w : ℂ ↦ (w - s) ^ n) z + logDeriv g z :=
        logDeriv_mul z (pow_ne_zero n (sub_ne_zero.2 hzs)) hgz (by fun_prop) hg_an.differentiableAt
      rw [h_mul, logDeriv_fun_pow (by fun_prop)]
      simp [logDeriv_apply, div_eq_mul_inv]
    _ = n + (z - s) * logDeriv g z := by field_simp [sub_ne_zero.2 hzs]

end
end SelectedPrimeLandau
end

noncomputable section
open scoped Classical
namespace SelectedPrimeLandau
open ArithmeticFunction DirichletCharacter Complex Finset Filter MeasureTheory Nat Real Topology vonMangoldt

variable (d : ℕ) [Fact d.Prime] (q : ℕ)

/- ### The weights, their partial sums and the error term -/

/-- The weight `λ(n) = Λ(n) (1 - χ_K(n))` for `n ≡ 1` mod `q`, and `0` for other `n`. Here `Λ` is
the von Mangoldt function and `χ_K = chiK d` is the Legendre symbol `(·/d)`. -/
def lambdaClass (n : ℕ) : ℝ := residueClass (1 : ZMod q) n * (1 - chiK d n)

/-- The sum `y ^ (-r) ∑_{1 ≤ n ≤ y} λ(n) n ^ (r - 1)` with `λ = lambdaClass d q`, used for
`r = 0` and `r = 1`. -/
def lambdaSum (r : ℕ) (y : ℝ) : ℝ :=
  (∑ n ∈ Icc 1 ⌊y⌋₊, lambdaClass d q n / n * n ^ r) / y ^ r

/-- The function `G_q` with `φ(q) G_q = (L_q^K)' / L_q^K - L_q' / L_q - 1` away from the zeros of
`L_q` and `L_q^K`, which are the products of the `entireL ψ` and of the `entireL (quadTwist ψ d)`
over all characters `ψ` mod `q`. For odd `d` prime to `q` and `re s > 1` it is
`∑ λ(n) n ^ (-s) - s / (φ(q) (s - 1))`. -/
def logDerivMean [NeZero q] (s : ℂ) : ℂ :=
  (∑ ψ : DirichletCharacter ℂ q,
    (logDeriv (entireL (quadTwist ψ d)) s - logDeriv (entireL ψ) s) - 1) / φ q

/-- The remainder `R_q(x) = ∑_{n ≤ x} λ(n) (1/n - 1/x) - log x / φ(q) - c_q`, with
`λ = lambdaClass d q` and `c_q = re G_q(1)`, where `G_q = logDerivMean d q`. -/
def primeError [NeZero q] (x : ℝ) : ℝ :=
  lambdaSum d q 0 x - lambdaSum d q 1 x - x.log / φ q - re (logDerivMean d q 1)

/-- For a prime `d`, the Legendre symbol `chiK d n = (n/d)` takes the values `0`, `1` and `-1`, so
`0 ≤ 1 - (n/d) ≤ 2`. -/
lemma one_sub_chiK_mem_Icc (n : ℕ) : 1 - (chiK d n : ℝ) ∈ Set.Icc (0 : ℝ) 2 := by
  obtain h_val | h_val | h_val :
      legendreSym d n = 0 ∨ legendreSym d n = 1 ∨ legendreSym d n = -1 :=
    quadraticChar_isQuadratic (ZMod d) ((n : ℤ) : ZMod d) <;>
    norm_num [chiK_eq_legendreSym, h_val]

lemma lambdaClass_nonneg (n : ℕ) : 0 ≤ lambdaClass d q n :=
  mul_nonneg (residueClass_nonneg 1 n) (one_sub_chiK_mem_Icc d n).1

variable {d q} in
/-- For a prime `d` and any `q : ℕ`, the weight `lambdaClass d q n`, which is
`Λ(n) (1 - (n/d))` for `n ≡ 1` mod `q` and `0` otherwise, is at most `2 Λ(n)`, where
`Λ = vonMangoldt`. -/
lemma lambdaClass_le_two_mul_vonMangoldt (n : ℕ) :
    lambdaClass d q n ≤ 2 * vonMangoldt n := by
  obtain ⟨h_chi_nonneg, h_chi_le⟩ := one_sub_chiK_mem_Icc d n
  rw [lambdaClass, mul_comm 2]
  exact mul_le_mul (residueClass_le 1 n) h_chi_le h_chi_nonneg vonMangoldt_nonneg

lemma lambdaClass_le_two_mul (n : ℕ) : lambdaClass d q n ≤ 2 * n :=
  calc
    lambdaClass d q n ≤ 2 * vonMangoldt n := lambdaClass_le_two_mul_vonMangoldt n
    _ ≤ 2 * Real.log n := mul_le_mul_of_nonneg_left vonMangoldt_le_log zero_le_two
    _ ≤ 2 * n := mul_le_mul_of_nonneg_left (Real.log_le_self n.cast_nonneg) zero_le_two

/-- Growth of the partial sums. Let `d` be a prime, `q` any natural number, and
`λ = lambdaClass d q` the weight `Λ(n) (1 - (n/d))` on `n ≡ 1` mod `q` and `0` elsewhere,
with `(·/d)` the Legendre symbol. For every `r : ℕ` and real `v`, the sum `lambdaSum d q r y = y ^
(-r) ∑_{1 ≤ n ≤ y} λ(n) n ^ (r - 1)` at `y = e ^ v` has absolute value at most `2 e ^ v`. -/
lemma abs_lambdaSum_exp_le (r : ℕ) (v : ℝ) : |lambdaSum d q r (rexp v)| ≤ 2 * rexp v := by
  -- There are at most `exp v` terms, each at most `2 * exp v ^ r` since `0 ≤ λ(n) ≤ 2 n`.
  have h_term (n : ℕ) (hn : n ∈ Icc 1 ⌊rexp v⌋₊) :
      |lambdaClass d q n / n * n ^ r| ≤ 2 * rexp v ^ r := by
    have hn_le : (n : ℝ) ≤ rexp v := (le_floor_iff (exp_nonneg v)).1 (mem_Icc.1 hn).2
    have h_div : lambdaClass d q n / n ≤ 2 :=
      div_le_of_le_mul₀ n.cast_nonneg zero_le_two (lambdaClass_le_two_mul d q n)
    rw [abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_of_nonneg (lambdaClass_nonneg d q n)]
    gcongr
  rw [lambdaSum, abs_div, abs_pow, Real.abs_exp, div_le_iff₀ (by positivity), mul_assoc,
    mul_left_comm]
  calc |∑ n ∈ Icc 1 ⌊rexp v⌋₊, lambdaClass d q n / n * n ^ r|
      ≤ ∑ _n ∈ Icc 1 ⌊rexp v⌋₊, 2 * rexp v ^ r :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum h_term)
    _ = ⌊rexp v⌋₊ * (2 * rexp v ^ r) := by simp
    _ ≤ rexp v * (2 * rexp v ^ r) :=
      mul_le_mul_of_nonneg_right (floor_le (exp_nonneg v)) (by positivity)

variable [NeZero q]

/-- The function `G_q = logDerivMean d q` is analytic in `re s ≥ 1`, where no `entireL χ`
vanishes. -/
lemma analyticAt_logDerivMean_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (logDerivMean d q) s := by
  have hlog {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
      AnalyticAt ℂ (logDeriv (entireL χ)) s :=
    (analyticAt_entireL χ s).deriv.div (analyticAt_entireL χ s) (entireL_ne_zero χ hs)
  unfold logDerivMean
  exact ((univ.analyticAt_fun_sum fun χ _ ↦ (hlog (quadTwist χ d)).sub (hlog χ)).sub
    analyticAt_const).div analyticAt_const (Nat.cast_ne_zero.mpr (NeZero.ne (φ q)))

/-- Growth of the remainder: for a prime `d`, `q ≥ 1` and `v ≥ 0`,
`|R_q(e ^ v)| ≤ (|re G_q(1)| + 5) e ^ v`. -/
lemma abs_primeError_exp_le {v : ℝ} (hv : 0 ≤ v) :
    |primeError d q (rexp v)| ≤ (|re (logDerivMean d q 1)| + 5) * rexp v := by
  have h_log : |v / φ q| ≤ rexp v := by
    rw [abs_of_nonneg (by positivity)]
    linarith [div_le_self hv (mod_cast NeZero.one_le : (1 : ℝ) ≤ φ q), add_one_le_exp v]
  set c : ℝ := re (logDerivMean d q 1) with hc
  calc
    |primeError d q (rexp v)|
        ≤ |lambdaSum d q 0 (rexp v)| + |lambdaSum d q 1 (rexp v)| + |v / φ q| + |c| := by
      grw [primeError, Real.log_exp, ← hc, abs_sub, abs_sub, abs_sub]
    _ ≤ 2 * rexp v + 2 * rexp v + rexp v + |c| * rexp v := by
      gcongr
      exacts [abs_lambdaSum_exp_le d q 0 v, abs_lambdaSum_exp_le d q 1 v,
        le_mul_of_one_le_right (abs_nonneg c) (one_le_exp hv)]
    _ = (|c| + 5) * rexp v := by ring

variable {d q}

/- ### The Dirichlet series and the Laplace transform -/

omit [NeZero q] in
/-- Partial summation. For every `r : ℕ` and `re s > 2`, the series `∑ λ(n) n ^ (-s)` is `s + r - 1`
times the Laplace transform at `s - 1` of `v ↦ lambdaSum d q r (e ^ v)`. -/
lemma LSeries_lambdaClass {s : ℂ} (hs : 2 < s.re) (r : ℕ) :
    LSeries (fun n : ℕ ↦ lambdaClass d q n) s =
      (s + r - 1) *
        ∫ v : ℝ in Set.Ioi 0, lambdaSum d q r (rexp v) * Complex.exp ((1 - s) * v) := by
  -- Partial summation for the coefficients `f n = λ(n) n ^ (r - 1)` at `s + r - 1`, followed by
  -- the substitution `t = e ^ v`.
  let f (n : ℕ) : ℂ := lambdaClass d q n / n * n ^ r
  have h_sum : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 + r : ℝ) := by
    refine .of_bound 2 ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := mod_cast hn
    have h_bound := abs_lambdaSum_exp_le d q r (Real.log n)
    rw [Real.exp_log hn_pos] at h_bound
    simpa [f, abs_of_nonneg, lambdaClass_nonneg, lambdaSum, hn, div_le_iff₀, abs_div,
      rpow_add, field] using h_bound
  have h_re : 1 + (r : ℝ) < (s + r - 1).re := by
    linarith [show (s + r - 1).re = s.re + r - 1 by simp]
  have h_subst (v : ℝ) :
      rexp v • ((∑ k ∈ Icc 1 ⌊rexp v⌋₊, f k) * (rexp v : ℂ) ^ (-(s + r - 1 + 1))) =
        lambdaSum d q r (rexp v) * cexp ((1 - s) * v) := by
    simp [f, lambdaSum, field, cpow_add, cpow_neg, sub_mul, Complex.exp_sub, cpow_def _ s,
      Complex.log_exp, mul_comm s, le_of_lt, pi_pos]
  calc
    LSeries (fun n : ℕ ↦ lambdaClass d q n) s = LSeries f (s + r - 1) := by
      refine tsum_congr fun n ↦ ?_
      obtain rfl | hn := eq_or_ne n 0 <;> simp [f, cpow_sub, cpow_add, field, *]
    _ = (s + r - 1) * ∫ t in .Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * t ^ (-(s + r - 1 + 1)) :=
      LSeries_eq_mul_integral' f (by positivity) h_re h_sum
    _ = (s + r - 1) * ∫ v : ℝ in .Ioi 0, lambdaSum d q r (rexp v) * cexp ((1 - s) * v) := by
      simp only [← Real.exp_zero, ← integral_comp_exp_Ioi, h_subst]

/-- Let `d` be an odd prime coprime to `q ≥ 1`, `χ_K = (·/d)` the Legendre symbol, and
`λ = lambdaClass d q` the weight `Λ(n) (1 - χ_K(n))` on `n ≡ 1` mod `q` and `0` elsewhere.
For `re s > 1`, `∑ λ(n) n ^ (-s) = s / (φ(q) (s - 1)) + G_q(s)`. -/
lemma LSeries_lambdaClass_eq_add_logDerivMean (hd : d ≠ 2) (h_cop : q.Coprime d) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ lambdaClass d q n) s =
      s / (φ q * (s - 1)) + logDerivMean d q s := by
  -- Orthogonality of the characters mod `q` expresses `λ` through `ψ Λ - ψ χ_K Λ`.
  let a (ψ : DirichletCharacter ℂ q) : ℕ → ℂ :=
    (fun n : ℕ ↦ ψ n * vonMangoldt n) - fun n : ℕ ↦ quadTwist ψ d n * vonMangoldt n
  have h_orth (n : ℕ) :
      (lambdaClass d q n : ℂ) = ((φ q : ℂ)⁻¹ • ∑ ψ : DirichletCharacter ℂ q, a ψ) n := by
    have h_twist (ψ : DirichletCharacter ℂ q) : quadTwist ψ d n = ψ n * legendreSym d n :=
      mod_cast quadTwist_apply ψ d n
    simp [a, lambdaClass, chiK_eq_legendreSym, residueClass_apply, h_twist, ← sum_mul,
      field]
  -- No twist is principal, so only `ψ = 1` contributes the term `1 / (s - 1)`.
  let D (ψ : DirichletCharacter ℂ q) : ℂ :=
    logDeriv (entireL (quadTwist ψ d)) s - logDeriv (entireL ψ) s
  have h_series (ψ : DirichletCharacter ℂ q) :
      LSeriesHasSum (a ψ) s ((if ψ = 1 then 1 else 0) / (s - 1) + D ψ) := by
    convert (LSeriesHasSum_mul_vonMangoldt ψ hs).sub
      (LSeriesHasSum_mul_vonMangoldt (quadTwist ψ d) hs)
    rw [if_neg (quadTwist_ne_one ψ d hd h_cop)]
    ring
  have h_total : LSeriesHasSum (∑ ψ : DirichletCharacter ℂ q, a ψ) s (1 / (s - 1) + ∑ ψ, D ψ) := by
    simpa [sum_add_distrib, ite_div] using LSeriesHasSum.sum (S := univ) fun ψ _ ↦ h_series ψ
  have hs_sub_ne : s - 1 ≠ 0 := sub_ne_zero.2 (ne_of_apply_ne re hs.ne')
  rw [LSeries_congr (fun _ ↦ h_orth _), (h_total.smul (φ q : ℂ)⁻¹).LSeries_eq, logDerivMean]
  field

/-- For an odd prime `d` coprime to `q ≥ 1` and `re s > 2`, the Laplace transform of
`v ↦ R_q(e ^ v)` at `s - 1` is `(G_q(s) / s - re G_q(1)) / (s - 1)`. -/
lemma integral_primeError (hd : d ≠ 2) (h_cop : q.Coprime d) {s : ℂ} (hs : 2 < s.re) :
    ∫ v : ℝ in Set.Ioi 0, primeError d q (Real.exp v) * Complex.exp ((1 - s) * v) =
      (logDerivMean d q s / s - re (logDerivMean d q 1)) / (s - 1) := by
  -- Transform the four terms of `primeError d q (exp v)`: two sums, `v` and a constant.
  have hs_one : 1 < s.re := by linarith
  let F (r : ℕ) (v : ℝ) : ℂ := lambdaSum d q r (rexp v) * cexp ((1 - s) * v)
  let P (k : ℕ) (v : ℝ) : ℂ := v ^ k * cexp ((1 - s) * v)
  let c : ℂ := re (logDerivMean d q 1)
  have hF_val (r : ℕ) :
      s / (φ q * (s - 1)) + logDerivMean d q s = (s + r - 1) * ∫ v in Set.Ioi 0, F r v :=
    (LSeries_lambdaClass_eq_add_logDerivMean hd h_cop hs_one).symm.trans
      (LSeries_lambdaClass hs r)
  have hF_int (r : ℕ) : IntegrableOn (F r) (Set.Ioi 0) := integrableOn_laplace_of_abs_le
    (by fun_prop [lambdaSum]) (fun v _ ↦ abs_lambdaSum_exp_le d q r v) hs
  have hs_sub_ne : s - 1 ≠ 0 := sub_ne_zero.2 (ne_of_apply_ne re hs_one.ne')
  have hs_ne : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  have hP_val (k : ℕ) : ∫ v in Set.Ioi 0, P k v = k ! / (s - 1) ^ (k + 1) := by
    simpa only [neg_sub] using laplace_pow (s := s - 1) (by simpa using hs_one) k
  have hP_int (k : ℕ) : IntegrableOn (P k) (Set.Ioi 0) :=
    -- The integral of a function that is not integrable is `0`.
    .of_integral_ne_zero (by simp [hP_val, k.factorial_ne_zero, hs_sub_ne])
  have h_split (v : ℝ) : primeError d q (rexp v) * cexp ((1 - s) * v) =
      F 0 v - F 1 v - (φ q : ℂ)⁻¹ * P 1 v - c * P 0 v := by
    simp [F, P, c, primeError, field]
  have h_integral : ∫ v : ℝ in Set.Ioi 0, primeError d q (rexp v) * cexp ((1 - s) * v) =
      (∫ v in Set.Ioi 0, F 0 v) - (∫ v in Set.Ioi 0, F 1 v) -
        (φ q : ℂ)⁻¹ * (∫ v in Set.Ioi 0, P 1 v) - c * ∫ v in Set.Ioi 0, P 0 v := by
    -- `fun_prop` works with `Integrable` for the restricted measure.
    unfold IntegrableOn at hF_int hP_int
    simp (disch := fun_prop) only [h_split, integral_sub, integral_const_mul]
  -- The terms `r = 0` and `r = 1` are the Dirichlet series divided by `s - 1` and by `s`.
  have hF_zero : ∫ v in Set.Ioi 0, F 0 v =
      (s / (φ q * (s - 1)) + logDerivMean d q s) / (s - 1) := by simp [hF_val 0, hs_sub_ne]
  have hF_one : ∫ v in Set.Ioi 0, F 1 v = (s / (φ q * (s - 1)) + logDerivMean d q s) / s := by
    simp [hF_val 1, hs_ne]
  simp [h_integral, hF_zero, hF_one, hP_val, field]

/-- For an odd prime `d` coprime to `q ≥ 1`, the number `G_q(1)` is real, so it equals the constant
`re G_q(1)` subtracted in `primeError d q`. Here `G_q = logDerivMean d q` is
`(∑_ψ (E_{ψ χ_K}' / E_{ψ χ_K} - E_ψ' / E_ψ) - 1) / φ(q)`, summed over the characters `ψ` mod `q`,
where `χ_K = (·/d)` is the Legendre symbol and `E_χ = entireL χ` is `L(s, χ)`, times `s - 1` if `χ`
is principal. -/
lemma ofReal_re_logDerivMean_one (hd : d ≠ 2) (h_cop : q.Coprime d) :
    ((logDerivMean d q 1).re : ℂ) = logDerivMean d q 1 := by
  -- `F s = G_q(s) / s - c_q` is `s - 1` times the transform of a real function, so it is real on
  -- `(2, ∞)`, and then at `1` by analytic continuation.
  let F (s : ℂ) : ℂ := logDerivMean d q s / s - re (logDerivMean d q 1)
  have hF : AnalyticOnNhd ℂ F (ofReal '' Set.Ici 1) := by
    rintro _ ⟨x, hx : 1 ≤ x, rfl⟩
    exact ((analyticAt_logDerivMean_of_one_le_re d q (by simpa)).div analyticAt_id
      (ofReal_ne_zero.2 (by positivity))).sub analyticAt_const
  have h_real (x : ℝ) (hx : 2 < x) : (F x).im = 0 := by
    have h_eq : F x =
        (∫ v : ℝ in .Ioi 0, primeError d q (rexp v) * cexp ((1 - x : ℂ) * v)) * (x - 1) := by
      rw [integral_primeError hd h_cop (by simpa),
        div_mul_cancel₀ _ (mod_cast (by linarith : 0 < x - 1).ne')]
    rw [h_eq]
    norm_cast
  have h_im : Set.EqOn (fun x : ℝ ↦ (F x).im) 0 (.Ici 1) :=
    hF.im_ofReal.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ici
      (z₀ := 3) (by simp) ((lt_mem_nhds (by norm_num)).mono h_real)
  exact Complex.ext (ofReal_re _) (by simpa [F, eq_comm] using h_im Set.self_mem_Ici)

/- ### The poles of the Laplace transform -/

/-- Let `d` be a prime, `q ≥ 1`, `χ_K = (·/d)` the Legendre symbol, `quadTwist ψ d = ψ χ_K`, and let
`E_χ = entireL χ` be `L(s, χ)`, times `s - 1` if `χ` is principal. The function
`G_q = logDerivMean d q`, that is `(∑_ψ (E_{ψ χ_K}' / E_{ψ χ_K} - E_ψ' / E_ψ) - 1) / φ(q)` summed
over the characters `ψ` mod `q`, has at most a simple pole at `ρ`. Its residue is the mean over `ψ`
of `ord_ρ E_{ψ χ_K} - ord_ρ E_ψ`. -/
lemma tendsto_sub_mul_logDerivMean (ρ : ℂ) :
    Tendsto (fun z : ℂ ↦ (z - ρ) * logDerivMean d q z) (𝓝[≠] ρ)
      (𝓝 ((∑ ψ : DirichletCharacter ℂ q, (analyticOrderNatAt (entireL (quadTwist ψ d)) ρ -
        analyticOrderNatAt (entireL ψ) ρ : ℂ)) / φ q)) := by
  have h_term (ψ : DirichletCharacter ℂ q) : Tendsto
      (fun z : ℂ ↦ (z - ρ) * (logDeriv (entireL (quadTwist ψ d)) z - logDeriv (entireL ψ) z))
      (𝓝[≠] ρ) (𝓝 (analyticOrderNatAt (entireL (quadTwist ψ d)) ρ -
        analyticOrderNatAt (entireL ψ) ρ)) := by
    simpa only [mul_sub] using
      (tendsto_sub_mul_logDeriv_entireL_analyticOrderNatAt (quadTwist ψ d) ρ).sub
        (tendsto_sub_mul_logDeriv_entireL_analyticOrderNatAt ψ ρ)
  have h_sub : Tendsto (fun z : ℂ ↦ z - ρ) (𝓝[≠] ρ) (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.2 nhdsWithin_le_nhds
  have h_eq (z : ℂ) : (z - ρ) * logDerivMean d q z =
      (∑ ψ : DirichletCharacter ℂ q, (z - ρ) *
        (logDeriv (entireL (quadTwist ψ d)) z - logDeriv (entireL ψ) z) - (z - ρ)) / φ q := by
    simp [logDerivMean, ← mul_sum, field]
  simpa only [h_eq, sub_zero] using
    ((tendsto_finsetSum univ fun ψ _ ↦ h_term ψ).sub h_sub).div_const (φ q : ℂ)

/-- Let `d` be a prime, `q ≥ 1`, `χ_K = (·/d)` the Legendre symbol, `quadTwist ψ d = ψ χ_K`, and let
`E_χ = entireL χ` be `L(s, χ)`, times `s - 1` if `χ` is principal. At `ρ ≠ 0, 1` and for any
constant `κ`, the function `(G_q(z) / z - κ) / (z - 1)` has at most a simple pole, of residue `∑_ψ
(ord_ρ E_ψ - ord_ρ E_{ψ χ_K}) / (φ(q) ρ (1 - ρ))`. -/
lemma tendsto_logDerivMean_residue (κ : ℂ) {ρ : ℂ} (hρ₀ : ρ ≠ 0) (hρ₁ : ρ ≠ 1) :
    Tendsto (fun z : ℂ ↦ (z - ρ) * ((logDerivMean d q z / z - κ) / (z - 1))) (𝓝[≠] ρ)
      (𝓝 ((∑ ψ : DirichletCharacter ℂ q,
        (analyticOrderNatAt (entireL ψ) ρ - analyticOrderNatAt (entireL (quadTwist ψ d)) ρ : ℂ)) /
        φ q / (ρ * (1 - ρ)))) := by
  -- The pole is that of `G_q`, with residue `m`; it is divided by `z (z - 1)`.
  let m : ℂ := (∑ ψ : DirichletCharacter ℂ q, (analyticOrderNatAt (entireL (quadTwist ψ d)) ρ -
    analyticOrderNatAt (entireL ψ) ρ : ℂ)) / φ q
  have h_id : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] ρ) (𝓝 ρ) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h_lim : Tendsto (fun z : ℂ ↦ ((z - ρ) * logDerivMean d q z / z - (z - ρ) * κ) / (z - 1))
      (𝓝[≠] ρ) (𝓝 ((m / ρ - (ρ - ρ) * κ) / (ρ - 1))) :=
    (((tendsto_sub_mul_logDerivMean ρ).div h_id hρ₀).sub ((h_id.sub_const ρ).mul_const κ)).div
      (h_id.sub_const 1) (sub_ne_zero.2 hρ₁)
  convert h_lim using 2 with z
  · ring
  · simp only [m, sum_sub_distrib]
    field [sub_ne_zero.2 hρ₁, sub_ne_zero.2 hρ₁.symm]

/-- **Poles.** Let `d ≡ 7 mod 8` be a prime coprime to `q ≥ 1`, `χ_K = (·/d)` the character of
`K = ℚ(√-d)`, and `R_q = primeError d q`. The conclusion `IsPolar` says three things. The
function `v ↦ R_q(e ^ v)` is measurable. There is a constant `C` with `|R_q(e ^ v)| ≤ C e ^ v` for
`v ≥ 0`. The transform `∫₀^∞ R_q(e ^ v) e ^ ((1 - s) v) dv` continues from `re s > 2` to a
meromorphic function on `ℂ` with at most simple poles in `re s > 0` and the following residues
there. It has no pole at `1`, where the formula below is a division by zero, of value `0`. The
residue at `s ≠ 1` is `∑_ψ (ord_s E_ψ - ord_s E_{ψ χ_K}) / (φ(q) s (1 - s))`, summed over the
characters `ψ` mod `q`, where `quadTwist ψ d = ψ χ_K` and `E_χ = entireL χ` is `L(s, χ)`, times
`s - 1` if `χ` is principal. -/
lemma isPolar_primeError (hd : d % 8 = 7) (h_cop : q.Coprime d) :
    IsPolar (fun v : ℝ ↦ primeError d q (Real.exp v)) fun s : ℂ ↦
      (∑ ψ : DirichletCharacter ℂ q,
        (analyticOrderNatAt (entireL ψ) s - analyticOrderNatAt (entireL (quadTwist ψ d)) s : ℂ)) /
        φ q / (s * (1 - s)) := by
  -- The continuation is `F s / (s - 1)` with `F s = G_q(s) / s - c_q`, which vanishes at `1`.
  have hd_ne : d ≠ 2 := by lia
  let c : ℝ := re (logDerivMean d q 1)
  let F (s : ℂ) : ℂ := logDerivMean d q s / s - c
  have h_meas : Measurable fun v : ℝ ↦ primeError d q (rexp v) := by
    fun_prop [primeError, lambdaSum]
  have h_mero : Meromorphic fun s : ℂ ↦ F s / (s - 1) := by
    intro z
    have hlog {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
        MeromorphicAt (logDeriv (entireL χ)) z := (analyticAt_entireL χ z).meromorphicAt.logDeriv
    have hmean : MeromorphicAt (logDerivMean d q) z := by
      unfold logDerivMean
      exact ((MeromorphicAt.fun_sum fun χ _ ↦ (hlog (quadTwist χ d)).sub (hlog χ)).sub
        (.const 1 z)).div (.const _ z)
    dsimp only [F]
    fun_prop
  have h_transform (s : ℂ) (hs : 2 < s.re) : F s / (s - 1) =
      ∫ v : ℝ in Set.Ioi 0, primeError d q (rexp v) * cexp ((1 - s) * v) :=
    (integral_primeError hd_ne h_cop hs).symm
  have h_growth (v : ℝ) (hv : 0 ≤ v) : |primeError d q (rexp v)| ≤ (|c| + 5) * rexp v :=
    abs_primeError_exp_le d q hv
  have hF : AnalyticOnNhd ℂ F {z | 1 ≤ z.re} := fun z hz ↦
    ((analyticAt_logDerivMean_of_one_le_re d q hz).div analyticAt_id
      (ne_zero_of_re_pos (zero_lt_one.trans_le hz))).sub analyticAt_const
  have hF_one : F 1 = 0 := by simp [F, c, ofReal_re_logDerivMean_one hd_ne h_cop]
  have hcancel : (fun z ↦ (z - 1) * (F z / (z - 1))) = F := by
    funext z
    obtain rfl | hz := eq_or_ne z 1
    · simp [hF_one]
    · exact mul_div_cancel₀ _ (sub_ne_zero.mpr hz)
  refine ⟨h_meas, |c| + 5, fun s ↦ F s / (s - 1), h_mero, h_growth, h_transform,
    hcancel.symm ▸ hF, fun ρ hρ ↦ ?_⟩
  obtain rfl | hρ₁ := eq_or_ne ρ 1
  · have h_lim : Tendsto F (𝓝[≠] 1) (𝓝 0) := by
      simpa [hF_one] using (hF 1 (by simp)).continuousAt.continuousWithinAt.tendsto
    simp only [sub_self, mul_zero, div_zero]
    exact h_lim.congr' (eventually_nhdsWithin_of_forall fun z hz ↦
      (mul_div_cancel₀ (F z) (sub_ne_zero.2 hz)).symm)
  · exact tendsto_logDerivMean_residue c (ne_zero_of_re_pos hρ) hρ₁

end SelectedPrimeLandau
end

open SelectedPrimeLandau
open scoped Classical

theorem checked : OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1.H1 := by
  intro N d _ _ hd hcop
  obtain ⟨hmeas, C, Φ, _, hgrowth, htransform, hanalytic, _⟩ := isPolar_primeError hd hcop
  exact ⟨hmeas, C, Φ, hgrowth, htransform, hanalytic⟩
end GoldbachCovolumeBankH1R1H1

namespace GoldbachCovolumeBankH1R1H2
/-
Copyright 2026 Anthropic, PBC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Adapted from lsernau/grh-lean, grh-compact, commit 72fead102f663d5c7a407964a13dc0cf9d977207.
Original proof by Levent Alpöge with Claude, shortened by Luke Sernau and colleagues.
Parent reduction by @deepqntm. The Laplace integral helpers follow the verified sibling port.
-/

/-!
# A good point for two Laplace transforms

Analytic continuation past the closed disc of radius 3 centered at 4 bounds the
exponentially weighted moments of each function. The moment of order ⌈t²/9⌉
then gives a point in the window for any coefficient between zero and exp(t).
-/

noncomputable section

namespace LaplaceWindow

open scoped Classical
open Complex Filter MeasureTheory Metric Nat ProbabilityTheory Real Set Topology

def Regular (E : ℝ → ℝ) : Prop :=
  Measurable E ∧ ∃ (C : ℝ) (Φ : ℂ → ℂ),
    (∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) ∧
    (∀ s : ℂ, 2 < s.re → Φ s = ∫ v : ℝ in Ioi 0, E v * Complex.exp ((1 - s) * v)) ∧
    AnalyticOnNhd ℂ (fun s ↦ (s - 1) * Φ s) {s | 1 ≤ s.re}

variable {E : ℝ → ℝ} {s : ℂ}

/-- If `E` is measurable and `|E v| ≤ C e^v` for `v ≥ 0`, the transform
`∫₀^∞ E(v) e^{(1-s)v} dv` converges for `re s > 2`. -/
lemma integrableOn_laplace_of_abs_le {C : ℝ} (hE : Measurable E)
    (hE_growth : ∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) (hs : 2 < s.re) :
    IntegrableOn (fun v : ℝ ↦ E v * Complex.exp ((1 - s) * v)) (Ioi 0) := by
  -- The integrand is bounded by `C * exp ((2 - re s) * v)`, whose exponent is negative.
  refine ((integrableOn_exp_mul_Ioi (sub_neg.2 hs) 0).const_mul C).mono' (by fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_)
  calc
    ‖E v * cexp ((1 - s) * v)‖ = |E v| * ((1 - s.re) * v).exp := by simp [norm_exp]
    _ ≤ C * v.exp * ((1 - s.re) * v).exp := by grw [hE_growth v hv.le]
    _ = C * ((2 - s.re) * v).exp := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf

/-- For `re s > 0`, the Laplace transform of `t ^ k` at `s` is `k! / s ^ (k + 1)`. -/
lemma laplace_pow {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ∫ t : ℝ in Ioi 0, t ^ k * Complex.exp (-s * t) = k ! / s ^ (k + 1) := by
  -- Differentiate `∫₀^∞ exp (z t) dt = -1 / z` (for `re z < 0`) `k` times under the integral sign,
  -- reading the integral as a moment generating function, and put `z = -s`.
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hs_neg : (-s).re < 0 := neg_neg_of_pos hs
  have h_int : (-s).re ∈ interior (integrableExpSet id μ) :=
    interior_maximal (fun a ha ↦ integrableOn_exp_mul_Ioi ha 0) isOpen_Iio hs_neg
  have h_eq : EqOn (complexMGF id μ) (fun z ↦ -z⁻¹) {z | z.re < 0} :=
    fun z hz ↦ (integral_exp_mul_complex_Ioi hz 0).trans (by simp [neg_div])
  rw [show ∫ t : ℝ in Ioi 0, t ^ k * Complex.exp (-s * t) = iteratedDeriv k (complexMGF id μ) (-s)
      from (iteratedDeriv_complexMGF h_int k).symm,
    h_eq.iteratedDeriv_of_isOpen (isOpen_re_lt 0) k hs_neg]
  simp [iteratedDeriv_eq_iterate, zpow_sub₀ (neg_ne_zero.2 (ne_zero_of_re_pos hs)), neg_pow s,
    field, pow_succ]

/-- Removable singularity: if s ↦ (s − a)Ψ(s), with value 0 at a, is analytic on the disc of
radius ε about z, a ≠ z, and a, σ lie in that disc, then the Taylor series of Ψ at z
converges at σ. -/
lemma summable_taylor_of_removable {Ψ ε} {a z : ℂ} σ (D :
  AnalyticOnNhd ℂ (fun z ↦ (z - a) * Ψ z) (ball z ε)) (u : z ≠ a ∧ a ∈ ball z ε ∧ σ ∈ ball z ε) :
  Summable fun k ↦ (k ! : ℂ)⁻¹ • (σ - z) ^ k • iteratedDeriv k Ψ z := (hasSum_taylorSeries_on_ball
  ((differentiableOn_dslope (isOpen_ball.mem_nhds u.2.1)).2 D.differentiableOn) u.2.2
  ).summable.congr (by erw [(eqOn_dslope_sub_smul ..).iteratedDeriv_of_isOpen isOpen_ne · u.1])

/-- Differentiating the Laplace integral k times inserts the factor (-v)^k. -/
lemma iteratedDeriv_laplace {C : ℝ} {Φ : ℂ → ℂ} (hmeas : Measurable E)
    (hgrowth : ∀ v ≥ (0 : ℝ), |E v| ≤ C * v.exp)
    (htransform : ∀ s : ℂ, 2 < s.re →
      Φ s = ∫ v : ℝ in Ioi 0, E v * Complex.exp ((1 - s) * v)) (k : ℕ) :
    ∀ s : ℂ, 2 < s.re →
      let F (v : ℝ) := (-(v : ℂ)) ^ k * E v * Complex.exp ((1 - s) * v)
      IntegrableOn F (Ioi 0) ∧ iteratedDeriv k Φ s = ∫ v in Ioi 0, F v := by
  induction' k with k ih <;> intro s hs
  · simp [integrableOn_laplace_of_abs_le hmeas hgrowth, htransform s hs, hs]
  -- Use the kth moment at 2 + δ to dominate the derivative for Re z > 2 + 2δ.
  obtain ⟨δ, hδ, hδs⟩ := exists_pos_mul_lt (sub_pos.2 hs) 2
  have hright := (isOpen_re_gt _).mem_nhds hs
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    ((isOpen_re_gt _).mem_nhds (lt_tsub_iff_right.1 hδs))
    (.mono hright fun z hz ↦ (ih z hz).1.1) (ih s hs).1 (by fun_prop)
    (.mono (self_mem_ae_restrict (by simp)) fun v hv z hz ↦ ?_)
    ((ih (δ + 2) (by simpa)).1.norm.div_const δ)
    (.of_forall fun v z _ ↦ ((hasDerivAt_mul_const _).cexp.const_mul _).comp_const_sub ..)
  · simpa [iteratedDeriv_succ, pow_succ, ← mul_assoc, mul_right_comm] using! hdiff.imp id
      (fun hd ↦ (hd.congr_of_eventuallyEq (.mono hright fun z hz ↦ (ih z hz).2)).deriv)
  simp [abs_of_pos, le_div_iff₀, mul_assoc, norm_exp, *]
  grw [← hz.out, lt_add_one (v * δ), add_one_le_exp, ← Real.exp_add]
  bound

/-- At every radius just above 3, a single constant bounds all normalized moments. -/
lemma Regular.eventually_moment_le (h : Regular E) :
    ∀ᶠ R in 𝓝[>] 3, ∀ᶠ t in atTop, (∀ v ≥ 0, |E v| ≤ t * v.exp) ∧
      ∀ k : ℕ, let F (v : ℝ) := v ^ k * (-3 * v).exp * E v
        IntegrableOn F (Ioi 0) ∧ |∫ v in Ioi 0, F v| ≤ k ! * t / R ^ k := by
  obtain ⟨hmeas, C, Φ, hgrowth, htransform, hanalytic⟩ := h
  -- Compactness enlarges the entire disc of radius 3 into the open set of analyticity.
  obtain ⟨ε, hε, hdisc⟩ := (isCompact_closedBall (1 + 3) 3).exists_thickening_subset_open
    (isOpen_analyticAt ..) (hanalytic · <| by simpa using (re_le_norm _).trans ·)
  simp [hε] at hdisc
  filter_upwards [Ioo_mem_nhdsGT (by linarith : 3 < ε + 3)] with R ⟨hR, hRε⟩
  have hRpos : 0 < R := by linarith
  have hseries := summable_taylor_of_removable (1 + 3 + R) hdisc (by simp; grind)
  filter_upwards [mem_atTop C, mem_atTop (tsum _)] with t htC htSum
  refine ⟨fun v hv ↦ (hgrowth v hv).trans (by gcongr), fun k ↦ ?_⟩
  obtain ⟨hint, hderiv⟩ := iteratedDeriv_laplace hmeas hgrowth htransform k 4 (by norm_num)
  -- Bound the kth Taylor coefficient by the sum of the absolute values of all coefficients.
  dsimp only
  grw [← htSum, ← hseries.norm.le_tsum k (by bound)]
  norm_num [hderiv, neg_pow (ofReal _), mul_assoc, integrable_const_mul_iff, IntegrableOn,
    mul_comm (ofReal _)] at hint ⊢
  refine ⟨mod_cast hint.re, ?_⟩
  exact_mod_cast (by
    simp [field]
    rw [integral_const_mul, abs_mul, abs_pow, abs_of_pos hRpos]
    simp [mul_comm] : _)

/-- For every sufficiently large t, each coefficient in [0, exp t] has a good point in [t,t²]. -/
lemma Regular.exists_window_sub_mul_le {E F : ℝ → ℝ} (hE : Regular E) (hF : Regular F) :
    ∀ᶠ t in atTop, ∀ X ∈ Icc 0 t.exp,
      ∃ u ∈ Icc t (t ^ 2), E u - X * F u ≤ (-t).exp := by
  obtain ⟨R, hER, hFR, hR₃, hR₄⟩ := (hE.eventually_moment_le.and
    (hF.eventually_moment_le.and (Ioo_mem_nhdsGT (lt_add_one _)))).exists
  simp_rw [IntegrableOn, abs_le, forall_and] at hER hFR
  filter_upwards [hER, hFR, mem_atTop (99 / (R.log - .log 3)), mem_atTop 9]
    with t ⟨hEgrowth, hEint, hEmoment⟩ ⟨hFgrowth, hFint, hFmoment⟩ hthreshold ht X ⟨hX, hXt⟩
  let k := ⌈t ^ 2 / 9⌉₊
  have hRpos := three_pos.trans hR₃
  have hpower (r : ℝ) (hr : 0 < r) :
      ∫ v : ℝ in Ioi 0, v ^ k * (-r * v).exp = k ! / r ^ (k + 1) := by
    exact_mod_cast laplace_pow (s := (r : ℂ)) (by simpa) k
  have hpowerInt r hr := Integrable.of_integral_ne_zero ((hpower r hr).trans_ne (by simp; grind))
  have hcost : t + t * X + 1 ≤ t.exp * t.exp := by nlinarith [t.add_one_le_exp]
  by_contra! hbad
  -- The two positive exponentials cover the tails v < t and v > t² respectively.
  have hnonneg : 0 ≤ ∫ v in Ioi 0, v ^ k *
      ((-R * v).exp * (7 * t).exp + (-1 * v).exp * (2 * t - t ^ 2).exp +
        (-3 * v).exp * (E v - F v * X - (-t).exp)) := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro v (hv : 0 < v)
    apply mul_nonneg (pow_nonneg hv.le k)
    by_cases hwindow : v ∈ Icc t (t ^ 2)
    · have hdiff : 0 ≤ E v - F v * X - (-t).exp := by
        linarith [show (-t).exp < E v - F v * X by simpa [mul_comm] using hbad v hwindow]
      positivity
    grw [← neg_le_iff_add_nonneg, ← hEgrowth.1, hFgrowth.2, (by grind : -t ≤ v),
      (by ring : -_ = (-3 * v).exp * v.exp * (t + t * X + 1)), hcost, ← max_le_add_of_nonneg] <;>
      simp [← Real.exp_add, exp_nonneg, hv.le]
    contrapose! hwindow
    constructor <;> nlinarith
  -- Integrate the two tails explicitly and bound the signed part by the two kth moments.
  simp (disch := first | fun_prop (disch := simp [hRpos]) | simp [*]) [mul_add, mul_sub,
    ← mul_assoc, integral_add, integral_sub, integral_mul_const, hpower, -neg_mul] at hnonneg
  grw [hEmoment.2, ← hFmoment.1, (by ring : _ - _ * X = k ! * (t + t * X) / R ^ k),
    lt_add_one (t + _), hcost, add_sub, sub_pos] at hnonneg
  have hgap : 0 < R.log - Real.log 3 := sub_pos.mpr (Real.log_lt_log (by norm_num) hR₃)
  have ht0 : 0 ≤ t := by linarith
  have hk : t ^ 2 / 9 ≤ (k : ℝ) := Nat.le_ceil _
  have hk' : (k : ℝ) ≤ t ^ 2 / 9 + 1 := by
    linarith [(abs_le.mp (abs_sub_ceil_le (by positivity : 0 ≤ t ^ 2 / 9))).1]
  have hdecay : 11 * t ≤ (k : ℝ) * (R.log - Real.log 3) := by
    have h₁ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hgap).1 hthreshold) ht0
    have h₂ := mul_le_mul_of_nonneg_right hk hgap.le
    nlinarith only [h₁, h₂]
  have hlog : (k : ℝ) * Real.log 3 ≤ (k : ℝ) * 2 :=
    mul_le_mul_of_nonneg_left (by linarith [log_three_lt_d9]) k.cast_nonneg
  have ht_sq := mul_le_mul_of_nonneg_right ht ht0
  -- Each of the three positive terms is at most one third of the negative term in modulus.
  apply hnonneg.not_ge ((add_le_add_three ..).trans_eq (add_thirds _)) <;>
    simp (disch := positivity) [← log_le_log_iff, Real.log_mul, Real.log_div, Real.log_pow] <;>
    nlinarith only [hdecay, hk', hlog, ht_sq, ht, hgap, log_three_lt_d9]

end LaplaceWindow

end

theorem checked : OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1.H2 := by
  intro E F hE hF
  exact LaplaceWindow.Regular.exists_window_sub_mul_le (E := E) (F := F) hE hF
end GoldbachCovolumeBankH1R1H2

namespace GoldbachCovolumeBankH1R1H3R1H1
/-! Independent construction of the dense Behrend set. -/

/-
Copyright 2026 Anthropic, PBC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Reduction credit: @deepqntm.
Adapted from lsernau/grh-lean, grh-compact, commit 72fead102f663d5c7a407964a13dc0cf9d977207.
Based on Levent Alpöge's proof with Claude, shortened by Luke Sernau and colleagues.
-/

open Finset Behrend

/-- Equality of radii forces the intermediate digit vector to be an endpoint. -/
private theorem equal_digits {n i a k : ℕ} {u v w : Fin n → ℕ} (ha : 0 < a)
    (hu : ∑ l, u l ^ 2 = k) (hv : ∑ l, v l ^ 2 = k) (hw : ∑ l, w l ^ 2 = k)
    (rel : (i + a) • v = i • w + a • u) : v = u := by
  have ru : ∑ l, (u l : ℤ) ^ 2 = k := by exact_mod_cast hu
  have rv : ∑ l, (v l : ℤ) ^ 2 = k := by exact_mod_cast hv
  have rw₀ : ∑ l, (w l : ℤ) ^ 2 = k := by exact_mod_cast hw
  have squares (l : Fin n) :
      ((i : ℤ) + a) * (a * ((u l : ℤ) - v l) ^ 2 + i * (v l : ℤ) ^ 2) =
        i * (i * (w l : ℤ) ^ 2 + a * (u l : ℤ) ^ 2) := by
    have hnat : (i + a) * v l = i * w l + a * u l := congrFun rel l
    have hz : ((i : ℤ) + a) * v l = i * w l + a * u l := by exact_mod_cast hnat
    linear_combination (((i : ℤ) + a) * v l - a * u l + i * w l) * hz
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun l _ ↦ squares l)
  simp only [mul_add, ← Finset.mul_sum, Finset.sum_add_distrib, ru, rv, rw₀] at hsum
  have hzero : ∑ l, ((u l : ℤ) - v l) ^ 2 = 0 := by
    have hprod : ((i : ℤ) + a) * a * (∑ l, ((u l : ℤ) - v l) ^ 2) = 0 := by
      linear_combination hsum
    exact (mul_eq_zero.mp hprod).resolve_left (by positivity)
  funext l
  have hl := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg ((u j : ℤ) - v j))).mp hzero l
    (Finset.mem_univ l)
  exact_mod_cast (show (v l : ℤ) = u l by nlinarith)

theorem checked : OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1_H3_R1.H1 := by
  classical
  intro G H _ _ φ c g n M L hL h
  obtain ⟨k, hk⟩ := exists_large_sphere n M
  have := pow_injOn_Iio_orderOf.comp map_injOn fun _ k ↦ h.trans' (finFunctionFinEquiv (⟨_, k ·⟩)).2
  use image (c * g ^ map (L * M) ·) (sphere n M k)
  rw [card_image_iff.2 fun _ a _ b _ ↦ this.mono (fun v k ↦ show ∀ i, _ from fun i ↦ ?_)
    a b ?_] <;> simp_all
    [← map_pow, sphere, Behrend.box, -map_apply, ↓forall_mem_image] <;> try nlinarith [k.1 i]
  intro i j _ o _ u hu _ v hv _ w hw _ H
  obtain ⟨a, ha, rfl⟩ := lt_iff_exists_add.1 o
  have e := @this ((i + a) • v) (by simp; nlinarith [hv ·]) (i • w + a • u)
    (by simp; nlinarith [hu ·, hw ‹_›]) (by simpa [pow_add, pow_mul', ↓div_pow,
    div_eq_iff_eq_mul, ← mul_assoc, -map_apply, -nsmul_eq_mul] using H)
  have hvu := equal_digits ha ‹∑ l, u l ^ 2 = k› ‹∑ l, v l ^ 2 = k› ‹∑ l, w l ^ 2 = k› e
  simp [hvu]
end GoldbachCovolumeBankH1R1H3R1H1

namespace GoldbachCovolumeBankH1R1H3R1H2
namespace OMA.Batch3ERH

open Filter Real

lemma sq_form (c' j : ℕ) :
    ∃ u : ℕ, Odd u ∧ (1 + 4 * c') ^ (2 ^ j) = 1 + 2 ^ j * (4 * c') * u := by
  induction j with
  | zero => exact ⟨1, odd_one, by simp⟩
  | succ j ih =>
    obtain ⟨u, hu, h⟩ := ih
    refine ⟨u + 2 * (2 ^ j * c' * u ^ 2), hu.add_even (even_two_mul _), ?_⟩
    rw [pow_succ, pow_mul, h]
    ring

lemma unit_exists (c s : ℕ) (hc4 : 4 ∣ c) (hc0 : 0 < c) (p : 2 ^ (s + 1) ∣ c * 2 ^ s) :
    ∃ g : (ZMod (c * 2 ^ s))ˣ, ZMod.unitsMap (dvd_mul_right c (2 ^ s)) g = 1 ∧
      2 ^ (s + 1) ≤ orderOf (ZMod.unitsMap p g) * c := by
  obtain ⟨c', rfl⟩ := hc4
  have hodd : Nat.Coprime (1 + 4 * c') 2 :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega))
  have hcop : Nat.Coprime (1 + 4 * c') (4 * c' * 2 ^ s) :=
    Nat.Coprime.mul_right (Nat.coprime_add_self_left.2 (Nat.coprime_one_left _))
      (hodd.pow_right s)
  refine ⟨ZMod.unitOfCoprime (1 + 4 * c') hcop, ?_, ?_⟩
  · ext
    have hc := map_natCast (ZMod.castHom (dvd_mul_right (4 * c') (2 ^ s)) (ZMod (4 * c')))
      (1 + 4 * c')
    have h1 : ((1 + 4 * c' : ℕ) : ZMod (4 * c')) = 1 := by
      rw [Nat.cast_add, ZMod.natCast_self, add_zero, Nat.cast_one]
    rw [h1] at hc
    simpa [ZMod.unitsMap_def] using hc
  · set h := ZMod.unitsMap p (ZMod.unitOfCoprime (1 + 4 * c') hcop) with hh
    have hval : (h : ZMod (2 ^ (s + 1))) = ((1 + 4 * c' : ℕ) : ZMod (2 ^ (s + 1))) := by
      have hc := map_natCast (ZMod.castHom p (ZMod (2 ^ (s + 1)))) (1 + 4 * c')
      simpa [hh, ZMod.unitsMap_def] using hc
    have hdvd : orderOf h ∣ 2 ^ s := by
      have h0 := orderOf_dvd_card (x := h)
      rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ Nat.prime_two] at h0
      simpa using h0
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
    obtain ⟨u, hu, hpow⟩ := sq_form c' j
    have h1 : h ^ (2 ^ j) = 1 := hj ▸ pow_orderOf_eq_one h
    have h2 : (((1 + 4 * c') ^ (2 ^ j) : ℕ) : ZMod (2 ^ (s + 1))) = ((1 : ℕ) : ZMod (2 ^ (s + 1))) := by
      rw [Nat.cast_pow, ← hval, ← Units.val_pow_eq_pow_val, h1]
      simp
    rw [ZMod.natCast_eq_natCast_iff, hpow] at h2
    have h3 : 2 ^ (s + 1) ∣ 2 ^ j * (4 * c') * u := by
      have := (Nat.modEq_iff_dvd' (by omega)).1 h2.symm
      simpa using this
    have hcu : Nat.Coprime (2 ^ (s + 1)) u :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hu.not_two_dvd_nat)
    have h4 : 2 ^ (s + 1) ∣ 2 ^ j * (4 * c') := hcu.dvd_of_dvd_mul_right h3
    have := Nat.le_of_dvd (Nat.mul_pos (pow_pos two_pos j) hc0) h4
    rw [hj]
    exact this

lemma poly_le_two_pow (c m : ℕ) : ∃ T : ℕ, ∀ t ≥ T, c * (t + 1) ^ m ≤ 2 ^ t := by
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt (m + 1) (r := (2 : ℝ)) one_lt_two
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max T0 (c * 2 ^ m + 1), fun t ht => ?_⟩
  have ht0 : T0 ≤ t := le_trans (le_max_left _ _) ht
  have ht1 : c * 2 ^ m + 1 ≤ t := le_trans (le_max_right _ _) ht
  have h := hT0 t ht0
  have h2pos : (0 : ℝ) < 2 ^ t := by positivity
  rw [div_lt_one h2pos] at h
  have hnat : t ^ (m + 1) < 2 ^ t := by exact_mod_cast h
  have hle : (t + 1) ^ m ≤ (2 * t) ^ m := Nat.pow_le_pow_left (by omega) m
  calc c * (t + 1) ^ m ≤ c * (2 * t) ^ m := Nat.mul_le_mul_left c hle
    _ = c * 2 ^ m * t ^ m := by rw [mul_pow]; ring
    _ ≤ t * t ^ m := Nat.mul_le_mul_right _ (by omega)
    _ = t ^ (m + 1) := by ring
    _ ≤ 2 ^ t := hnat.le

lemma cube_le_exp (z : ℝ) (hz : 0 ≤ z) : z ^ 3 / 27 ≤ exp z := by
  have h := Real.add_one_le_exp (z / 3)
  have h3 : exp z = exp (z / 3) ^ 3 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [h3]
  calc z ^ 3 / 27 = (z / 3) ^ 3 := by ring
    _ ≤ exp (z / 3) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3

end OMA.Batch3ERH

open Filter Real in
theorem checked : OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1_H3_R1.H2 := by
  intro M _ hM ε hε6 hε1
  have hε : 0 < ε := by linarith
  have hM0 : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  obtain ⟨q, hq⟩ := exists_nat_gt (1 / ε)
  have hq0 : (0 : ℝ) < q := lt_trans (by positivity) hq
  have hqε : 1 < ε * q := by
    rw [div_lt_iff₀ hε] at hq
    linarith
  have hqn : 0 < q := by exact_mod_cast hq0
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = 8 * q := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = 22 * r := ⟨_, rfl⟩
  have hr0 : 0 < r := by omega
  have hd0 : 0 < d := by omega
  obtain ⟨T, hT⟩ := OMA.Batch3ERH.poly_le_two_pow
    ((324 * (22 * r)) ^ (d + 2) * M * (243 * (22 * r)) * (d + 2)) (d + 2 + 1)
  have h6 : (1e6 : ℝ) = 1000000 := by norm_num
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop
    (1000000000000 * (18 / ε) ^ 3 + 2000000 / ε + 2 * ((r : ℝ) * (T + d) + 2) + 2),
    eventually_gt_atTop (1 : ℝ)] with x hy hx1
  have hx0 : 0 < x := by linarith
  obtain ⟨y, hydef⟩ : ∃ y : ℝ, y = log x := ⟨_, rfl⟩
  rw [← hydef] at hy
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  have hpos1 : (0 : ℝ) ≤ 1000000000000 * (18 / ε) ^ 3 := by positivity
  have hpos2 : (0 : ℝ) ≤ 2000000 / ε := by positivity
  have hpos3 : (0 : ℝ) ≤ 2 * ((r : ℝ) * (T + d) + 2) := by positivity
  have hy1 : 1000000000000 * (18 / ε) ^ 3 ≤ y := by linarith
  have hy2 : 2000000 / ε ≤ y := by linarith
  have hy3 : 2 * ((r : ℝ) * (T + d) + 2) ≤ y := by linarith
  have hy4 : 2 ≤ y := by linarith
  have hB : x ^ ε = exp (y * ε) := by rw [Real.rpow_def_of_pos hx0, hydef]
  have hv : x ^ (ε / 6) = exp (y * (ε / 6)) := by rw [Real.rpow_def_of_pos hx0, hydef]
  have hsq : √x = exp (y / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0, hydef]
    congr 1
    ring
  -- the first four conjuncts
  have c1 : (1e6 * log x) ^ 2 ≤ x ^ (ε / 6) := by
    rw [hv, h6, ← hydef]
    have hc := OMA.Batch3ERH.cube_le_exp (y * (ε / 6)) (by positivity)
    have hk : 1000000000000 ≤ y * (ε / 18) ^ 3 := by
      have h := mul_le_mul_of_nonneg_right hy1 (by positivity : (0 : ℝ) ≤ (ε / 18) ^ 3)
      have e : (1000000000000 : ℝ) * (18 / ε) ^ 3 * (ε / 18) ^ 3 = 1000000000000 := by
        field_simp
      linarith
    have h2 := mul_le_mul_of_nonneg_right hk (sq_nonneg y)
    have e2 : (y * (ε / 6)) ^ 3 / 27 = y * (ε / 18) ^ 3 * y ^ 2 := by ring
    have e3 : (1000000 * y) ^ 2 = 1000000000000 * y ^ 2 := by ring
    linarith
  have c2 : 100 * log (x ^ ε) ≤ log x := by
    rw [Real.log_rpow hx0, ← hydef]
    have := mul_le_mul_of_nonneg_right hε1.le (by linarith : (0 : ℝ) ≤ y)
    linarith
  have c3 : 1e6 * x ^ (ε / 6) ≤ x ^ ε := by
    have hsplit : x ^ ε = x ^ (ε / 6) * x ^ (5 * ε / 6) := by
      rw [← Real.rpow_add hx0]
      congr 1
      ring
    have hbig : (1e6 : ℝ) ≤ x ^ (5 * ε / 6) := by
      rw [Real.rpow_def_of_pos hx0, ← hydef, h6]
      have h1 := Real.add_one_le_exp (y * (5 * ε / 6))
      have h2 := mul_le_mul_of_nonneg_right hy2 (by positivity : (0 : ℝ) ≤ 5 * ε / 6)
      have e : (2000000 : ℝ) / ε * (5 * ε / 6) = 5000000 / 3 := by field_simp; ring
      linarith
    rw [hsplit, mul_comm]
    exact mul_le_mul_of_nonneg_left hbig (Real.rpow_nonneg hx0.le _)
  have c4 : 6 * log (x ^ (ε / 6)) ≤ log (x ^ ε) := by
    rw [Real.log_rpow hx0, Real.log_rpow hx0]
    linarith
  -- the exponent E
  obtain ⟨E, hEdef⟩ : ∃ E : ℕ, E = ⌈y / (2 * log 2)⌉₊ := ⟨_, rfl⟩
  have hlogpos : 0 < log 2 := by linarith
  have hEge : y / (2 * log 2) ≤ E := by rw [hEdef]; exact Nat.le_ceil _
  have hElt : (E : ℝ) < y / (2 * log 2) + 1 := by
    rw [hEdef]; exact Nat.ceil_lt_add_one (by positivity)
  have hE1 : y / 2 ≤ E * log 2 := by
    rw [div_le_iff₀ (by positivity)] at hEge
    linarith
  have hE2 : E * log 2 < y / 2 + log 2 := by
    have h := mul_lt_mul_of_pos_right hElt hlogpos
    have e1 : (y / (2 * log 2) + 1) * log 2 = y / 2 + log 2 := by field_simp
    linarith
  have h2E : ((2 ^ E : ℕ) : ℝ) = exp (E * log 2) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log two_pos, Real.rpow_natCast]
    push_cast
    rfl
  have hmem : ((2 ^ E : ℕ) : ℝ) ∈ Set.Icc (√x) (2 * √x) := by
    rw [h2E, hsq]
    constructor
    · exact Real.exp_le_exp.mpr hE1
    · have e : 2 * exp (y / 2) = exp (y / 2 + log 2) := by
        rw [Real.exp_add, Real.exp_log two_pos]; ring
      rw [e]
      exact Real.exp_le_exp.mpr hE2.le
  have hEnn : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have hEbig : (r : ℝ) * (T + d) + 2 ≤ E := by
    have h := mul_le_mul_of_nonneg_left hl2b.le hEnn
    have : y / 2 ≤ E := by linarith
    linarith
  have hEbigN : r * (T + d) + 2 ≤ E := by exact_mod_cast hEbig
  have hs32 : ((E * 22 : ℕ) : ℝ) ≤ 32 * log x := by
    rw [← hydef]
    push_cast
    have h073 : y / (2 * log 2) ≤ 73 / 100 * y := by
      rw [div_le_iff₀ (by positivity)]
      have h := mul_le_mul_of_nonneg_left hl2a.le (by linarith : (0 : ℝ) ≤ y)
      linarith
    linarith
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = E / r := ⟨_, rfl⟩
  have htl : r * t ≤ E := by rw [ht]; exact Nat.mul_div_le E r
  have htu : E < r * t + r := by
    have h := Nat.lt_mul_div_succ E hr0
    rw [mul_add, mul_one, ← ht] at h
    exact h
  have htT : T + d ≤ t := by
    rw [ht, Nat.le_div_iff_mul_le hr0, mul_comm]
    linarith
  have ht_le_E : t ≤ E := le_trans (Nat.le_mul_of_pos_left t hr0) htl
  -- lower bound for B
  have hBlow : ((2 ^ (8 * t) : ℕ) : ℝ) ≤ x ^ ε := by
    rw [hB]
    have e : ((2 ^ (8 * t) : ℕ) : ℝ) = exp (((8 * t : ℕ) : ℝ) * log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log two_pos]
      push_cast
      rfl
    rw [e]
    apply Real.exp_le_exp.mpr
    have hrt : (8 : ℝ) * t * q ≤ E := by
      have h : 8 * t * q ≤ E := by
        rw [hr] at htl
        calc 8 * t * q = 8 * q * t := by ring
          _ ≤ E := htl
      exact_mod_cast h
    have hE2' : (2 : ℝ) ≤ E := by
      have : (0 : ℝ) ≤ (r : ℝ) * (T + d) := by positivity
      linarith
    have h1 : E * log 2 ≤ y := by linarith
    have ht0 : (0 : ℝ) ≤ 8 * t * log 2 := by positivity
    have h2 := mul_le_mul_of_nonneg_left hqε.le ht0
    have h3 := mul_le_mul_of_nonneg_right hrt (by positivity : (0 : ℝ) ≤ ε * log 2)
    have h4 := mul_le_mul_of_nonneg_right h1 hε.le
    push_cast
    linarith
  -- the sizes
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = E * 22 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 3 ^ (Nat.log 3 s + 5) := ⟨_, rfl⟩
  have hs0 : s ≠ 0 := by omega
  have hA1 : A ≤ 243 * s := by
    rw [hA, pow_add]
    have := Nat.pow_log_le_self 3 hs0
    omega
  have hA0 : 0 < A := by rw [hA]; positivity
  have h4 : 4 ∣ M * A := Dvd.dvd.mul_right (dvd_trans (by norm_num) hM) A
  have hc0 : 0 < M * A := Nat.mul_pos hM0 hA0
  have p : 2 ^ (s + 1) ∣ M * A * 2 ^ s := by
    rw [pow_succ, mul_comm (2 ^ s) 2]
    exact mul_dvd_mul (dvd_trans (by norm_num) h4) dvd_rfl
  obtain ⟨g, hg1, hgo⟩ := OMA.Batch3ERH.unit_exists (M * A) s h4 hc0 p
  -- the parameters
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = 22 * E - 7 * t := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = a / d := ⟨_, rfl⟩
  have ha_eq : a + 7 * t = 22 * E := by omega
  have hwd : w * d ≤ a := by rw [hw]; exact Nat.div_mul_le_self a d
  have hwd2 : a < d * (w + 1) := by rw [hw]; exact Nat.lt_mul_div_succ a hd0
  have hwt : w ≤ t := by
    have h1 : d * w < d * (t + 1) := by
      have e : d * (t + 1) = 22 * (r * t + r) := by rw [hd]; ring
      rw [e, mul_comm]
      omega
    have := Nat.lt_of_mul_lt_mul_left h1
    omega
  have hI : t + s ≤ 8 * t + (w + 1) * d := by
    rw [hs, mul_comm (w + 1) d]
    omega
  have hII : t + (w + 1) * (d + 2) ≤ s + 1 := by
    have e : (w + 1) * (d + 2) = w * d + 2 * w + d + 2 := by ring
    rw [hs, e]
    omega
  have hJ := hT t (by omega)
  have hjunk : (324 * s) ^ (d + 2) * M * (243 * s) * (d + 2) ≤ 2 ^ t := by
    refine le_trans ?_ hJ
    have e : r * (t + 1) = r * t + r := by ring
    have h1 : 324 * s ≤ 324 * (22 * r) * (t + 1) := by
      rw [hs, mul_assoc, mul_assoc, e]
      omega
    have h2 : 243 * s ≤ 243 * (22 * r) * (t + 1) := by
      rw [hs, mul_assoc, mul_assoc, e]
      omega
    calc (324 * s) ^ (d + 2) * M * (243 * s) * (d + 2)
        ≤ (324 * (22 * r) * (t + 1)) ^ (d + 2) * M * (243 * (22 * r) * (t + 1)) * (d + 2) := by
          gcongr
      _ = (324 * (22 * r)) ^ (d + 2) * M * (243 * (22 * r)) * (d + 2) * (t + 1) ^ (d + 2 + 1) := by
          rw [mul_pow, pow_succ (t + 1)]
          ring
  have hR1 : (324 * s * 2 ^ (w + 1)) ^ (d + 2) ≤ orderOf (ZMod.unitsMap p g) := by
    have hjunk1 : (324 * s) ^ (d + 2) * (M * A) ≤ 2 ^ t := by
      refine le_trans ?_ hjunk
      calc (324 * s) ^ (d + 2) * (M * A) = (324 * s) ^ (d + 2) * M * A * 1 := by ring
        _ ≤ (324 * s) ^ (d + 2) * M * (243 * s) * (d + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hA1) (by omega)
    have h : (324 * s * 2 ^ (w + 1)) ^ (d + 2) * (M * A) ≤
        orderOf (ZMod.unitsMap p g) * (M * A) := by
      calc (324 * s * 2 ^ (w + 1)) ^ (d + 2) * (M * A)
          = (324 * s) ^ (d + 2) * (M * A) * 2 ^ ((w + 1) * (d + 2)) := by
            rw [mul_pow, ← pow_mul]; ring
        _ ≤ 2 ^ t * 2 ^ ((w + 1) * (d + 2)) := Nat.mul_le_mul_right _ hjunk1
        _ = 2 ^ (t + (w + 1) * (d + 2)) := (pow_add 2 t _).symm
        _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right two_pos hII
        _ ≤ _ := hgo
    exact Nat.le_of_mul_le_mul_right h hc0
  have hR2 : (d + 2) * A * 2 ^ s ≤ 2 ^ (8 * t) * (2 ^ (w + 1)) ^ d := by
    have hjunk2 : (d + 2) * A ≤ 2 ^ t := by
      refine le_trans ?_ hjunk
      have h1 : 1 ≤ (324 * s) ^ (d + 2) * M :=
        Nat.mul_pos (pow_pos (by omega) _) hM0
      calc (d + 2) * A = 1 * A * (d + 2) := by ring
        _ ≤ (324 * s) ^ (d + 2) * M * (243 * s) * (d + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 hA1)
    calc (d + 2) * A * 2 ^ s ≤ 2 ^ t * 2 ^ s := Nat.mul_le_mul_right _ hjunk2
      _ = 2 ^ (t + s) := (pow_add 2 t s).symm
      _ ≤ 2 ^ (8 * t + (w + 1) * d) := Nat.pow_le_pow_right two_pos hI
      _ = 2 ^ (8 * t) * (2 ^ (w + 1)) ^ d := by rw [pow_add, pow_mul 2 (w + 1) d]
  set K : ℝ := ((2 ^ (w + 1) : ℕ) : ℝ) with hKdef
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hR2r : (((d + 2) * A * 2 ^ s : ℕ) : ℝ) ≤ ((2 ^ (8 * t) : ℕ) : ℝ) * K ^ d := by
    rw [hKdef, ← Nat.cast_pow, ← Nat.cast_mul]
    exact_mod_cast hR2
  have e1 : (((d + 2) * A * 2 ^ s : ℕ) : ℝ) = ((d + 2 : ℕ) : ℝ) * ((A * 2 ^ s : ℕ) : ℝ) := by
    push_cast; ring
  rw [e1] at hR2r
  have c7 : ((A * 2 ^ s : ℕ) : ℝ) / x ^ ε ≤ K ^ (d + 2) / (((d + 2 : ℕ) : ℝ) * K ^ 2) := by
    have hBpos : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 ε
    have hKpos : 0 < K := by rw [hKdef]; positivity
    rw [div_le_div_iff₀ hBpos (by positivity), pow_add]
    have h1 := mul_le_mul_of_nonneg_right hR2r (pow_nonneg hK 2)
    have h2 := mul_le_mul_of_nonneg_right hBlow (mul_nonneg (pow_nonneg hK d) (pow_nonneg hK 2))
    linarith
  obtain ⟨e, rfl⟩ : ∃ e, E = e + 1 := ⟨E - 1, by omega⟩
  subst hs
  subst hA
  exact ⟨c1, c2, c3, c4, e, hmem, hs32, p, g, d + 2, 2 ^ (w + 1), hg1, hR1, c7⟩
end GoldbachCovolumeBankH1R1H3R1H2

namespace GoldbachCovolumeBankH1R1H3R1H3R1H2
/-!
# The crude remainder bound

Every ask is a sum of at most `a` nonnegative terms `Λ(n) (1 - χ(n)) (a/n - w)⁺ ≤ 2 log a · a/n`,
so it lies in `[0, 2 a log a (1 + log a)]` by the harmonic bound. The mean ask is `a` times
`log a`, the constant `κ`, and the mean of `log w` over at most `Q = M q` places, each at most
`3 x`. With at most `M q` tops, `m ≤ 2 x`, `q ≤ 7776 x³³`, `a ≤ b²` and `log a ≤ 2 x`, the
remainder times `m` is at most `15552 M (14 + |κ| + 3 M) x³⁶ b² ≤ b² x⁹⁸` for large `x`.
-/

open ArithmeticFunction.vonMangoldt DirichletCharacter Filter Finset Real
open scoped Classical

namespace CrudeRemainderERH

theorem ask_bounds {a : ℕ} (ha : 1 ≤ a) (g c w : ℕ → ℝ) (hg0 : ∀ n, 0 ≤ g n)
    (hg : ∀ n ∈ Icc 1 a, g n ≤ log a) (hc0 : ∀ n, 0 ≤ c n) (hc : ∀ n, c n ≤ 2)
    (hw : ∀ n, 0 ≤ w n) :
    0 ≤ ∑ n ∈ Icc 1 a, g n * c n * ((a : ℝ) / n - w n)⁺ ∧
      ∑ n ∈ Icc 1 a, g n * c n * ((a : ℝ) / n - w n)⁺ ≤ 2 * a * log a * (1 + log a) := by
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hlog0 : 0 ≤ log (a : ℝ) := Real.log_nonneg ha1
  refine ⟨sum_nonneg fun n _ => mul_nonneg (mul_nonneg (hg0 n) (hc0 n)) (posPart_nonneg _), ?_⟩
  calc ∑ n ∈ Icc 1 a, g n * c n * ((a : ℝ) / n - w n)⁺
      ≤ ∑ n ∈ Icc 1 a, 2 * a * log a * (n : ℝ)⁻¹ := by
        apply sum_le_sum
        intro n hn
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
        have hpos : ((a : ℝ) / n - w n)⁺ ≤ a / n := by
          rw [posPart_def]
          exact sup_le (by linarith [hw n]) (by positivity)
        calc g n * c n * ((a : ℝ) / n - w n)⁺ ≤ log a * 2 * (a / n) :=
              mul_le_mul (mul_le_mul (hg n hn) (hc n) (hc0 n) hlog0) hpos (posPart_nonneg _)
                (by positivity)
          _ = 2 * a * log a * (n : ℝ)⁻¹ := by ring
    _ = 2 * a * log a * ∑ n ∈ Icc 1 a, (n : ℝ)⁻¹ := by rw [mul_sum]
    _ ≤ 2 * a * log a * (1 + log a) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h := harmonic_le_one_add_log a
        rw [harmonic_eq_sum_Icc] at h
        push_cast at h
        exact h

theorem two_pow_le {x : ℝ} {s : ℕ} (hx : 0 < x) (hs : (s : ℝ) ≤ 32 * log x) :
    (2 : ℝ) ^ s ≤ x ^ 32 := by
  have h2e : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ s ≤ (exp 1) ^ s := pow_le_pow_left₀ (by norm_num) h2e s
    _ = exp (s : ℝ) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ exp (32 * log x) := Real.exp_le_exp.mpr hs
    _ = x ^ 32 := by
        rw [show (32 : ℝ) * log x = ((32 : ℕ) : ℝ) * log x by norm_num, Real.exp_nat_mul,
          Real.exp_log hx]

theorem three_pow_le (s : ℕ) (hs : s ≠ 0) : 3 ^ (Nat.log 3 s + 5) ≤ 243 * s := by
  rw [pow_add]
  have := Nat.pow_log_le_self 3 hs
  norm_num
  omega

theorem per_top_poly {x K M : ℝ} (hx : 1 ≤ x) (hK : 0 ≤ K) (hM : 0 ≤ M) :
    2 * (2 * x) * (1 + 2 * x) + (2 * x + K + 3 * M * x) ≤ x ^ 2 * (14 + K + 3 * M) := by
  have h1 : 0 ≤ x ^ 2 - 1 := by nlinarith
  have h2 : 0 ≤ x ^ 2 - x := by nlinarith
  nlinarith [mul_nonneg hK h1, mul_nonneg hM h2]

theorem ask_poly {a L x : ℝ} (ha : 0 ≤ a) (hL0 : 0 ≤ L) (hL : L ≤ 2 * x) :
    2 * a * L * (1 + L) ≤ a * (2 * (2 * x) * (1 + 2 * x)) := by
  have h := mul_le_mul hL (by linarith : 1 + L ≤ 1 + 2 * x) (by linarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h ha]

end CrudeRemainderERH

open CrudeRemainderERH in
theorem checked : OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro M d _ _ ε hε hsmall
  filter_upwards [eventually_ge_atTop (max 1 (15552 * (M : ℝ) * (14 + |(logDeriv
    (DirichletCharacter.LFunction ((quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ))) 1).re -
      eulerMascheroniConstant - 1| + 3 * (M : ℝ))))] with x hx
  intro e m s A q B b hm hs T u hu hub a hba hab χ κ Q tops place W ask avg rem
  have hx' : max 1 (15552 * (M : ℝ) * (14 + |κ| + 3 * (M : ℝ))) ≤ x := hx
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx'
  have hxC : 15552 * (M : ℝ) * (14 + |κ| + 3 * (M : ℝ)) ≤ x := (le_max_right _ _).trans hx'
  clear hx hx'
  have hx0 : 0 < x := by linarith
  have hlogx0 : 0 ≤ log x := Real.log_nonneg hx1
  have hlogx : log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have hBdef : B = x ^ ε := rfl
  have hbdef : b = exp B := rfl
  have hB1 : 1 ≤ B := by rw [hBdef]; exact Real.one_le_rpow hx1 hε.le
  have hBx : B ≤ x := by
    rw [hBdef]
    calc x ^ ε ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x := Real.rpow_one x
  have hb1 : 1 ≤ b := by rw [hbdef]; exact Real.one_le_exp (by linarith)
  have hb0 : 0 < b := by linarith
  have ha1 : (1 : ℝ) ≤ a := hb1.trans hba
  have ha0 : (0 : ℝ) < a := by linarith
  have ha1n : 1 ≤ a := by exact_mod_cast ha1
  have hloga0 : 0 ≤ log (a : ℝ) := Real.log_nonneg ha1
  have hloga : log (a : ℝ) ≤ 2 * x := by
    have h := Real.log_le_log ha0 hab
    rw [Real.log_pow, hbdef, Real.log_exp] at h
    push_cast at h
    linarith
  have hu0 : 0 ≤ u := by linarith
  have hux : u ≤ x := by linarith
  have hW : ∀ σ, W σ = (a : ℝ) / (if σ ∈ T then x else exp u) := fun σ => rfl
  have hW0 : ∀ σ, 0 ≤ W σ := by
    intro σ
    rw [hW]
    split_ifs <;> positivity
  have hlogW : ∀ σ, |log (W σ)| ≤ 3 * x := by
    intro σ
    rw [hW]
    split_ifs
    · rw [Real.log_div ha0.ne' hx0.ne', abs_le]
      constructor <;> linarith
    · rw [Real.log_div ha0.ne' (exp_pos u).ne', Real.log_exp, abs_le]
      constructor <;> linarith
  have hχ : ∀ n : ℕ, 0 ≤ 1 - (χ n : ℝ) ∧ 1 - (χ n : ℝ) ≤ 2 := by
    intro n
    rcases quadraticChar_isQuadratic (ZMod d) (n : ZMod d) with h | h | h <;>
      · change quadraticChar (ZMod d) (n : ZMod d) = _ at h
        simp only [χ, h]
        norm_num
  have hask : ∀ τ, 0 ≤ ask τ ∧ ask τ ≤ 2 * a * log a * (1 + log a) := fun τ =>
    ask_bounds ha1n (residueClass (1 : ZMod 1)) (fun n => 1 - (χ n : ℝ))
      (fun n => W (place n * τ)) (residueClass_nonneg 1)
      (fun n hn => by
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
        have hna : (n : ℝ) ≤ a := by exact_mod_cast (mem_Icc.mp hn).2
        calc residueClass (1 : ZMod 1) n ≤ Λ n := residueClass_le 1 n
          _ ≤ log n := ArithmeticFunction.vonMangoldt_le_log
          _ ≤ log a := Real.log_le_log (by linarith) hna)
      (fun n => (hχ n).1) (fun n => (hχ n).2) (fun n => hW0 _)
  have hqpos : 0 < q := by positivity
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hQ : (Q : ℝ) = M * q := by
    change ((M * A * 2 ^ s : ℕ) : ℝ) = M * ((A * 2 ^ s : ℕ) : ℝ)
    push_cast
    ring
  have hcard : (Fintype.card (ZMod Q)ˣ : ℝ) ≤ M * q := by
    rw [ZMod.card_units_eq_totient, ← hQ]
    exact_mod_cast Nat.totient_le Q
  have htops : (#tops : ℝ) ≤ M * q := by
    refine le_trans ?_ hcard
    exact_mod_cast (card_filter_le _ _).trans (card_univ (α := (ZMod Q)ˣ)).le
  have hφ : (1 : ℝ) ≤ M.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos M)
  have hS : |∑ σ, log (W σ)| / (M.totient * (q : ℝ)) ≤ 3 * M * x := by
    rw [div_le_iff₀ (by positivity)]
    calc |∑ σ, log (W σ)| ≤ ∑ σ, |log (W σ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : (ZMod Q)ˣ, 3 * x := sum_le_sum fun σ _ => hlogW σ
      _ = (Fintype.card (ZMod Q)ˣ : ℝ) * (3 * x) := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ (M * q) * (3 * x) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 3 * M * x * (1 * q) := by ring
      _ ≤ 3 * M * x * (M.totient * q) := by gcongr
  have havg : |avg| ≤ a * (2 * x + |κ| + 3 * M * x) := by
    have hdef : avg = a * (log a + κ - (∑ σ, log (W σ)) / (M.totient * (q : ℝ))) := rfl
    rw [hdef, abs_mul, abs_of_pos ha0]
    apply mul_le_mul_of_nonneg_left _ ha0.le
    have h1 : |(∑ σ, log (W σ)) / (M.totient * (q : ℝ))| ≤ 3 * M * x := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < M.totient * q)]
      exact hS
    have h2 := abs_sub (log (a : ℝ) + κ) ((∑ σ, log (W σ)) / (M.totient * (q : ℝ)))
    have h3 := abs_add_le (log (a : ℝ)) κ
    rw [abs_of_nonneg hloga0] at h3
    linarith
  have hrem : |rem| ≤ (M * q) * (a * (x ^ 2 * (14 + |κ| + 3 * M))) := by
    have hdef : rem = ∑ τ ∈ tops, (ask τ - avg) := rfl
    have hper : ∀ τ ∈ tops, |ask τ - avg| ≤ a * (x ^ 2 * (14 + |κ| + 3 * M)) := by
      intro τ _
      have h1 := abs_sub (ask τ) avg
      rw [abs_of_nonneg (hask τ).1] at h1
      have h2 : 2 * a * log a * (1 + log a) ≤ (a : ℝ) * (2 * (2 * x) * (1 + 2 * x)) :=
        ask_poly ha0.le hloga0 hloga
      have h3 : 2 * (2 * x) * (1 + 2 * x) + (2 * x + |κ| + 3 * M * x) ≤
          x ^ 2 * (14 + |κ| + 3 * M) := per_top_poly hx1 (abs_nonneg κ) (Nat.cast_nonneg M)
      calc |ask τ - avg| ≤ ask τ + |avg| := h1
        _ ≤ (a : ℝ) * (2 * (2 * x) * (1 + 2 * x)) + a * (2 * x + |κ| + 3 * M * x) := by
            linarith [(hask τ).2]
        _ = a * (2 * (2 * x) * (1 + 2 * x) + (2 * x + |κ| + 3 * M * x)) := by ring
        _ ≤ a * (x ^ 2 * (14 + |κ| + 3 * M)) := mul_le_mul_of_nonneg_left h3 ha0.le
    rw [hdef]
    calc |∑ τ ∈ tops, (ask τ - avg)| ≤ ∑ τ ∈ tops, |ask τ - avg| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _τ ∈ tops, (a : ℝ) * (x ^ 2 * (14 + |κ| + 3 * M)) := sum_le_sum hper
      _ = (#tops : ℝ) * (a * (x ^ 2 * (14 + |κ| + 3 * M))) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (M * q) * (a * (x ^ 2 * (14 + |κ| + 3 * M))) :=
          mul_le_mul_of_nonneg_right htops (by positivity)
  have hm2 : (m : ℝ) ≤ 2 * x := by
    have : √x ≤ x := (Real.sqrt_le_left hx0.le).mpr (by nlinarith)
    linarith
  have hq : (q : ℝ) ≤ 7776 * x ^ 33 := by
    have hs0 : s ≠ 0 := by positivity
    have hA : (A : ℝ) ≤ 243 * s := by exact_mod_cast three_pow_le s hs0
    have h2 : (2 : ℝ) ^ s ≤ x ^ 32 := two_pow_le hx0 hs
    have hsx : (s : ℝ) ≤ 32 * x := by linarith
    change ((A * 2 ^ s : ℕ) : ℝ) ≤ _
    push_cast
    calc (A : ℝ) * 2 ^ s ≤ (243 * (32 * x)) * x ^ 32 :=
          mul_le_mul (hA.trans (by linarith)) h2 (by positivity) (by positivity)
      _ = 7776 * x ^ 33 := by ring
  have hC0 : 0 ≤ 14 + |κ| + 3 * (M : ℝ) := by positivity
  calc (m : ℝ) * |rem| ≤ (2 * x) * ((M * q) * (a * (x ^ 2 * (14 + |κ| + 3 * M)))) :=
        mul_le_mul hm2 hrem (abs_nonneg _) (by positivity)
    _ ≤ (2 * x) * ((M * (7776 * x ^ 33)) * (b ^ 2 * (x ^ 2 * (14 + |κ| + 3 * M)))) := by
        gcongr
    _ = (15552 * M * (14 + |κ| + 3 * M)) * x ^ 36 * b ^ 2 := by ring
    _ ≤ x * x ^ 36 * b ^ 2 := by gcongr
    _ = x ^ 37 * b ^ 2 := by ring
    _ ≤ x ^ 98 * b ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx1 (by norm_num)) (by positivity)
    _ = b ^ 2 * x ^ 98 := by ring
end GoldbachCovolumeBankH1R1H3R1H3R1H2

namespace GoldbachCovolumeBankH1R1H3R1H4
open ArithmeticFunction.vonMangoldt DirichletCharacter Filter Finset Real
open scoped Classical Topology

namespace W5BERH

theorem pos_sum (g : ℕ → ℝ) (a : ℕ) (z : ℝ) (hz : 0 < z) (hza : z ≤ a) :
    ∑ n ∈ Icc 1 a, g n * ((a : ℝ) / n - a / z)⁺ =
      a * ((∑ n ∈ Icc 1 ⌊z⌋₊, g n / n * (n : ℝ) ^ 0) / z ^ 0 -
        (∑ n ∈ Icc 1 ⌊z⌋₊, g n / n * (n : ℝ) ^ 1) / z ^ 1) := by
  have hsub : Icc 1 ⌊z⌋₊ ⊆ Icc 1 a := by
    apply Icc_subset_Icc le_rfl
    exact Nat.floor_le_of_le hza
  rw [← sum_subset hsub]
  · simp only [pow_zero, div_one, mul_one, pow_one, sum_div, mul_sub, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro n hn
    rw [mem_Icc] at hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
    have hnz : (n : ℝ) ≤ z := (Nat.le_floor_iff hz.le).mp hn.2
    have hnpos : (0 : ℝ) < n := by linarith
    have h0 : 0 ≤ (a : ℝ) / n - a / z := by
      rw [sub_nonneg]; exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hnpos hnz
    rw [posPart_def, sup_eq_left.mpr h0]
    field_simp
  · intro n hn hn'
    rw [mem_Icc] at hn hn'
    have hlt : z < n := by
      have : ⌊z⌋₊ < n := by omega
      exact (Nat.floor_lt hz.le).mp this
    have h0 : (a : ℝ) / n - a / z ≤ 0 := by
      rw [sub_nonpos]; exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hz hlt.le
    rw [posPart_def, sup_eq_right.mpr h0, mul_zero]

theorem count (M Q : ℕ) [NeZero M] [NeZero Q] (hMQ : M ∣ Q) (hM2 : 2 < M)
    (hcop : ∀ n : ℕ, n.Coprime M → n.Coprime Q) (T : Finset (ZMod Q)ˣ)
    (hT : ∀ σ ∈ T, ZMod.unitsMap hMQ σ = -1) (n : ℕ) :
    Finset.card ((univ.filter fun τ : (ZMod Q)ˣ => ZMod.unitsMap hMQ τ = 1).filter
      (fun τ => (if h : IsUnit (-(n : ZMod Q)) then h.unit else 1) * τ ∈ T)) =
      if (n : ZMod M) = 1 then T.card else 0 := by
  have : Fact (2 < M) := ⟨hM2⟩
  by_cases hn : (n : ZMod M) = 1
  · rw [if_pos hn]
    have hu : IsUnit (-(n : ZMod Q)) := by
      apply IsUnit.neg
      rw [ZMod.isUnit_iff_coprime]
      apply hcop
      rw [← ZMod.isUnit_iff_coprime, hn]; exact isUnit_one
    simp only [dif_pos hu]
    set v := hu.unit
    have hfv : ZMod.unitsMap hMQ v = -1 := by
      ext
      simp [v, ZMod.unitsMap_val, ZMod.cast_neg hMQ, ZMod.cast_natCast hMQ, hn]
    have : (univ.filter fun τ : (ZMod Q)ˣ => ZMod.unitsMap hMQ τ = 1).filter
        (fun τ => v * τ ∈ T) = T.image (fun σ => v⁻¹ * σ) := by
      ext τ
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨_, h⟩
        exact ⟨v * τ, h, inv_mul_cancel_left v τ⟩
      · rintro ⟨σ, hσ, rfl⟩
        refine ⟨?_, by rw [mul_inv_cancel_left]; exact hσ⟩
        rw [map_mul, map_inv, hfv, hT σ hσ]
        simp
    rw [this, card_image_of_injective _ (mul_right_injective v⁻¹)]
  · rw [if_neg hn, card_eq_zero, filter_eq_empty_iff]
    intro τ hτ hmem
    rw [mem_filter] at hτ
    have h1 := hT _ hmem
    rw [map_mul, hτ.2, mul_one] at h1
    by_cases hu : IsUnit (-(n : ZMod Q))
    · rw [dif_pos hu] at h1
      apply hn
      have h2 := congrArg (fun z : (ZMod M)ˣ => -(z : ZMod M)) h1
      simpa [ZMod.unitsMap_val, ZMod.cast_neg hMQ, ZMod.cast_natCast hMQ] using h2
    · rw [dif_neg hu, map_one] at h1
      have h2 := congrArg Units.val h1
      simp only [Units.val_one, Units.val_neg] at h2
      exact ZMod.neg_one_ne_one h2.symm

theorem card_tops (M Q : ℕ) [NeZero M] [NeZero Q] (hMQ : M ∣ Q) :
    Finset.card (univ.filter fun τ : (ZMod Q)ˣ => ZMod.unitsMap hMQ τ = 1) * M.totient = Q.totient := by
  set f := ZMod.unitsMap hMQ
  have hk : Nat.card f.ker = Finset.card (univ.filter fun τ => f τ = 1) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => MonoidHom.mem_ker))
  have h1 := Subgroup.card_mul_index f.ker
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (ZMod.unitsMap_surjective hMQ),
    Subgroup.card_top, hk, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, ZMod.card_units_eq_totient] at h1
  exact h1

theorem totient_pow (p k N : ℕ) (hp : p.Prime) (h : p ∣ N) :
    (N * p ^ k).totient = N.totient * p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : N * p ^ (k + 1) = p * (N * p ^ k) := by ring
    rw [this, Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_of_dvd_left h _), ih]
    ring

theorem sum_log_W (G : Type) [Fintype G] (T : Finset G) (a x u : ℝ) (ha : a ≠ 0) (hx : 0 < x) :
    ∑ σ, log (a / (if σ ∈ T then x else exp u)) =
      Fintype.card G * log a - (T.card * log x + (Fintype.card G - T.card) * u) := by
  have h : ∀ σ : G, log (a / (if σ ∈ T then x else exp u)) =
      (log a - u) - (if σ ∈ T then log x - u else 0) := by
    intro σ
    split_ifs
    · rw [log_div ha hx.ne']; ring
    · rw [log_div ha (exp_pos u).ne', log_exp]; ring
  simp only [h, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_mem, univ_inter]
  ring


theorem logDeriv_triv : logDeriv (LFunctionTrivChar₁ 1) 1 = (eulerMascheroniConstant : ℂ) := by
  have hf1 : LFunctionTrivChar₁ 1 1 = 1 := by simp
  have hd : HasDerivAt (LFunctionTrivChar₁ 1) (deriv (LFunctionTrivChar₁ 1) 1) 1 :=
    ((differentiable_LFunctionTrivChar₁ 1) 1).hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have h2 : Tendsto (slope (LFunctionTrivChar₁ 1) 1) (𝓝[≠] 1) (𝓝 (eulerMascheroniConstant : ℂ)) := by
    refine tendsto_riemannZeta_sub_one_div.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    rw [slope_def_field, hf1]
    simp only [LFunctionTrivChar₁, Function.update_of_ne hs, LFunctionTrivChar, LFunction_modOne_eq]
    field_simp
  rw [logDeriv_apply, hf1, div_one]
  exact tendsto_nhds_unique hd h2

theorem chi_ne_one (d : ℕ) [Fact d.Prime] (hd : d ≠ 2) :
    ((quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ d) ≠ 1 := by
  intro h
  have hc : ringChar (ZMod d) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hd
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one hc
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0, quadraticChar_zero] at ha; norm_num at ha
  have h2 := congrArg (fun χ : DirichletCharacter ℂ d => χ a) h
  simp only [MulChar.ringHomComp_apply, ha, MulChar.one_apply (Ne.isUnit ha0)] at h2
  norm_num at h2

theorem L_changeLevel (d : ℕ) [Fact d.Prime] (ψ : DirichletCharacter ℂ d) (hψ : ψ ≠ 1) :
    LFunction (changeLevel (dvd_mul_left d 1) ψ) = LFunction ψ := by
  funext s
  rw [LFunction_changeLevel _ ψ (Or.inl hψ)]
  rw [prod_eq_one, mul_one]
  intro p hp
  have hpd : p = d := by
    have hp' := Nat.dvd_of_mem_primeFactors hp
    rw [one_mul] at hp'
    exact (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) (Fact.out)).mp hp'
  subst hpd
  simp [MulChar.map_zero]

end W5BERH

open W5BERH in
theorem checked : OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1_H3_R1.H4 := by
  intro M d _ _ hM hMd χ L₀ C w S R κ s a x u hx hxa hua A q Q tops place T hT W ask avg
  have hM18 : 18480 ≤ M := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M)) hM
  have hd2 : d ≠ 2 := by
    rintro rfl
    have := Nat.le_of_dvd (by norm_num) hMd.1
    omega
  have hC1 : C 1 = κ := by
    have hχ := chi_ne_one d hd2
    simp only [C, κ, L₀]
    rw [sum_eq_single (1 : DirichletCharacter ℂ 1) (fun b _ hb => absurd (level_one b) hb)
      (fun h => absurd (mem_univ _) h)]
    have htw : (changeLevel (dvd_mul_right 1 d) (1 : DirichletCharacter ℂ 1)) *
        changeLevel (dvd_mul_left d 1) ((quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ)) =
        changeLevel (dvd_mul_left d 1) ((quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ)) := by
      rw [map_one]; exact one_mul _
    rw [htw, if_pos rfl, if_neg (fun h => hχ ((changeLevel_eq_one_iff _).mp h)),
      L_changeLevel d _ hχ, logDeriv_triv]
    simp
    rfl
  have hM0 : M ≠ 0 := NeZero.ne M
  have h2M : 2 ∣ M := dvd_trans (by norm_num) hM
  have h3M : 3 ∣ M := dvd_trans (by norm_num) hM
  have hMQ : M ∣ Q := dvd_mul_of_dvd_left (dvd_mul_right M A) (2 ^ s)
  have : NeZero Q := ⟨by simp [Q, A, hM0]⟩
  have hcop : ∀ n : ℕ, n.Coprime M → n.Coprime Q := by
    intro n hn
    have h3 : n.Coprime 3 := Nat.Coprime.coprime_dvd_right h3M hn
    have h2 : n.Coprime 2 := Nat.Coprime.coprime_dvd_right h2M hn
    exact Nat.Coprime.mul_right (Nat.Coprime.mul_right hn (Nat.Coprime.pow_right _ h3))
      (Nat.Coprime.pow_right _ h2)
  have hT' : ∀ σ ∈ T, ZMod.unitsMap hMQ σ = -1 := by
    intro σ hσ
    have e : ZMod.unitsMap hMQ σ = ZMod.unitsMap (dvd_mul_right M A)
        (ZMod.unitsMap (dvd_mul_right (M * A) (2 ^ s)) σ) := by
      rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp]
    rw [e, hT σ hσ]
    ext
    simp [ZMod.unitsMap_val, ZMod.cast_neg (dvd_mul_right M A), ZMod.cast_one (dvd_mul_right M A)]
  have htot : Q.totient = M.totient * q := by
    show (M * A * 2 ^ s).totient = M.totient * (A * 2 ^ s)
    rw [totient_pow 2 s (M * A) Nat.prime_two (dvd_mul_of_dvd_left h2M _)]
    show (M * 3 ^ (Nat.log 3 s + 5)).totient * 2 ^ s = M.totient * (3 ^ (Nat.log 3 s + 5) * 2 ^ s)
    rw [totient_pow 3 _ M Nat.prime_three h3M]
    ring
  have htops : tops.card = q := by
    have h : tops.card * M.totient = Q.totient := card_tops M Q hMQ
    have hφ : 0 < M.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hM0)
    rw [htot, mul_comm M.totient q] at h
    exact Nat.eq_of_mul_eq_mul_right hφ h
  have hcount : ∀ n : ℕ, Finset.card (tops.filter (fun τ => place n * τ ∈ T)) =
      if (n : ZMod M) = 1 then T.card else 0 := fun n => count M Q hMQ (by omega) hcop T hT' n
  have hw : ∀ n : ℕ, w M n = if (n : ZMod M) = 1 then w 1 n else 0 := by
    intro n
    have h1 : ((n : ZMod 1) = 1) := Subsingleton.elim _ _
    simp only [w, residueClass, Set.indicator_apply, Set.mem_ofPred_eq, h1, if_true]
    split_ifs <;> simp
  have key : ∀ n ∈ Icc 1 a, ∑ τ ∈ tops, w 1 n * ((a : ℝ) / n - W (place n * τ))⁺ =
      T.card * (w M n * ((a : ℝ) / n - a / x)⁺) - T.card * (w M n * ((a : ℝ) / n - a / exp u)⁺) +
        q * (w 1 n * ((a : ℝ) / n - a / exp u)⁺) := by
    intro n _
    have hW : ∀ τ, ((a : ℝ) / n - W (place n * τ))⁺ = if place n * τ ∈ T then
        ((a : ℝ) / n - a / x)⁺ else ((a : ℝ) / n - a / exp u)⁺ := by
      intro τ; simp only [W]; split_ifs <;> rfl
    simp only [hW, mul_ite, sum_ite, sum_const, nsmul_eq_mul]
    have hc := card_filter_add_card_filter_not (s := tops) (fun τ => place n * τ ∈ T)
    rw [htops] at hc
    have hc' : (Finset.card (tops.filter fun τ => ¬ place n * τ ∈ T) : ℝ) =
        q - Finset.card (tops.filter fun τ => place n * τ ∈ T) := by
      rw [← hc]; push_cast; ring
    rw [hc', hcount n, hw n]
    split_ifs <;> push_cast <;> ring
  have hask : ∑ τ ∈ tops, ask τ = T.card * (a * (S M 0 x - S M 1 x)) -
      T.card * (a * (S M 0 (exp u) - S M 1 (exp u))) + q * (a * (S 1 0 (exp u) - S 1 1 (exp u))) := by
    simp only [ask]
    rw [sum_comm, sum_congr rfl key, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
      ← mul_sum, pos_sum (w M) a x hx hxa, pos_sum (w M) a (exp u) (exp_pos u) hua,
      pos_sum (w 1) a (exp u) (exp_pos u) hua]
  have ha0 : (a : ℝ) ≠ 0 := by
    have : (0 : ℝ) < a := lt_of_lt_of_le hx hxa
    exact this.ne'
  have hlog : ∑ σ, log (W σ) = Fintype.card (ZMod Q)ˣ * log a -
      (T.card * log x + (Fintype.card (ZMod Q)ˣ - T.card) * u) := by
    convert sum_log_W (ZMod Q)ˣ T a x u ha0 hx
  rw [sum_sub_distrib, hask, sum_const, htops, nsmul_eq_mul]
  simp only [avg, R, hC1]
  rw [hlog, ZMod.card_units_eq_totient, htot, Nat.totient_one, log_exp]
  have hφ : (M.totient : ℝ) ≠ 0 := by
    have : 0 < M.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hM0)
    exact_mod_cast this.ne'
  have hq : (q : ℝ) ≠ 0 := by
    have : 0 < q := by positivity
    exact_mod_cast this.ne'
  push_cast
  field_simp
  ring
end GoldbachCovolumeBankH1R1H3R1H4

namespace GoldbachCovolumeBankH2
/-
Copyright 2026 Anthropic, PBC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Reduction credit: @deepqntm.
Adapted from lsernau/grh-lean (grh-compact), commit 72fead102f663d5c7a407964a13dc0cf9d977207.
Based on Levent Alpöge's proof with Claude, shortened by Luke Sernau and colleagues.
-/

/-!
# A prime with simultaneously zero-free quadratic twists

For each character the quadratic-twist zero-density estimate gives a power saving in the
count of exceptional primes. If the prescribed unit class contained only exceptional
primes, summing over the finite character group would give the same saving for its prime
count, contradicting divergence of the sum of log p / p in that class.
-/

namespace QuadraticTwistDensity
open scoped Classical

section
open Complex DirichletCharacter CharZero Nat.Prime
variable {N} [NeZero N] (χ : DirichletCharacter ℂ N)

omit [NeZero N] in
/-- For a Dirichlet character χ, a natural number M and Re s ≠ 0, the product of the Euler
factors 1 − χ(p)p^{−s} over the primes p dividing M is not zero. -/
lemma prod_euler_factor_ne_zero {M : ℕ} {s : ℂ} (h0 : s.re ≠ 0) :
    ∏ p ∈ M.primeFactors, (1 - χ p * p ^ (-s)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun p h e ↦ by
  obtain := congr(Real.logb p ‖$(χ.star_apply' p)‖), show χ p = p ^ s by grind [cpow_neg]
  simp_all [norm_natCast_cpow_of_pos, χ.inv_apply_eq_inv', pos, ne_one]

/-- Every complex Dirichlet character χ mod N, with N ≥ 1, is induced by a primitive character ψ
mod M for some divisor M ≥ 1 of N. -/
lemma exists_isPrimitive_changeLevel_eq : ∃ M f ψ, NeZero M ∧ IsPrimitive ψ ∧
  changeLevel (f : M ∣ N) ψ = χ := ⟨_,
  _, _, ⟨χ.conductor_ne_zero⟩, χ.primitiveCharacter_isPrimitive, χ.changeLevel_primitiveCharacter⟩
end

section
open DirichletCharacter
noncomputable def chiK (d : ℕ) [Fact d.Prime] : DirichletCharacter ℤ d := quadraticChar (ZMod d)
noncomputable def quadTwist {N : ℕ} (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime] :=
  χ.changeLevel (dvd_mul_right N d) *
    changeLevel (dvd_mul_left d N) ((chiK d).ringHomComp (Int.castRingHom ℂ))
noncomputable def entireL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : ℂ → ℂ :=
  if χ = 1 then LFunctionTrivChar₁ N else χ.LFunction
end

section
open DirichletCharacter Nat ZMod
variable {N} (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

/-- For a Dirichlet character χ mod N, a prime d and every integer n, the character `quadTwist` χ d
mod Nd takes at n the value χ(n)·(n/d), where (n/d) is the Legendre symbol. -/
lemma quadTwist_apply (n : ℤ) : quadTwist χ d n = χ n * legendreSym d n := by
  let κ : DirichletCharacter ℂ d := (chiK d).ringHomComp (Int.castRingHom ℂ)
  change quadTwist χ d n = χ n * κ n
  by_cases h : IsCoprime n (↑(N * d) : ℤ)
  · rw [quadTwist, MulChar.mul_apply, changeLevel_eq_cast_of_dvd' _ _ h,
      changeLevel_eq_cast_of_dvd' _ _ h]
  · rw [((quadTwist χ d).apply_eq_zero_iff n).2 h, eq_comm, _root_.mul_eq_zero,
      χ.apply_eq_zero_iff, κ.apply_eq_zero_iff]
    rw [Nat.cast_mul] at h
    exact not_and_or.mp (fun h' ↦ h (IsCoprime.mul_right h'.1 h'.2))
end

section
open DirichletCharacter
lemma quadTwist_ne_one {N} (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]
    (hd : d ≠ 2) (h : N.Coprime d) : quadTwist χ d ≠ 1 := by
  have : NeZero N := ⟨fun e ↦ by simp [e, Nat.Prime.ne_one (Fact.out : d.Prime)] at h⟩
  let κ : DirichletCharacter ℂ d := (quadraticChar (ZMod d)).ringHomComp (Int.castRingHom ℂ)
  have hκ : κ ≠ 1 := (MulChar.ringHomComp_ne_one_iff Int.cast_injective).2
    (quadraticChar_ne_one (by simpa only [ZMod.ringChar_zmod_n] using hd))
  intro heq
  change χ.changeLevel _ * κ.changeLevel _ = 1 at heq
  have he : χ.changeLevel (dvd_mul_right N d) = (κ⁻¹).changeLevel (dvd_mul_left d N) := by
    rw [map_inv]
    exact eq_inv_of_mul_eq_one_left heq
  have hfactor := χ.factorsThrough_gcd κ⁻¹ he
  rw [h.gcd_eq_one, factorsThrough_one_iff] at hfactor
  exact hκ (by simpa [hfactor] using heq)
end

section
open Complex DirichletCharacter
variable {N} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
lemma entireL_ne_zero (hs : 1 ≤ s.re) : entireL χ s ≠ 0 := by
  rw [entireL]; grind [LFunction_ne_zero_of_one_le_re, LFunctionTrivChar₁_apply_one_ne_zero]
end

section
open Complex Finset DirichletCharacter Real ZMod ArithmeticFunction Moebius NeZero Nat

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The Gauss sum of a primitive character mod q has absolute value √q. -/
lemma norm_gaussSum_of_isPrimitive (hχ : χ.IsPrimitive) : ‖gaussSum χ stdAddChar‖ = √q := by
  simpa [funext hχ.fourierTransform_eq_inv_mul_gaussSum, dft_mul_const, dft_comp_neg,
    fourierTransform_eq_gaussSum_mulShift, ← AddChar.inv_mulShift, ← star_gaussSum_eq] using
    congr(√‖$(dft_dft χ) (-1)‖)

/-- Pólya–Vinogradov inequality for a non-principal character χ mod q: |∑_{1 ≤ v ≤ X} χ(v)| ≤
2√q (1 + log q) for all X.

Known result: Pólya–Vinogradov inequality for sums of a non-principal Dirichlet character. -/
lemma polya_vinogradov (h : χ ≠ 1) (X : ℕ) : ‖∑ v ∈ Ioc 0 X, χ v‖ ≤ 2 * √q * (1 + .log q) := by
  let ⟨M, ⟨r, hr⟩, ψ, _, hψ, E⟩ := exists_isPrimitive_changeLevel_eq χ
  have e (v : ℕ) : χ v = ∑ e ∈ (v.gcd r).divisors, μ e • ψ v := by
    rw [← sum_smul, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply, ← Int.cast_natCast]
    split <;> grind [Int.cast_natCast, apply_eq_zero_iff, changeLevel_eq_cast_of_dvd',
      coprime_mul_iff_right, isCoprime_iff_coprime]
  grw [funext e, sum_comm' (t' := r.divisors) (s' := fun e ↦ (Ioc 0 (X / e)).image (e * ·)) (by
    rintro v ⟨⟩ <;> simp [Nat.dvd_gcd_iff, le_div_iff_mul_le, dvd_def (b := v), mul_comm]
    aesop), norm_sum_le, sum_le_card_nsmul _ _ (√M * (1 + .log q)) fun d he ↦ ?_, card_le_card
    (t := Ioc 0 r.sqrt ∪ (Ioc 0 r.sqrt).image (r / ·)) fun d he ↦ ?_, card_union_le,
    Finset.card_image_le, congr(√$hr)] <;> clear e <;> simp [zero_lt_iff] at *
  · grw [nat_sqrt_le_real_sqrt]; grind
  -- of two complementary divisors one is at most `√r`
  · cases he.1; cases le_sqrt_of_eq_mul ‹_› <;> aesop
  -- the primitive character: its sums are at most `√M (1 + log M)`
  simp [← mul_sum, ← Int.cast_abs, ne_zero_of_dvd_ne_zero he.2 he.1]
  let f (n : ℕ) := √M * M / 2 * ((↑n)⁻¹ + (↑(M - n))⁻¹)
  grw [norm_le_one, abs_moebius_le_one, ← dft.symm_apply_apply ψ]
  simp_rw [invDFT_apply, ← nsmul_eq_mul', AddChar.map_nsmul_eq_pow, ← smul_sum, @sum_comm _ _ ℕ,
    ← sum_smul, hψ.fourierTransform_eq_inv_mul_gaussSum]
  grw [norm_smul, ← sum_erase _ (a := 0) (by simp [map_zero', ψ.level_one'.mt (by grind)]),
    norm_sum_le_of_le _ (n := (f ·.val)) fun k hk ↦ ?_, ← sum_image (val_injective M).injOn,
    (by grind : image _ _ ⊆ range (M + 1)), ← le_of_dvd _ ⟨r, hr⟩, ← harmonic_le_one_add_log]
  · simp [harmonic, field, sum_range_succ', f, Finset.sum_add_distrib,
      ↓sum_flip (·⁻¹ : ℕ → ℝ), ← mul_sum]
    apply le_of_eq
    field [show (M : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne M)]
  · exact Nat.cast_pos.mpr (NeZero.pos M)
  · exact NeZero.pos q
  -- a geometric sum is at most `1 / sin (π x)`, `x = k / M`, and `sin (π x) ≥ 2 x (1 - x)`
  simp_all [norm_gaussSum_of_isPrimitive]
  have hM : 0 < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  obtain ⟨x, c, hx, d⟩ : ∃ x > (0 : ℝ), k.val = M * x ∧ 0 < 1 - x :=
    ⟨k.val / M, div_pos (Nat.cast_pos.mpr (ZMod.val_pos.mpr hk)) hM, by field [hM.ne'],
      sub_pos.mpr ((div_lt_one hM).mpr (Nat.cast_lt.mpr k.val_lt))⟩
  grw [← Ico_add_one_add_one_eq_Ioc, geom_sum_Ico (injective_stdAddChar.ne hk ∘ by
    simp) (by simp), norm_div, norm_sub_le, ← (?_ : 2 * (2 * x * (1 - x)) ≤ ‖(_ : ℂ) - 1‖)]
  · simp [val_le, field, ← two_mul, *]
    exact DirichletCharacter.norm_le_one ψ⁻¹ (-k)
  grw [stdAddChar_apply, toCircle_eq_circleExp, Circle.coe_exp, mul_comm _ I, hx,
    norm_exp_I_mul_ofReal_sub_one, ← le_norm_self, (by field [hM.ne'] : _ / 2 = 2 * (π / 2 * x)),
    Real.sin_two_mul, ← one_sub_mul_le_cos] <;> simp [field, pi_pos] <;> grind [le_sin_mul]
end

section
open Complex Filter HurwitzZeta MeasureTheory Real Set ZMod

/-- The function g(x) = x^j e^{−πx²} of a real variable x. -/
noncomputable def gaussianMonomial (j : Fin 2) x := x ^ j.1 * rexp (-π * x ^ 2)

/-- The theta series ∑_{n ≥ 1} c(n) g(nt) with coefficients c, where g(x) = x^j e^{−πx²}. -/
noncomputable def gaussianTheta j (c : ℕ → ℂ) t := ∑' n : ℕ+, c n * gaussianMonomial j (n * t)

/-- The integral ∫_r^∞ |θ(t)| dt/√t, where θ(t) = ∑_{n ≥ 1} c(n) g(nt), g(x) = x^j e^{−πx²}, is
the theta series `gaussianTheta` j c. -/
noncomputable abbrev thetaTailIntegral j c r := ∫ t in Ioi r, ‖gaussianTheta j c t‖ / √t

/-- The gamma factor Γ_j(s) = ∫_0^∞ g(t) t^{s−1} dt, the Mellin transform of g(t) = t^j
e^{−πt²}. -/
noncomputable def gaussianMellin (j : Fin 2) : ℂ → ℂ := mellin (gaussianMonomial j ·)

variable {j : Fin 2} {c : ℕ → ℂ} {q} {t : ℝ} {s : ℂ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- If f is measurable and |f(t)| ≤ D e^{−t} for t > 0, then its Mellin transform is holomorphic
in Re s > 0 and bounded on the strip 1/2 ≤ Re s ≤ 2. -/
lemma mellin_differentiableOn_and_bounded {D} {f : ℝ → ℂ} (b : ∀ {t}, 0 < t → ‖f t‖ ≤ D * rexp (-t))
    (m : AEStronglyMeasurable f := by fun_prop (disch := simp) [gaussianTheta, gaussianMonomial]) :
  DifferentiableOn ℂ (mellin f) {z | 0 < z.re} ∧ ∃ G, ∀ z, re z ∈ Icc 2⁻¹ 2 → ‖mellin f z‖ ≤ G := by
  refine (fun o p a ↦ have c s := mellinConvergent_of_isBigO_rpow_exp (s := s) one_pos a o p
    ⟨fun _ ↦ (mellin_differentiableAt_of_isBigO_rpow_exp one_pos a o p · |>.differentiableWithinAt),
    _, fun z _ ↦ norm_integral_le_of_norm_le ((c 2⁻¹ ?_).prodMk (c 2 ?_)).norm
    (ae_restrict_of_forall_mem ?_ fun t ↦ ?_)⟩) ?_ ?_ fun _ _ ↦ (volume.finiteAt_nhdsWithin
    ..).integrableAtFilter ⟨⊤, ?_⟩ ?_ <;> simp_all [Asymptotics.isBigO_iff]
  use D, 1, by grind
  iterate 2 exact ⟨_, mem_inf_of_right fun t k ↦ (b k).trans (by grw [le_abs_self D, ← k.out])⟩
  intro ht
  have hz : 2⁻¹ ≤ z.re ∧ z.re ≤ 2 := by assumption
  norm_num [norm_cpow_eq_rpow_re_of_pos ht, abs_of_pos ht]
  rcases le_total t 1 with hsmall | hlarge
  · left
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge ht hsmall (by linarith [hz.1])) (norm_nonneg _)
  · right
    have hpow := Real.rpow_le_rpow_of_exponent_le hlarge (show z.re - 1 ≤ 1 by linarith [hz.2])
    simpa using mul_le_mul_of_nonneg_right hpow (norm_nonneg (f t))

lemma norm_gaussianMonomial_le (h : 0 ≤ t) : ‖gaussianMonomial j t‖ ≤ 3 * rexp (-t) ^ 2 := by
  grw [gaussianMonomial, norm_of_nonneg (by bound), show t ^ j.1 ≤ t + 1 by fin_cases j <;> grind,
    add_one_le_exp, ← exp_one_lt_three, ← pi_gt_three]
  simp [sq, ← Real.exp_add]; grind [sq_nonneg (t - 2⁻¹)]

/-- The trivial bound: for j ∈ {0, 1}, |c(n)| ≤ 1 and t > 0, the series ∑_{n ≥ 1} c(n) g(nt),
g(x) = x^j e^{−πx²}, converges absolutely and has modulus at most 3e^{−t}/t. -/
lemma summable_and_norm_gaussianTheta_le (hc : ∀ n, ‖c n‖ ≤ 1) (ht : 0 < t) : (Summable fun n : ℕ+ ↦
  c n * gaussianMonomial j (n * t)) ∧ ‖gaussianTheta j c t‖ ≤ 3 * rexp (-t) / t := by
  have H := hasSum_pnat_iff_hasSum_succ.2 ((hasSum_nat_add_iff' 1).2
    ((hasSum_geometric_of_abs_lt_one (by simpa : |rexp (-t) ^ 2| < 1)).mul_left 3))
  refine (fun b ↦ ⟨H.summable.of_norm_bounded b, (tsum_of_norm_bounded H b).trans ?_⟩) fun n ↦ ?_
  · grw [norm_mul, hc, norm_real, norm_gaussianMonomial_le] <;> simp [← Real.exp_nat_mul, field,
      ht.le]
  simp [t.exp_neg, field, *]; nlinarith [t.add_one_le_exp]

/-- For Re s > 0, Γ_j(s) = ½ π^{−(s+j)/2} Γ((s+j)/2). -/
lemma gaussianMellin_eq (hs : 0 < s.re) : gaussianMellin j s = Gammaℝ (s + j) / 2 := by
  simpa [gaussianMellin, gaussianMonomial, field] using (mellin_cpow_smul _ s j).trans
    ((mellin_comp_rpow _ _ 2).trans (congrArg _ (@hasSum_mellin_pi_mul_sq Unit _ 1 1
    (rexp <| -π * ·) _ (by simp; bound) (by simp) .of_finite).tsum_eq.symm))

/-- Riemann's formula: if |c| ≤ 1 and Re s > 1, the Mellin transform at s of t ↦ ∑_{n ≥ 1} c(n)
g(nt), g = `gaussianMonomial` j, is Γ_j(s) ∑_{n ≥ 1} c(n) n^{−s}. -/
lemma mellin_gaussianTheta (hc : ∀ n, ‖c n‖ ≤ 1) (hs : 1 < s.re) :
    mellin (gaussianTheta j c) s = gaussianMellin j s * LSeries c s := by
  rw [gaussianMellin_eq (by bound), LSeries, ← tsum_pnat_eq_tsum_of_eq_zero rfl]
  convert (mellin_cpow_smul _ s j.1).trans ((mellin_comp_rpow _ _ 2).trans (congrArg _
    (@hasSum_mellin_pi_mul_sq ℕ+ _ (fun n ↦ c n * n ^ j.1) (·) _ _ (by simp; bound)
    (fun u (h : 0 < u) ↦ (((@summable_and_norm_gaussianTheta_le j c √u hc ?_).1.div_const
    (√u ^ j.1)).congr ?_).hasSum) ((summable_pnat_iff_summable_nat.2 (summable_nat_rpow_inv.2
    hs)).of_nonneg_of_le ?_ ?_)).tsum_eq.symm)) using 1 <;> simp [← tsum_mul_left, cpow_add,
    rpow_add, field, mellin, gaussianTheta, gaussianMonomial, mul_pow, division_def, mul_assoc,
    mul_left_comm, le_of_lt, ne_of_gt, *]

omit [NeZero q] in
/-- If Φ on ℤ/q satisfies Φ(−x) = (−1)^j Φ(x) and Φ(0) = 0, and ∑_{n ∈ ℤ} Φ(n) g(nt) converges
to S, g = `gaussianMonomial` j, then S = 2 ∑_{n ≥ 1} Φ(n) g(nt). -/
lemma two_mul_gaussianTheta t {Φ : ZMod q → ℂ} {S} (h : ∀ x, Φ (-x) = (-1) ^ j.1 * Φ x) (h0 : Φ 0 =
  0) (H : HasSum (fun n : ℤ ↦ Φ n * gaussianMonomial j (n * t)) S) : 2 * gaussianTheta j (Φ ·) t =
  S := by rw [← H.tsum_eq, tsum_int_eq_zero_add_two_mul_tsum_pnat _ H.summable] <;> fin_cases j <;>
  simp [Function.Even, gaussianMonomial, gaussianTheta, *]

/-- Poisson summation for g = `gaussianMonomial` j, j ≤ 1: for real a and t > 0, ∑_{n ∈ ℤ} g((n +
a)t) converges to some S, and ∑_{n ∈ ℤ} e^{2πian} g(n/t) converges to i^j t S. -/
lemma poisson_summation_gaussianMonomial a (ht : 0 < t) : ∃ S,
  HasSum (fun n : ℤ ↦ gaussianMonomial j ((n + a) * t)) S ∧ HasSum (fun n : ℤ ↦ cexp
  (2 * π * I * a * n) * gaussianMonomial j (n * t⁻¹)) (I ^ j.1 * t * S) := have h := pow_pos ht 2
  by fin_cases j <;> [obtain ⟨u, v⟩ := hasSum_int_evenKernel a h, hasSum_int_cosKernel a (inv_pos.2
                h); obtain ⟨u, v⟩ := (hasSum_int_oddKernel a h).mul_left t, (hasSum_int_sinKernel a
    (inv_pos.2 h)).mul_left (I / t)] <;> refine ⟨_, u.congr_fun ?_, (v.congr_fun ?_).trans_eq
    (congrArg _ ?_)⟩ <;> simp [gaussianMonomial, mul_pow, mul_assoc, evenKernel_functional_equation,
    ht.ne', oddKernel_functional_equation, ← rpow_natCast_mul ht.le, field, mul_div_cancel₀]

lemma gaussianMellin_differentiableOn_and_bdd : DifferentiableOn ℂ (gaussianMellin j) {z | 0 < z.re}
  ∧ ∃ G, ∀ z, re z ∈ Icc 2⁻¹ 2 → ‖gaussianMellin j z‖ ≤ G := mellin_differentiableOn_and_bounded
  fun h ↦ by grw [norm_real, norm_gaussianMonomial_le, _root_.sq_le] <;> simp [h.le, exp_nonneg]

/-- For j ≤ 1, |Γ_j| has a positive lower bound on every compact subset of the half-plane Re s >
0. -/
lemma exists_pos_le_norm_gaussianMellin {K} (hK : IsCompact K) (h : ∀ s ∈ K, 0 < s.re) :
    ∃ c > 0, ∀ s ∈ K, c ≤ ‖gaussianMellin j s‖ :=
  hK.exists_forall_le' (gaussianMellin_differentiableOn_and_bdd.1.continuousOn.mono h).norm
  fun s k ↦ by simp [gaussianMellin_eq, Gammaℝ_ne_zero_of_re_pos, (h s k).trans_le]

variable (h1 : χ ≠ 1) (hp : χ (-1) = (-1) ^ j.1)

include h1 hp

/-- For j ≤ 1, non-principal χ mod q with χ(−1) = (−1)^j and t > 0: t |θ_χ(t)| = |θ_φ(1/(qt))|,
where θ_c = `gaussianTheta` j c and φ(n) = q⁻¹ ∑_a χ(a) e^{2πian/q}.

Known result: Theta series of a Dirichlet character: transformation formula and Mellin transform. -/
lemma gaussianTheta_poisson_summation (ht : 0 < t) :
  t * ‖gaussianTheta j (χ ·) t‖ = ‖gaussianTheta j (𝓕⁻ χ ·) (q * t)⁻¹‖ := by
  have e (x : ZMod q) := hp ▸ neg_one_mul x ▸ map_mul χ _ x
  choose S h h' using fun a : ZMod q ↦
    @poisson_summation_gaussianMonomial j (q * t) (a.val / q) (mul_pos (Nat.cast_pos.mpr (NeZero.pos q)) ht)
  have a := two_mul_gaussianTheta t e (χ.map_zero' (h1 ∘ χ.level_one')) ((hasSum_sum fun a _ ↦
    (Function.Injective.hasSum_iff (g := fun n : ℤ ↦ a.cast + q * n) (fun _ ↦ by simp [NeZero.ne q]) (by
    simp_all [intCast_eq_iff, ne_comm])).1 (((hasSum_ofReal.2 (h a)).mul_left (χ a)).congr_fun
    (by simp [← mul_assoc, add_mul]; grind))).congr_fun (Fintype.sum_pi_single' ↑· _ |>.symm))
  have b := @two_mul_gaussianTheta j _ (q * t)⁻¹ (𝓕⁻ χ) _ (fun n ↦ by
    simp_rw [invDFT_apply', ← congr($(dft_comp_neg χ) (-n)), e, dft_const_mul]; ring)
    (by simp [invDFT_apply, χ.sum_eq_zero_of_ne_one h1]) (((hasSum_sum (s := ⊤) fun a _ ↦
    (h' a).mul_left (χ a)).div_const q).congr_fun fun n ↦ by
    simp_rw [invDFT_apply, ← zsmul_eq_mul', AddChar.map_zsmul_eq_zpow, stdAddChar_apply]
    simp [toCircle_apply, ← exp_int_mul, Finset.sum_mul, -natCast_val, field]; grind)
  simp_all [mul_left_comm, ← Finset.mul_sum, ← a, abs_of_pos, field]

/-- Theta functional equation in absolute value: for j ≤ 1, primitive non-principal χ mod q with
χ(−1) = (−1)^j and t > 0, √q t |θ(t)| = |θ(1/(qt))|, where θ = `gaussianTheta` j χ.

Known result: Theta series of a Dirichlet character: transformation formula and Mellin transform. -/
lemma norm_gaussianTheta_functional_equation (hχ :
  χ.IsPrimitive) (ht : 0 < t) : √q * t * ‖gaussianTheta j (χ ·) t‖ = ‖gaussianTheta j (χ ·)
  (q * t)⁻¹‖ := by rw [mul_assoc, gaussianTheta_poisson_summation, eq_comm, ← norm_star] <;>
  simp [gaussianTheta, tsum_star, invDFT_apply', hχ.fourierTransform_eq_inv_mul_gaussSum,
  χ.star_apply', mul_assoc, mul_left_comm, tsum_mul_left, norm_gaussSum_of_isPrimitive, *, field]

/-- For a non-principal character χ mod q with χ(−1) = (−1)^j, j ∈ {0, 1}, and t > 0: |∑_{n ≥ 1}
χ(n) g(nt)| ≤ 3q·e^{1−t}, where g(x) = x^j e^{−πx²}. -/
lemma norm_gaussianTheta_char_le (h : 0 < t) : ‖gaussianTheta j (χ ·) t‖ ≤ 3 * q * rexp 1 * rexp
  (-t) := by
  cases le_total 1 t
  · grw [(summable_and_norm_gaussianTheta_le (fun n ↦ χ.norm_le_one n) h).2, div_le_self,
      ← @NeZero.one_le q] <;> bound
  grw [← mul_le_mul_iff_right₀ h, gaussianTheta_poisson_summation,
    (summable_and_norm_gaussianTheta_le (fun n ↦ by grw [invDFT_apply, norm_smul,
    norm_sum_le_of_le _ (n := 1)] <;> simp [DirichletCharacter.norm_le_one]) _).2, exp_le_one_iff.2] <;> simp [field, t.exp_neg, NeZero.pos q, *]

/-- For j ≤ 1 and non-principal χ with χ(−1) = (−1)^j, the Mellin transform of t ↦ ∑_{n ≥ 1}
χ(n) g(nt), g = `gaussianMonomial` j, equals Γ_j(s) L(s, χ) for Re s > 0. -/
lemma mellin_gaussianTheta_char (hs : 0 < s.re) : mellin (gaussianTheta j (χ ·)) s =
  gaussianMellin j s * χ.LFunction s := have o := isOpen_re_gt
  ((mellin_differentiableOn_and_bounded (norm_gaussianTheta_char_le h1 hp)).1.analyticOnNhd
    (o 0)).eqOn_of_preconnected_of_eventuallyEq
  ((gaussianMellin_differentiableOn_and_bdd.1.mul (by fun_prop)).analyticOnNhd (o 0))
    (convex_halfSpace_re_gt 0).isPreconnected (by simp : 0 < re 2) (.mono ((o 1).mem_nhds (by simp))
  (by simp_all [mellin_gaussianTheta, χ.LFunction_eq_LSeries, DirichletCharacter.norm_le_one])) hs

/-- For j ≤ 1, primitive non-principal χ mod q with χ(−1) = (−1)^j, T > 0 and q ≤ T²: ∫_0^∞
|θ(t)| dt/√t ≤ 2 ∫_{1/T}^∞ |θ(t)| dt/√t, where θ = `gaussianTheta` j χ. -/
lemma thetaTailIntegral_zero_le_two_mul (hχ : χ.IsPrimitive) {T : ℝ} (hT : 0 < T) (h : q ≤ T ^ 2) :
    thetaTailIntegral j (χ ·) 0 ≤ 2 * thetaTailIntegral j (χ ·) T⁻¹ := by_cases (fun i ↦ by
  grw [two_mul, ← sub_le_iff_le_add, ← setIntegral_sdiff _ i, Ioi_sdiff_Ioi, thetaTailIntegral,
    ← show _ '' Ioo 0 T⁻¹ ⊆ Ioi T⁻¹ from forall_mem_image.2 fun t ⟨a, b⟩ ↦ inv_strictAnti₀
    (b := q * t) ?_ (by grw [h, b]; simp [sq]), integral_image_eq_integral_abs_deriv_smul _
    fun t k ↦ (hasDerivAt_const_mul _).hasDerivWithinAt.fun_inv (by simp [k.1.ne', NeZero.ne q]),
    integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun]
  any_goals simp +contextual [← norm_gaussianTheta_functional_equation, abs_div, field, EqOn,
    le_of_lt, -mul_inv_rev, NeZero.ne q, NeZero.pos q, *]
  exacts [.of_forall fun _ ↦ by positivity, i.mono_measure (by gcongr; bound)]) (integral_undef ·
    |>.trans_le (by positivity))
end

section
seal Finset.univ Finset.sum Finset.prod

open ArithmeticFunction DirichletCharacter Complex Moebius Finset Real ZMod LSeries
  Filter jacobiSym legendreSym MeasureTheory Nat NumberTheorySymbols


variable {N : ℕ} [NeZero N] (ξ : DirichletCharacter ℂ N) (j : Fin 2) {η : ℝ}

omit [NeZero N] in
lemma norm_mul_moebius_le_one (n : ℕ) : ‖ξ n * μ n‖ ≤ 1 := by by_cases Squarefree n <;> simp [DirichletCharacter.norm_le_one, *]

open Set HadamardThreeLines in
/-- Three lines: for j ≤ 1, some C gives |Γ_j(s)|² ≤ C T^(−2η) whenever χ ≠ 1 is primitive mod q
≤ T² of parity j, L(s, χ) = 0, 1/2 + 9η ≤ re s ≤ 1, and the integrals `thetaTailIntegral` from 1/T
of the theta series of χ and μχ total at most T^(2η). -/
lemma three_lines_bound_of_LFunction_eq_zero : ∃ C,
  ∀ {η T : ℝ} {q} [NeZero q] {χ : DirichletCharacter ℂ q} {s}, 0 < η → χ.IsPrimitive → χ ≠ 1 →
  χ (-1) = (-1) ^ j.1 → 0 < T → q ≤ T ^ 2 → thetaTailIntegral j (χ ·) T⁻¹ + thetaTailIntegral j
  (fun n ↦ χ n * μ n) T⁻¹ ≤ T ^ (2 * η) → χ.LFunction s = 0 → 1 / 2 + 9 * η ≤ s.re → s.re ≤ 1 →
  ‖gaussianMellin j s‖ ^ 2 ≤ C / T ^ (2 * η) := (@gaussianMellin_differentiableOn_and_bdd j).2.imp'
  (9 + · ^ 2) fun G g η T q _ χ s _ hχ h1 hp hT hq J Z _ _ ↦ by
  have T1 := (one_le_sq_iff₀ hT.le).1 (hq.trans' (by exact_mod_cast @NeZero.one_le q _))
  obtain ⟨n, X⟩ := norm_mul_moebius_le_one χ,
    one_le_pow₀ (one_le_rpow T1 (by bound : 0 ≤ 2 * η)) (n := 2)
  -- `mellin f` is the Mellin transform of `f`, the series for `χ μ` cut at `1 / T`; `B` bounds it
  let f := (Ioi T⁻¹).indicator (gaussianTheta j fun n ↦ χ n * μ n)
  obtain ⟨⟨p, _, A⟩, b, _, B⟩ := mellin_differentiableOn_and_bounded
    (norm_gaussianTheta_char_le h1 hp), mellin_differentiableOn_and_bounded (D := 3 * T) (f := f)
    fun {t} k ↦ by
    by_cases i : T⁻¹ < t <;> simp [f, i, hT.le, exp_pos]
    grw [(summable_and_norm_gaussianTheta_le n k).2, mul_right_comm, ← div_inv_eq_mul _ T, i]
  let a := (9 + G ^ 2) * (T ^ (2 * η)) ^ 2
  have e w : mellin f w = _ := @indicator_smul .. ▸ setIntegral_indicator (by simp)
  refine .trans (.trans_eq' (norm_le_interp_of_mem_verticalClosedStrip' (z := s) (a := a) (b := a /
    T) (by bound) ⟨by bound, by bound⟩ (((gaussianMellin_differentiableOn_and_bdd.1.fun_pow
    2).fun_sub (p.fun_mul b)).mono (closure_preimage_re _ ▸ by grind [closure_Ioo])).diffContOnCl
    ⟨_, forall_mem_image.2 fun z k ↦ norm_sub_le_of_le (by simp; grw [g z k]) (norm_mul_le_of_le
    (A z k) (B z k))⟩ ?_ ?_) (by simp [mellin_gaussianTheta_char, *, show 0 < s.re by bound])) ?_
  any_goals intro z (hz : _ = _)
  -- on `re z = 1/2`: bound `mellin f` and `Γ_j L` by tail integrals; then use `J`
  · have N r g (k : 0 ≤ r) : _ ≤ thetaTailIntegral j g r := (norm_integral_le_integral_norm fun t ↦
      ofReal t ^ (z - 1) • gaussianTheta j g t).trans_eq (setIntegral_congr_fun (by simp) fun t
      i ↦ by norm_num [norm_cpow_eq_rpow_re_of_pos (k.trans_lt i), hz, rpow_neg, k.trans_lt i, le_of_lt, sqrt_eq_rpow]; ring)
    grw [norm_sub_le, norm_mul, norm_pow, g, e, Set.inter_eq_right.2, N, mellin, N,
      thetaTailIntegral_zero_le_two_mul h1 hp hχ
      hT, two_mul_le_add_sq, pow_add_pow_le, J] <;> norm_num [hz] <;> first | positivity | nlinarith
  -- on `re z = 2`: `Γ_j² - Γ_j L · mellin f = Γ_j L ∫_0^{1/T} θ^μ(t) t ^ z dt / t`
  · have I := (integrableOn_exp_neg_Ioi 0).const_mul 3
    have P {c} h t k : ‖ofReal t ^ (z - 1) • gaussianTheta j c t‖ ≤ 3 * rexp (-t) :=
      (norm_mul_le_of_le
      le_rfl (summable_and_norm_gaussianTheta_le h k).2).trans_eq (by norm_num [norm_cpow_eq_rpow_re_of_pos k, hz]; field)
    erw [sq, ← mul_one (_ * _), ← mul_mu_eq_one χ, mul_mul_mul_comm, ← mellin_gaussianTheta,
      ← mellin_gaussianTheta n]
    grw [← mul_sub, e, norm_mul, mellin, norm_integral_le_of_norm_le I (ae_restrict_of_forall_mem _
      (P _)), integral_const_mul, integral_exp_neg_Ioi_zero, mellin, ← setIntegral_sdiff _
      (I.mono' (by fun_prop [gaussianTheta, gaussianMonomial]) (ae_restrict_of_forall_mem _ (P n))),
      norm_setIntegral_le_of_norm_le_const _ fun t j ↦ by grw [P n t j.1, ← j.1.out]]
    all_goals simp [hT.le, field, DirichletCharacter.norm_le_one] <;> nlinarith
  simp (disch := positivity) [← log_le_log_iff, a, Real.log_mul, Real.log_div, Real.log_rpow, field]
  nlinarith [log_nonneg T1]

/-- If m ≥ 1 and neither m nor 2m is a square, then |∑_{1 ≤ v ≤ X} (−v/m)| ≤ 2√m (1 + log m) for
all X; the factor at 2 of the Jacobi symbol is the principal character. -/
lemma norm_sum_jacobiSym_le {m} (hm : m ≠ 0) (h : ¬IsSquare m) (h' : ¬IsSquare (2 * m)) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, (J(-v | m) : ℂ)‖ ≤ 2 * √m * (1 + .log m) := by
  let represents (m : ℕ) (ψ : DirichletCharacter ℂ m) : Prop :=
    m ≠ 0 → ∀ v : ℤ, ψ v = J(v | m)
  choose ψ E using @induction_on_primes (fun m ↦ ∃ ψ, represents m ψ)
    (by simp [represents]) ⟨1, by simp [represents, @Subsingleton.eq_one (ZMod 1)]⟩ fun p _ hp ⟨ψ, _⟩ ↦
    mul_comm _ p ▸ ⟨@quadTwist _ ψ _ ⟨hp⟩, by simp_all [represents, quadTwist_apply, mul_right', to_jacobiSym]⟩
  change ∀ m, m ≠ 0 → ∀ v : ℤ, ψ m v = J(v | m) at E
  grw [← @polya_vinogradov m ⟨hm⟩ (ψ m) (fun e ↦ ?_) X]
  · obtain k | k := (ψ m).even_or_odd <;> simp [← E, hm, k.eval_neg]
  obtain ⟨a, c, rfl, ha⟩ := m.sq_mul_squarefree
  obtain ⟨_ | _ | k, rfl⟩ | ⟨p, hp, ⟨b, rfl⟩, o⟩ := a.eq_two_pow_or_exists_odd_prime_and_dvd
  exacts [h ⟨c, by ring⟩, h' ⟨2 * c, by ring⟩, by grind [squarefree_pow_iff],
    @quadTwist_ne_one b (ψ b) p ⟨hp⟩ (by grind) (by grind [Nat.squarefree_mul_iff])
    ((@changeLevel_eq_one_iff _ _ _ _ ⟨hm⟩ _ (by simp [mul_comm])).1 (MulChar.ext fun u ↦ by
    have := congr($e (u.1.cast : ℤ))
    rw [changeLevel_eq_cast_of_dvd, ← intCast_cast, quadTwist_apply]
    simp_all [to_jacobiSym, ↓E, mul_right', sq, ← Int.cast_mul]; grind [trichotomy]))]

/-- Mean value estimate. For j ≤ 1, η > 0, t ≥ 1/T > 0, X ≤ T² and |c| ≤ 1: ∑_{1 ≤ v ≤ X} |∑_{n
≥ 1} c(n) (−v/n) g(nt)|² ≤ C T² t^{−1−2η}, with g = `gaussianMonomial` j and C = C(j, η). -/
lemma sum_sq_gaussianTheta_jacobiSym_le (hη : 0 < η) : ∃ C, ∀ T > (0 : ℝ), ∀ t ≥ T⁻¹,
    ∀ X : ℕ, X ≤ T ^ 2 → ∀ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ 1) → ∑ v ∈ Ioc 0 X,
    ‖gaussianTheta j (fun n ↦ c n * J(-v | n)) t‖ ^ 2 ≤ C * (T ^ 2 * t ^ (-1 - 2 * η)) := by
  have b v m : ‖(J(v | m) : ℂ)‖ ≤ 1 := mod_cast by grind [trichotomy]
  have R l (hl : 0 < l) : ∃ C > 0, ∀ x > 0, |gaussianMonomial j x| ≤ C * x ^ (-l : ℝ) :=
    ⟨3 * l ^ l, by bound, fun x hx ↦ (norm_gaussianMonomial_le hx.le).trans (by
    have := log_le_self (div_pos hx hl).le
    simp (disch := positivity) [← log_le_log_iff, Real.log_mul, Real.log_div, Real.log_rpow, le_div_iff₀] at *; linarith)⟩
  obtain ⟨⟨A, _, hA⟩, ⟨B, _, hB⟩, Z, w⟩ := R (1 / 2 + η) (by bound), R (3 / 2 + η) (by bound),
    summable_pnat_iff_summable_nat.2 (summable_nat_rpow.2 (by bound : -1 - η / 2 < _)).norm,
    (fun v ↦ v.mul_norm (v.mul_norm v)) (summable_nat_rpow.2 (by bound : 2 * -(1 / 2 + η) < _)).norm
  -- the majorant: a sum over the triples `(a, b, u)` with `k n = a b²`, `m = a u²`, and a product
  refine ((summable_sum (s := {1, 2}) fun (k : ℕ+) _ ↦ ((w.hasSum.tsum_fiberwise fun (a, b, u) ↦
    ((b * (b * a) / k).toPNat', (a * u ^ 2).toPNat')).summable.mul_left (A ^ 2 * k ^ (1 / 2 + η))
    ).norm).add ((Z.mul_norm Z).mul_left ((2 * B) ^ 2 * rexp η / η))).imp
    fun K L T hT t h X hX c hc ↦ ?_
  have ht : 0 < t := by grw [h]; bound
  -- expand the square
  refine .trans (by simpa [mul_conj'] using mod_cast le_norm_self _) ((hasSum_sum
    (s := Ioc 0 X) fun v _ ↦ (fun s ↦ s.hasSum.mul s.hasSum.star (s.norm.mul_norm s.star.norm
    ).of_norm) (@summable_and_norm_gaussianTheta_le j _ t (fun n ↦ mul_one (1 : ℝ) ▸
    norm_mul_le_of_le (hc n) (b (-v) n)) ht).1).norm_le_of_bounded (L.mul_right _) fun (n, m) ↦ ?_)
  conv_lhs => simp [mul_right_comm _ _ (ofReal _), mul_mul_mul_comm _ (Int.cast _), ← Int.cast_mul,
    ← mul_right, ← mul_sum]
  -- if `k n m` is a square, `k = 1` or `2`, the trivial bound; else Pólya–Vinogradov
  obtain ⟨k, i, r, e⟩ | k := em (∃ k ∈ ({1, 2} : Finset ℕ+), IsSquare (k * (n * m) : ℕ))
  obtain ⟨g, p, u, o, s, f, rfl⟩ := exists_coprime' (by simp : 0 < gcd (k * n) r)
  obtain ⟨a, rfl⟩ : p ∣ g := (s.pow_right 2).dvd_mul_left.1 ⟨m, Nat.mul_left_cancel o (by grind)⟩
  map_tacs [grw +useKAbstract [hc, hc, hA, hA, norm_sum_le_of_le _ fun _ _ ↦ b .., show ∑ _ ∈ _, _ ≤
    T ^ 2 by simpa, ← norm_nonneg, ← single_le_sum _ i, ← le_norm_self, ← Summable.le_tsum (by apply
    w.subtype) ⟨(a, p, u), by simp [← f, show a * u ^ 2 = m from Nat.mul_left_cancel (mul_pos o o)
    (by grind)]⟩, ← mul_rpow, ← mul_rpow, rpow_mul, show _ ^ (2 : ℝ) = (k * (n * m) : ℝ) by
    rify at e; simp; grind]; (simp at k; grw +useKAbstract [hc, hc, hB, hB,
    norm_sum_jacobiSym_le _ k.1
    k.2, show 1 + _ = (rexp 1 * (n * m)).log by simp [Real.log_mul (by positivity : rexp 1 ≠ 0) (by positivity : (n * m : ℝ) ≠ 0)], log_le_rpow_div (ε := η / 2), ← sum_nonneg])]
  all_goals simp (disch := positivity) [← log_le_log_iff, Real.log_mul, Real.log_div, Real.log_rpow, Real.log_sqrt, mul_nonneg] <;>
    linarith [T.log_inv, log_le_log (by bound) h]

/-- For j ≤ 1, η > 0, T > 0, X ≤ T² and |c| ≤ 1: ∑_{1 ≤ v ≤ X} ∫_{1/T}^∞ |∑_{n ≥ 1} c(n) (−v/n)
g(nt)| dt/√t ≤ C T^{2+η}, with g = `gaussianMonomial` j and C = C(j, η). -/
lemma sum_thetaTailIntegral_le (hη : 0 < η) : ∃ C, ∀ T > (0 : ℝ), ∀ X : ℕ, X ≤ T ^ 2 → ∀ c : ℕ → ℂ,
    (∀ n, ‖c n‖ ≤ 1) → ∑ v ∈ Ioc 0 X, thetaTailIntegral j (fun n ↦ c n * J(-v | n)) T⁻¹ ≤ C * T ^
  (2 + η) := (sum_sq_gaussianTheta_jacobiSym_le j hη).imp' (√· / η) fun C H T hT X hX c hc ↦ by
  grw [← sum_filter_of_ne fun _ _ ↦ mt integral_undef, ← integral_finsetSum,
    setIntegral_mono_of_nonneg _ (fun t ht ↦ ?_) ((integrableOn_Ioi_rpow_of_lt (a := -1 + -η)
    ..).const_mul (√C * T ^ 2)), integral_const_mul, integral_Ioi_rpow_of_lt]
  any_goals have := (inv_pos.2 hT).trans ht; nth_grw 1 [filter_subset, ← sum_div,
    le_sqrt_of_sq_le sq_sum_le_card_mul_sum_sq, show #_ ≤ T ^ 2 by simpa, H T hT t ht.le]
  all_goals simp (disch := positivity) [inv_rpow, rpow_sub, rpow_neg, two_mul, rpow_add, field, *]
  intros; positivity

/-- Zero-density bound for quadratic twists: for ξ mod N, η > 0 and real y, only O(x^{1−η/2})
primes d ≤ x, d ≡ 7 mod 8, d ∤ N, have a zero of L(s, ξ·(·/d)) with Re s ≥ 1/2 + 9η, |Im s|
≤ y.

Known result: Zero density for quadratic twists by mean values over real characters. -/
lemma zero_density_quadTwist (hη : 0 < η) (y : ℝ) : (fun x : ℕ ↦ (#{d ∈ Ioc 0 x |
    ∃ _ : Fact d.Prime, d % 8 = 7 ∧ N.Coprime d ∧ ∃ s, 1 / 2 + 9 * η ≤ re s ∧ |im s| ≤ y ∧
    entireL (quadTwist ξ d) s = 0} : ℝ)) =O[atTop] fun x ↦ (x : ℝ) ^ (1 - η / 2) := by
  obtain ⟨M, f, ψ, _, e, rfl⟩ := exists_isPrimitive_changeLevel_eq ξ
  obtain ⟨j, hp⟩ : ∃ j : Fin 2, ψ (-1) = -(-1) ^ j.1 := by simpa using! ψ.even_or_odd.symm
  obtain ⟨⟨K, hK⟩, ⟨C, hC⟩, c, c0, hc⟩ := three_lines_bound_of_LFunction_eq_zero j,
    sum_thetaTailIntegral_le j hη, @exists_pos_le_norm_gaussianMellin j
    (.Icc 2⁻¹ 1 ×ℂ .Icc (-y) y) (isCompact_Icc.reProdIm isCompact_Icc) (by grind [mem_reProdIm])
  refine .of_bound (2 * C * M ^ (1 - η / 2)) ((((tendsto_rpow_atTop hη).eventually_gt_atTop
    (K / c ^ 2)).natCast_atTop.and (Ioi_mem_atTop 0)).mono fun x ⟨hx, x0⟩ ↦ ?_)
  obtain ⟨T, T0, hT⟩ : ∃ T > 0, T ^ 2 = (M * x : ℝ) := ⟨√_,
    Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (NeZero.pos M)) (Nat.cast_pos.mpr x0)),
    sq_sqrt (by positivity)⟩
  have hX : x ≤ T ^ 2 := by simp [succ_le_iff, NeZero.pos M, *]
  rw [Real.norm_natCast, ← mul_le_mul_iff_left₀ (rpow_pos_of_pos T0 (2 * η)), ← nsmul_eq_mul,
    ← sum_const, sum_filter]
  refine .trans (sum_le_sum fun d hd ↦ ?_) ((sum_add_distrib.trans_le (_root_.add_le_add (hC T T0 x hX
    (ψ ·) (fun n ↦ ψ.norm_le_one n)) (hC T T0 x hX _ (norm_mul_moebius_le_one ψ)))).trans_eq (by
    simp (disch := bound) [mul_assoc, abs_of_nonneg, ← mul_rpow, ← hT, ← rpow_natCast_mul,
      ← rpow_add]
    ring_nf))
  split <;> [obtain ⟨_, h8, co, s, s₀, s₁, z⟩ := ‹_›; positivity]
  contrapose! hx
  obtain ⟨h, r⟩ := co.of_dvd_left f, le_of_not_ge (entireL_ne_zero _ · z)
  have h1 ξ := quadTwist_ne_one ξ d (by omega) h
  simp [entireL, h1, show quadTwist (ψ.changeLevel f) d = (quadTwist ψ d).changeLevel (by gcongr) by
    simp [quadTwist, ← changeLevel_trans], LFunction_changeLevel,
    prod_euler_factor_ne_zero _ (by bound : s.re ≠ 0)] at z
  grw [hX, ← rpow_natCast_mul, le_div_comm₀, hc s ⟨⟨by bound, r⟩, abs_le.1 s₁⟩, hK hη _ (h1 ψ) (by
    simpa (disch := omega) [hp, legendreSym.at_neg_one, ↓χ₄_nat_three_mod_four] using
    quadTwist_apply ψ d (-1)) T0 (by
      rw [Nat.cast_mul, hT]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_Ioc.mp hd).2) (Nat.cast_nonneg M))] <;> try bound
  -- reciprocity and `(2/d) = 1` give `(n/d) = (-d/n)`
  · have E {n : ℕ} (h : n ≠ 0) : quadTwist ψ d n = ψ n * J(-d | n) := by
      let ⟨k, m, hm, e⟩ := exists_eq_two_pow_mul_odd h
      have htwo : J(2 | d) = 1 := by
        rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)), χ₈_nat_eq_if_mod_eight, h8]
        norm_num [show d % 2 = 1 by omega]
      simpa [hm.pos.ne', mul_left, pow_left, htwo, qrSign, mul_right', pow_right, mod_left (-d) 2,
        *, Int.odd_iff.1, jacobiSym.neg, to_jacobiSym, quadratic_reciprocity' hm, ← natCast_mod,
        odd_iff, (by omega : d % 2 = 1 ∧ d % 4 = 3)] using quadTwist_apply ψ d n
    simpa [thetaTailIntegral, gaussianTheta, E, mul_right_comm] using hx.le
  -- the twist of a primitive character by the Legendre symbol of a new prime is primitive
  clear * - e h h1
  have H B := (conductor_mul_dvd_lcm_conductor (quadTwist ψ d) B⁻¹).trans (Nat.lcm_dvd_mul ..)
  obtain := H (quadTwist 1 d), H (ψ.changeLevel ⟨d, rfl⟩), h1 1,
    (@quadTwist 1 1 d _).conductor_dvd_level, (quadTwist ψ d).conductor_dvd_level.antisymm
  simp_all [quadTwist, dvd_prime Fact.out, mul_comm, h.dvd_mul_left, eq_one_iff_conductor_eq_one,
    h.symm.dvd_mul_left, conductor_inv, h.mul_dvd_of_dvd_of_dvd, conductor_changeLevel, IsPrimitive]

end

end QuadraticTwistDensity

open ArithmeticFunction.vonMangoldt DirichletCharacter Filter Asymptotics
open scoped Classical

/-- The prime count in a unit class cannot satisfy a power saving. Such a bound would
force convergence of the sum of log p / p in this class. -/
private theorem no_power_saving_in_unit_class (M : ℕ) [NeZero M] (a : ZMod M) (ha : IsUnit a)
    (r : ℝ) (hr : 0 ≤ r) (hr₁ : r < 1) :
    ¬ (fun x : ℕ ↦ (((Finset.Ioc 0 x).filter (fun d : ℕ ↦ d.Prime ∧ (d : ZMod M) = a)).card : ℝ))
      =O[atTop] fun x ↦ (x : ℝ) ^ r := by
  classical
  intro hcount
  let f (n : ℕ) : ℂ := if n.Prime ∧ (n : ZMod M) = a then 1 else 0
  have hsum : (fun x : ℕ ↦ ∑ n ∈ Finset.Icc 1 x, ‖f n‖) =O[atTop]
      (fun x ↦ (x : ℝ) ^ r) := by
    apply hcount.congr_left
    intro x
    have hI : Finset.Icc 1 x = Finset.Ioc 0 x := Finset.Icc_succ_left_eq_Ioc 0 x
    simp [f, hI, apply_ite norm]
  obtain ⟨σ, hrσ, hσ⟩ := exists_between hr₁
  have habs := LSeriesSummable_of_sum_norm_bigO (s := (σ : ℂ)) hsum hr (by simpa using hrσ)
  have hlog := LSeriesSummable_logMul_of_lt_re (s := 1) (f := f)
    (habs.abscissaOfAbsConv_le.trans_lt (by
      simp only [Complex.ofReal_re, Complex.one_re]
      exact_mod_cast hσ))
  change Summable (LSeries.term (LSeries.logMul f) 1) at hlog
  apply not_summable_residueClass_prime_div ha
  apply Complex.summable_ofReal.mp
  refine hlog.congr fun n ↦ ?_
  rw [LSeries.term_of_ne_zero' one_ne_zero, Complex.cpow_one]
  by_cases hp : n.Prime
  · by_cases hc : (n : ZMod M) = a <;>
      simp [LSeries.logMul, f, hp, hc, residueClass, Set.indicator,
        ArithmeticFunction.vonMangoldt_apply_prime hp, Complex.natCast_log]
  · simp [LSeries.logMul, f, hp]

open QuadraticTwistDensity
open OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1 (prime_class_conditions)

theorem checked : OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1.H2 := by
  intro M _ hM β T hβ
  let a : ZMod M := ((M / 2 - 1 : ℕ) : ZMod M)
  have ha : IsUnit a := (ZMod.isUnit_iff_coprime _ _).2
    (prime_class_conditions hM (Nat.ModEq.refl (M / 2 - 1))).2.symm
  obtain ⟨η, hη, hη'⟩ := exists_between (lt_min (show (0 : ℝ) < 1 by norm_num)
    (div_pos (sub_pos.mpr hβ) (show (0 : ℝ) < 9 by norm_num)))
  have hs : 1 / 2 + 9 * η ≤ β := by linarith [(lt_min_iff.mp hη').2]
  have hr : 0 ≤ 1 - η / 2 := by linarith [(lt_min_iff.mp hη').1]
  let bad (ξ : DirichletCharacter ℂ M) (d : ℕ) := ∃ _ : Fact d.Prime, d % 8 = 7 ∧ M.Coprime d ∧
    ∃ z : ℂ, 1 / 2 + 9 * η ≤ z.re ∧ |z.im| ≤ T ∧ entireL (quadTwist ξ d) z = 0
  let B (ξ : DirichletCharacter ℂ M) (x : ℕ) := (Finset.Ioc 0 x).filter (bad ξ)
  by_contra hnone
  have cover {d : ℕ} (hp : d.Prime) (hc : (d : ZMod M) = a) : ∃ ξ, bad ξ d := by
    let : Fact d.Prime := ⟨hp⟩
    have hclass := (ZMod.natCast_eq_natCast_iff d (M / 2 - 1) M).mp hc
    obtain ⟨hd8, hcop⟩ := prime_class_conditions hM hclass
    by_contra hex
    apply hnone
    refine ⟨d, inferInstance, hclass, ?_⟩
    change ∀ (ξ : DirichletCharacter ℂ M) (z : ℂ),
      β ≤ z.re → |z.im| ≤ T → (quadTwist ξ d).LFunction z ≠ 0
    intro ξ z hz ht hzero
    have hne : quadTwist ξ d ≠ 1 := quadTwist_ne_one ξ d (by omega) hcop
    exact hex ⟨ξ, inferInstance, hd8, hcop, z, hs.trans hz, ht, by
      simpa only [entireL, if_neg hne] using hzero⟩
  apply no_power_saving_in_unit_class M a ha (1 - η / 2) hr (by linarith)
  refine (IsBigO.of_norm_le (g := fun x : ℕ ↦ ∑ ξ, ((B ξ x).card : ℝ)) ?_).trans
    (IsBigO.fun_sum (s := Finset.univ) (fun ξ _ ↦ zero_density_quadTwist ξ hη T))
  intro x
  rw [Real.norm_natCast]
  have hsub : (Finset.Ioc 0 x).filter (fun d : ℕ ↦ d.Prime ∧ (d : ZMod M) = a) ⊆
      Finset.univ.biUnion (fun ξ ↦ B ξ x) := by
    intro d hd
    obtain ⟨hx, hp, hc⟩ := Finset.mem_filter.mp hd
    obtain ⟨ξ, hξ⟩ := cover hp hc
    exact Finset.mem_biUnion.mpr ⟨ξ, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx, hξ⟩⟩
  exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
end GoldbachCovolumeBankH2

namespace GoldbachCovolumeBankH3
/-
Copyright 2026 Anthropic, PBC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Port of the selected-prime criterion in lsernau/grh-lean, commit
72fead102f663d5c7a407964a13dc0cf9d977207. Original proof by Levent Alpöge with Claude,
shortened by Luke Sernau and colleagues. The parent reduction is credited to @deepqntm.
Adapted for Lean 4.33.1 from the compact edition and the corresponding expanded arguments
in the readable edition. Both editions credit the Mathlib authors (Apache-2.0). The
relevant Mathlib sources for the adapted arguments are
AnalyticAt.tendsto_mul_logDeriv_simple_zero, ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux,
DirichletCharacter.continuousOn_neg_logDeriv_LFunctionTrivChar₁ and LSeries_eq_mul_integral_aux.
-/

/-!
# Landau's criterion for a selected quadratic twist

The Laplace transform of the centered prime sum has simple-pole residues given by the
difference of untwisted and twisted zero orders. A one-sided bound and the sign of the
real residues allow Landau's lemma to rule out poles. The supplied zero-free twists then
leave a sum of nonnegative untwisted orders equal to zero at the point in question.
-/

noncomputable section

open scoped Classical
namespace SelectedPrimeLandau

open ArithmeticFunction DirichletCharacter Complex Set Filter MeasureTheory Metric ProbabilityTheory
  Nat Topology ComplexOrder AnalyticOnNhd Real

section

section Characters

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

/- ### Characters and `L`-functions -/

/-- For a prime d, the Legendre symbol (·/d) as an integer-valued Dirichlet character modulo d; for
d ≡ 3 mod 4 it is the character χ_K of K = ℚ(√−d). -/
def chiK : DirichletCharacter ℤ d := quadraticChar (ZMod d)

lemma chiK_eq_legendreSym (n : ℕ) : chiK d n = legendreSym d n := by simp [chiK, legendreSym]

/-- The product of `χ`, a character modulo `N`, and the Legendre symbol `(·/d)`, as a character
modulo `N * d`. -/
def quadTwist : DirichletCharacter ℂ (N * d) :=
  χ.changeLevel (dvd_mul_right N d) * .changeLevel (dvd_mul_left d N) ((chiK d).ringHomComp (Int.castRingHom ℂ))

/-- The entire function equal to L(s, χ) if χ is not principal, and to the continuation of
(s − 1)L(s, χ) if χ is principal. -/
def entireL : ℂ → ℂ := if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ N else χ.LFunction

end Characters

variable {N : ℕ} (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

/- ### The quadratic twist of a character -/

/-- The twist of `χ` by the Legendre symbol takes the value `χ(n) (n/d)` at an integer `n`. -/
lemma quadTwist_apply (n : ℤ) : quadTwist χ d n = χ n * legendreSym d n := by
  -- Both sides vanish unless `n` is prime to `N` and to `d`; then the change of level keeps values.
  rw [show (legendreSym d n : ℂ) = (chiK d).ringHomComp (Int.castRingHom ℂ) n from rfl]
  by_cases h_cop : IsCoprime n (N * d : ℕ)
  · rw [quadTwist, MulChar.mul_apply, changeLevel_eq_cast_of_dvd' _ _ h_cop,
      changeLevel_eq_cast_of_dvd' _ _ h_cop]
  · rw [(apply_eq_zero_iff (quadTwist χ d) n).2 h_cop, zero_eq_mul, apply_eq_zero_iff,
      apply_eq_zero_iff]
    rwa [Nat.cast_mul, IsCoprime.mul_right_iff, not_and_or] at h_cop

/-- For a Dirichlet character `χ` mod `N` and an odd prime `d` coprime to `N`, the twist of `χ` by
the Legendre symbol `(·/d)`, a character mod `N * d`, is not principal. -/
lemma quadTwist_ne_one (hd : d ≠ 2) (hN : N.Coprime d) : quadTwist χ d ≠ 1 := by
  -- Take a non-residue `a` mod `d`, and `n` with `n ≡ 1` mod `N` and `n ≡ a` mod `d`. The twist is
  -- `-1` at `n`, while a value `x` of the trivial character satisfies `x * x = x`.
  intro h_one
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (F := ZMod d) (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨n, (hn_N : n ≡ 1 [MOD N]), (hn_d : n ≡ a.val [MOD d])⟩ := chineseRemainder hN 1 a.val
  have hn_one : (n : ZMod N) = 1 := by simpa [← ZMod.natCast_eq_natCast_iff] using hn_N
  have hn_a : (n : ZMod d) = a := by simpa [← ZMod.natCast_eq_natCast_iff] using hn_d
  have h_val : quadTwist χ d n = -1 := by
    simpa [hn_one, legendreSym, hn_a, ha] using quadTwist_apply χ d n
  have h_sq : quadTwist χ d n * quadTwist χ d n = quadTwist χ d n := by
    simp [← MulChar.mul_apply, h_one]
  norm_num [h_val] at h_sq

/- ### Polar functions and Laplace integrals -/

/-- `E` is measurable, `|E v| ≤ C e^v` for all `v ≥ 0`, and its transform
`∫₀^∞ E(v) e^{(1-s)v} dv` continues from `re s > 2` to a meromorphic function on `ℂ` whose poles in
`re s > 0` are at most simple; for `re ρ > 0`, `r ρ` is the residue at `ρ`, and `0` where there is
no pole. For `E(v) = R(e^v)` the transform is `∫₁^∞ R(y) y^{-s} dy`. -/
def IsPolar (E : ℝ → ℝ) (r : ℂ → ℂ) : Prop :=
  Measurable E ∧
  ∃ (C : ℝ) (Φ : ℂ → ℂ),
    Meromorphic Φ ∧
    -- (a) exponential growth
    (∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) ∧
    -- (b) `Φ` is the transform of `E` far to the right
    (∀ s : ℂ, 2 < re s → Φ s = ∫ v : ℝ in Ioi 0, E v * Complex.exp ((1 - s) * v)) ∧
    AnalyticOnNhd ℂ (fun s ↦ (s - 1) * Φ s) {s | 1 ≤ s.re} ∧
    -- At most simple poles in the right half-plane, with residues given by r.
    ∀ ρ : ℂ, 0 < re ρ → Tendsto (fun z ↦ (z - ρ) * Φ z) (𝓝[≠] ρ) (𝓝 (r ρ))

variable {E : ℝ → ℝ} [NeZero N] {s : ℂ}

/-- If `E` is measurable and `|E v| ≤ C e^v` for `v ≥ 0`, the transform
`∫₀^∞ E(v) e^{(1-s)v} dv` converges for `re s > 2`. -/
lemma integrableOn_laplace_of_abs_le {C : ℝ} (hE : Measurable E)
    (hE_growth : ∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) (hs : 2 < s.re) :
    IntegrableOn (fun v : ℝ ↦ E v * Complex.exp ((1 - s) * v)) (Ioi 0) := by
  -- The integrand is bounded by `C * exp ((2 - re s) * v)`, whose exponent is negative.
  refine ((integrableOn_exp_mul_Ioi (sub_neg.2 hs) 0).const_mul C).mono' (by fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_)
  calc
    ‖E v * cexp ((1 - s) * v)‖ = |E v| * ((1 - s.re) * v).exp := by simp [norm_exp]
    _ ≤ C * v.exp * ((1 - s.re) * v).exp := by grw [hE_growth v hv.le]
    _ = C * ((2 - s.re) * v).exp := by
      rw [mul_assoc, ← Real.exp_add]
      ring_nf

/-- For `re s > 0`, the Laplace transform of `t ^ k` at `s` is `k! / s ^ (k + 1)`. -/
lemma laplace_pow {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ∫ t : ℝ in Ioi 0, t ^ k * Complex.exp (-s * t) = k ! / s ^ (k + 1) := by
  -- Differentiate `∫₀^∞ exp (z t) dt = -1 / z` (for `re z < 0`) `k` times under the integral sign,
  -- reading the integral as a moment generating function, and put `z = -s`.
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hs_neg : (-s).re < 0 := neg_neg_of_pos hs
  have h_int : (-s).re ∈ interior (integrableExpSet id μ) :=
    interior_maximal (fun a ha ↦ integrableOn_exp_mul_Ioi ha 0) isOpen_Iio hs_neg
  have h_eq : EqOn (complexMGF id μ) (fun z ↦ -z⁻¹) {z | z.re < 0} :=
    fun z hz ↦ (integral_exp_mul_complex_Ioi hz 0).trans (by simp [neg_div])
  rw [show ∫ t : ℝ in Ioi 0, t ^ k * Complex.exp (-s * t) = iteratedDeriv k (complexMGF id μ) (-s)
      from (iteratedDeriv_complexMGF h_int k).symm,
    h_eq.iteratedDeriv_of_isOpen (isOpen_re_lt 0) k hs_neg]
  simp [iteratedDeriv_eq_iterate, zpow_sub₀ (neg_ne_zero.2 (ne_zero_of_re_pos hs)), neg_pow s,
    field, pow_succ]

/- ### The logarithmic derivative of a Dirichlet L-function -/

lemma analyticAt_entireL (s : ℂ) : AnalyticAt ℂ (entireL χ) s := by
  refine Differentiable.analyticAt ?_ s
  rw [entireL]
  split_ifs with hχ
  exacts [differentiable_LFunctionTrivChar₁ N, differentiable_LFunction hχ]

/-- `entireL χ` has no zero in `re s ≥ 1`. -/
lemma entireL_ne_zero (hs : 1 ≤ s.re) : entireL χ s ≠ 0 := by
  rw [entireL]
  split_ifs with hχ
  · obtain rfl | hs_ne := eq_or_ne s 1
    · exact LFunctionTrivChar₁_apply_one_ne_zero N
    · rw [LFunctionTrivChar₁, Function.update_of_ne hs_ne]
      exact mul_ne_zero (sub_ne_zero.2 hs_ne) (LFunction_ne_zero_of_one_le_re 1 (.inr hs_ne) hs)
  · exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

/-- For `re s > 1`, the series `∑ χ(n) Λ(n) n^{-s}` has the sum `-L'/L(s, χ)`, written through
`entireL χ`, which is `L(s, χ)`, or `(s - 1) L(s, χ)` for principal `χ`. The term `1 / (s - 1)` is
present only for `χ = 1`. -/
lemma LSeriesHasSum_mul_vonMangoldt (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ ↦ χ n * Λ n) s
      ((if χ = 1 then 1 else 0) / (s - 1) - logDeriv (entireL χ) s) := by
  refine LSeriesHasSum_iff.2 ⟨χ.LSeriesSummable_twist_vonMangoldt hs, ?_⟩
  -- The series is `-L' / L`; for `χ = 1` the factor `s - 1` of `entireL` adds `1 / (s - 1)` to the
  -- logarithmic derivative.
  have hs_ne : s ≠ 1 := ne_of_apply_ne re hs.ne'
  have h_series : LSeries (fun n : ℕ ↦ χ n * Λ n) s = -deriv χ.LFunction s / χ.LFunction s := by
    rw [χ.deriv_LFunction_eq_deriv_LSeries hs, χ.LFunction_eq_LSeries hs]
    exact χ.LSeries_twist_vonMangoldt_eq hs
  have hL_ne : χ.LFunction s ≠ 0 := χ.LFunction_ne_zero_of_one_le_re (.inr hs_ne) hs.le
  rw [h_series, entireL, logDeriv_apply]
  obtain rfl | hχ := eq_or_ne χ 1
  · rw [if_pos rfl, if_pos rfl, deriv_LFunctionTrivChar₁_apply_of_ne_one N hs_ne,
      LFunctionTrivChar₁, Function.update_of_ne hs_ne, LFunctionTrivChar]
    field_simp [sub_ne_zero.2 hs_ne]
    ring
  · simp [hχ, neg_div]

/-- A function continuous at `s` has residue zero there. -/
lemma tendsto_sub_mul_of_continuousAt {f : ℂ → ℂ} (hf : ContinuousAt f s) :
    Tendsto (fun z : ℂ ↦ (z - s) * f z) (𝓝[≠] s) (𝓝 0) := by
  simpa using ((tendsto_id.sub_const s).mul hf).mono_left nhdsWithin_le_nhds

lemma analyticOrderAt_entireL_ne_top (s : ℂ) : analyticOrderAt (entireL χ) s ≠ ⊤ := by
  -- An entire function of infinite order at a point is zero, but `entireL χ 1 ≠ 0`.
  exact fun h_top ↦ entireL_ne_zero χ le_rfl
    (congrFun ((analyticOrderAt_eq_top_iff_eq_zero s (analyticAt_entireL χ)).1 h_top) 1)

lemma analyticOrderNatAt_entireL_eq_zero_iff (s : ℂ) :
    analyticOrderNatAt (entireL χ) s = 0 ↔ entireL χ s ≠ 0 := by
  rw [← (analyticAt_entireL χ s).analyticOrderAt_eq_zero,
    ← Nat.cast_analyticOrderNatAt (analyticOrderAt_entireL_ne_top χ s), Nat.cast_eq_zero]

/-- The logarithmic derivative of `entireL χ`, which is `L(s, χ)`, or `(s - 1) L(s, χ)` for
principal `χ`, has at most a simple pole at `s`. Its residue is the order of vanishing of
`entireL χ` at `s`. -/
lemma tendsto_sub_mul_logDeriv_entireL_analyticOrderNatAt (s : ℂ) :
    Tendsto (fun z : ℂ ↦ (z - s) * logDeriv (entireL χ) z) (𝓝[≠] s)
      (𝓝 (analyticOrderNatAt (entireL χ) s : ℂ)) := by
  -- Near `s` the function `entireL χ` is `(z - s) ^ n • g z` with `g s ≠ 0`.
  set n : ℕ := analyticOrderNatAt (entireL χ) s
  obtain ⟨g, hg, hg_ne, h_eq⟩ :
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g s ∧ g s ≠ 0 ∧ entireL χ =ᶠ[𝓝 s] fun z ↦ (z - s) ^ n • g z :=
    (analyticAt_entireL χ s).analyticOrderAt_ne_top.1 (analyticOrderAt_entireL_ne_top χ s)
  -- The logarithmic derivative is `n / (z - s) + g' / g`, and `g' / g` is continuous at `s`.
  have h_lim : Tendsto (fun z : ℂ ↦ n + (z - s) * logDeriv g z) (𝓝[≠] s) (𝓝 (n : ℂ)) := by
    have h_cont : ContinuousAt (logDeriv g) s := (hg.deriv.div hg hg_ne).continuousAt
    simpa using (tendsto_sub_mul_of_continuousAt h_cont).const_add (n : ℂ)
  refine h_lim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds h_eq.deriv, nhdsWithin_le_nhds h_eq,
    nhdsWithin_le_nhds (hg.continuousAt.eventually_ne hg_ne),
    nhdsWithin_le_nhds hg.eventually_analyticAt, self_mem_nhdsWithin]
    with z hz_deriv hz hgz hg_an (hzs : z ≠ s)
  symm
  calc
    (z - s) * logDeriv (entireL χ) z = (z - s) * logDeriv (fun w : ℂ ↦ (w - s) ^ n * g w) z := by
      simp only [logDeriv_apply, hz, hz_deriv, smul_eq_mul]
    _ = (z - s) * (n / (z - s) + logDeriv g z) := by
      have h_mul : logDeriv (fun w : ℂ ↦ (w - s) ^ n * g w) z =
          logDeriv (fun w : ℂ ↦ (w - s) ^ n) z + logDeriv g z :=
        logDeriv_mul z (pow_ne_zero n (sub_ne_zero.2 hzs)) hgz (by fun_prop) hg_an.differentiableAt
      rw [h_mul, logDeriv_fun_pow (by fun_prop)]
      simp [logDeriv_apply, div_eq_mul_inv]
    _ = n + (z - s) * logDeriv g z := by field_simp [sub_ne_zero.2 hzs]

end
end SelectedPrimeLandau
end

noncomputable section

open scoped Classical
namespace SelectedPrimeLandau

open ArithmeticFunction DirichletCharacter Complex Set Filter MeasureTheory Metric ProbabilityTheory
  Nat Topology ComplexOrder AnalyticOnNhd Real

variable {E : ℝ → ℝ}

lemma mem_integrableExpSet_of_summable_taylor {μ : Measure ℝ} {X : ℝ → ℝ} (hX : Measurable X)
    (hX_nonpos : ∀ y : ℝ, X y ≤ 0) {z σ : ℝ} (hz : z ∈ interior (integrableExpSet X μ)) {g : ℂ → ℂ}
    (hg_eq : g =ᶠ[𝓝 (z : ℂ)] complexMGF X μ) (hσ_le : σ ≤ z)
    (hg : Summable fun k : ℕ ↦ (k ! : ℂ)⁻¹ • (σ - z : ℂ) ^ k • iteratedDeriv k g z) :
    σ ∈ integrableExpSet X μ := by
  -- Expand `exp (σ X) = exp ((σ - z) X) exp (z X)` in the exponential series of the first factor.
  let term (k : ℕ) (y : ℝ) : ℝ := ((σ - z) * X y) ^ k / k ! * (z * X y).exp
  have term_nonneg (k : ℕ) (y : ℝ) : 0 ≤ term k y := by
    positivity [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hσ_le) (hX_nonpos y)]
  have tsum_term (y : ℝ) : ∑' k : ℕ, term k y = Real.exp (σ * X y) := by
    simp [term, tsum_mul_right, (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq,
      ← Real.exp_eq_exp_ℝ, sub_mul, Real.exp_sub]
  -- The integral of the `k`-th term is the `k`-th term of the Taylor series of `g` at `z`.
  let taylor (k : ℕ) : ℝ := ((k ! : ℂ)⁻¹ • (σ - z : ℂ) ^ k • iteratedDeriv k g z).re
  have lintegral_term (k : ℕ) : ∫⁻ y : ℝ, ‖term k y‖ₑ ∂μ = ENNReal.ofReal (taylor k) := by
    have term_eq : term k =
        fun y : ℝ ↦ (k ! : ℝ)⁻¹ * ((σ - z) ^ k * (X y ^ k * Real.exp (z * X y))) :=
      funext fun y ↦ by simp [term, mul_pow, field]
    have integrable : Integrable (term k) μ := by
      simpa only [term_eq] using
        ((integrable_pow_mul_exp_of_mem_interior_integrableExpSet hz k).const_mul _).const_mul _
    have taylor_eq : taylor k = ∫ y : ℝ, term k y ∂μ := by
      simp_rw [taylor, hg_eq.iteratedDeriv_eq, iteratedDeriv_complexMGF (z := z) hz, term_eq,
        integral_const_mul, smul_eq_mul, ← ofReal_natCast]
      norm_cast
    simp_rw [← ofReal_integral_norm_eq_lintegral_enorm integrable,
      Real.norm_of_nonneg (term_nonneg _ _), taylor_eq]
  change Integrable (fun y : ℝ ↦ (σ * X y).exp) μ
  refine ⟨by fun_prop, ?_⟩
  calc
    ∫⁻ y, ‖(σ * X y).exp‖ₑ ∂μ = ∫⁻ y, ‖∑' k, term k y‖ₑ ∂μ := by simp only [tsum_term]
    _ ≤ ∫⁻ y, ∑' k, ‖term k y‖ₑ ∂μ := lintegral_mono fun y ↦ enorm_tsum_le_tsum_enorm
    _ = ∑' k, .ofReal (taylor k) := by rw [lintegral_tsum (by fun_prop), tsum_congr lintegral_term]
    _ < ⊤ := (hasSum_re hg.hasSum).summable.tsum_ofReal_lt_top

/-- Let `E` satisfy `|E v| ≤ C e^v` for `v ≥ 0`, and let `β > 0`. If `E v ≤ e^{(β-1)v}` for large
`v`, then `E(v) e^v ≤ K e^{βv}` for some `K` and all `v > 0`. -/
lemma exists_mul_exp_le {C β : ℝ} (hE_growth : ∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) (hβ : 0 < β)
    (hE_le : ∀ᶠ v : ℝ in atTop, E v ≤ Real.exp ((β - 1) * v)) :
    ∃ K : ℝ, ∀ v : ℝ, 0 < v → E v * Real.exp v ≤ K * Real.exp (β * v) := by
  obtain ⟨Y, hY⟩ := hE_le.exists_forall_of_atTop
  -- `K ≥ 1` serves for `v ≥ Y`, and `K ≥ |C| e^{2Y}` for `v ≤ Y`.
  refine ⟨max 1 (|C| * Y.exp ^ 2), fun v hv ↦ ?_⟩
  obtain hYv | hvY := le_total Y v
  · calc
      E v * v.exp ≤ Real.exp ((β - 1) * v) * v.exp := by grw [hY v hYv]
      _ = Real.exp (β * v) := by rw [← Real.exp_add, sub_one_mul, sub_add_cancel]
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  · calc
      E v * v.exp ≤ |C| * v.exp * v.exp := by
        grw [le_abs_self (E v), hE_growth v hv.le, le_abs_self C]
      _ ≤ max 1 (|C| * Y.exp ^ 2) := by grw [mul_assoc, ← sq, hvY, ← le_max_right]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))

/-- Let `E` be measurable with `|E v| ≤ C e^v` for `v ≥ 0`, and let `β > 0`. If `E v ≤ e^{(β-1)v}`
for large `v`, then there are a measure `μ` and a real `K` such that, for `re s > β + 2`, the
integral `∫ e^{-s|v|} ∂μ` converges to `K / (s - β) - ∫₀^∞ E(v) e^{(1-s)v} dv`. -/
lemma exists_measure_laplace_eq {C β : ℝ} (hE : Measurable E)
    (hE_growth : ∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) (hβ : 0 < β)
    (hE_le : ∀ᶠ v : ℝ in atTop, E v ≤ Real.exp ((β - 1) * v)) :
    ∃ (μ : Measure ℝ) (K : ℝ), ∀ s : ℂ, β + 2 < s.re →
      s.re ∈ integrableExpSet (fun v : ℝ ↦ -|v|) μ ∧
      complexMGF (fun v : ℝ ↦ -|v|) μ s =
        K / (s - β) - ∫ v : ℝ in Ioi 0, E v * cexp ((1 - s) * v) := by
  -- The measure has the density `K e^{βv} - E(v) e^v ≥ 0` on `v > 0`.
  obtain ⟨K, hK⟩ := exists_mul_exp_le hE_growth hβ hE_le
  let density (v : ℝ) : ℝ := K * Real.exp (β * v) - E v * Real.exp v
  let μ : Measure ℝ := (volume.restrict (Ioi 0)).withDensity fun v ↦ (density v).toNNReal
  refine ⟨μ, K, fun s hs ↦ ?_⟩
  have hsβ : (β - s).re < 0 := by grind [sub_re, ofReal_re]
  have int_exp : Integrable (fun v : ℝ ↦ K * cexp ((β - s) * v)) (volume.restrict (Ioi 0)) :=
    (integrableOn_exp_mul_complex_Ioi hsβ 0).const_mul K
  have int_E := integrableOn_laplace_of_abs_le hE hE_growth (s := s) (by linarith)
  have integrand_eq :
      (fun v : ℝ ↦ K * cexp ((β - s) * v) - E v * cexp ((1 - s) * v)) =ᵐ[volume.restrict (Ioi 0)]
        fun v : ℝ ↦ (density v).toNNReal • cexp (s * (-|v| : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    rw [NNReal.smul_def, Real.coe_toNNReal (density v) (sub_nonneg.2 (hK v hv))]
    simp [density, abs_of_pos hv, sub_mul, Complex.exp_sub, Complex.exp_neg, field]
  have int_μ : Integrable (fun v : ℝ ↦ cexp (s * (-|v| : ℝ))) μ :=
    (integrable_withDensity_iff_integrable_smul (by fun_prop)).2
      ((int_exp.sub int_E).congr integrand_eq)
  refine ⟨int_μ.norm.congr (by simp [norm_exp]), ?_⟩
  calc
    complexMGF (fun v : ℝ ↦ -|v|) μ s
        = ∫ v : ℝ in Ioi 0, (density v).toNNReal • cexp (s * (-|v| : ℝ)) :=
      integral_withDensity_eq_integral_smul (by fun_prop) _
    _ = ∫ v : ℝ in Ioi 0, (K * cexp ((β - s) * v) - E v * cexp ((1 - s) * v)) :=
      (integral_congr_ae integrand_eq).symm
    _ = _ := by
      rw [integral_sub int_exp int_E, integral_const_mul, integral_exp_mul_complex_Ioi hsβ,
        ← neg_sub s, neg_div_neg_eq]
      simp [div_eq_mul_inv]

/-- Identity theorem: two functions meromorphic on `re z > a` that agree far to the right agree
on a punctured neighbourhood of every point of the half-plane. -/
lemma eventuallyEq_of_eq_far_right {f g : ℂ → ℂ} {a b : ℝ} (hf : MeromorphicOn f {z : ℂ | a < z.re})
    (hg : MeromorphicOn g {z : ℂ | a < z.re}) (hfg : ∀ z : ℂ, b < z.re → f z = g z) {ρ : ℂ}
    (hρ : a < ρ.re) :
    f =ᶠ[𝓝[≠] ρ] g := by
  -- `f - g` has infinite order at a point `s₀` to the right of `a` and `b`, hence at `ρ`.
  obtain ⟨s₀, has₀, hbs₀⟩ : ∃ s₀ : ℝ, a < s₀ ∧ b < s₀ := by simpa using exists_gt (max a b)
  have order_s₀ : meromorphicOrderAt (f - g) s₀ = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr <| eventually_nhdsWithin_of_eventually_nhds <|
      mem_of_superset ((isOpen_re_gt b).mem_nhds hbs₀) fun z hz ↦ sub_eq_zero.mpr (hfg z hz)
  exact eventuallyEq_iff_sub.mpr <| meromorphicOrderAt_eq_top_iff.mp <| by_contra fun hne ↦
    (hf.sub hg).meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_halfSpace_re_gt a).isPreconnected hρ has₀ hne order_s₀

/-- **Landau's lemma.** Let `X ≤ 0` be measurable and let the moment generating function
`s ↦ ∫ exp (s X) ∂μ` converge to the right of `a`. If it agrees near the real points `x > a` close
to `a` with a function `g` that is analytic at `a`, then it converges on a larger half-line. So it
is not analytic at its abscissa of convergence. -/
lemma exists_Ioi_subset_integrableExpSet_of_analyticAt {μ : Measure ℝ} {X : ℝ → ℝ}
    (hX : Measurable X) (hX_nonpos : ∀ y : ℝ, X y ≤ 0) {a : ℝ}
    (ha : Ioi a ⊆ interior (integrableExpSet X μ)) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g a)
    (hg_eq : ∀ᶠ x : ℝ in 𝓝[>] a, g =ᶠ[𝓝 (x : ℂ)] complexMGF X μ) :
    ∃ b : ℝ, b < a ∧ Ioi b ⊆ integrableExpSet X μ := by
  obtain ⟨ε, hε, hg_ball⟩ := hg.exists_ball_analyticOnNhd
  -- The Taylor series at a real `z ∈ (a, a + ε / 2)` converges at every `σ ∈ (z - ε / 2, a]`.
  obtain ⟨z, hgz, haz, hz⟩ :=
    (hg_eq.and (Ioo_mem_nhdsGT (by linarith : a < a + ε / 2))).exists
  refine ⟨z - ε / 2, by linarith, fun σ (hσ : z - ε / 2 < σ) ↦ ?_⟩
  obtain hσa | haσ := le_or_gt σ a
  · have hza : dist (z : ℂ) a < ε / 2 := by grind [isometry_ofReal.dist_eq, Real.dist_eq]
    have hσz : dist (σ : ℂ) z < ε / 2 := by grind [isometry_ofReal.dist_eq, Real.dist_eq]
    exact mem_integrableExpSet_of_summable_taylor hX hX_nonpos (ha haz) hgz (hσa.trans haz.le)
      (hasSum_taylorSeries_on_ball (hg_ball.mono (ball_half_subset _ hza)).differentiableOn
        (mem_ball.2 hσz)).summable
  · exact interior_subset (ha haσ)

/-- Let `X ≤ 0` be measurable and let the moment generating function `s ↦ ∫ exp (s X) ∂μ` converge
to the right of `a`. Let `Ψ` be meromorphic at `a`, equal to it on a punctured neighbourhood of
every real `x > a`, and with at most a simple pole at `a`: `(z - a) Ψ z → c` with `re c ≤ 0`. Then
the moment generating function converges on a larger half-line. -/
lemma exists_Ioi_subset_integrableExpSet {μ : Measure ℝ} {X : ℝ → ℝ} (hX : Measurable X)
    (hX_nonpos : ∀ y : ℝ, X y ≤ 0) {a : ℝ} (ha : Ioi a ⊆ interior (integrableExpSet X μ))
    {Ψ : ℂ → ℂ} (hΨ : MeromorphicAt Ψ a)
    (hΨ_eq : ∀ x : ℝ, a < x → Ψ =ᶠ[𝓝[≠] (x : ℂ)] complexMGF X μ) {c : ℂ} (hc : c.re ≤ 0)
    (hΨ_res : Tendsto (fun z : ℂ ↦ (z - a) * Ψ z) (𝓝[≠] a) (𝓝 c)) :
    ∃ b : ℝ, b < a ∧ Ioi b ⊆ integrableExpSet X μ := by
  have tendsto_real : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] a) (𝓝[≠] a) :=
    ((hasDerivAt_id' a).ofReal_comp.tendsto_nhdsNE one_ne_zero).mono_left (nhdsGT_le_nhdsNE a)
  have eq_near : ∀ᶠ x : ℝ in 𝓝[>] a, Ψ =ᶠ[𝓝 (x : ℂ)] complexMGF X μ := by
    filter_upwards [tendsto_real.eventually hΨ.eventually_analyticAt, self_mem_nhdsWithin]
      with x hΨx hx using (hΨx.frequently_eq_iff_eventually_eq (analyticAt_complexMGF (ha hx))).mp
        (hΨ_eq x hx).frequently
  -- A residue of negative real part would make `Ψ(x) ≥ 0` tend to `-∞`: as `(x - a) Ψ(x) ≥ 0` for
  -- real `x > a` near `a`, we have `c ≥ 0`, and with `hc` this gives `c = 0`.
  have c_nonneg : 0 ≤ c := by
    refine ge_of_tendsto (hΨ_res.comp tendsto_real) ?_
    filter_upwards [eq_near, self_mem_nhdsWithin] with x hΨx (hx : a < x)
    simp [hΨx.self_of_nhds, complexMGF_ofReal, mul_nonneg, hx.le, mgf_nonneg]
  obtain rfl : c = 0 := Complex.ext (le_antisymm hc c_nonneg.1) c_nonneg.2.symm
  -- So there is no pole: `G(z) = (z - a) Ψ(z)` is analytic at `a`, and so is `g = G / (z - a)`,
  -- which is `Ψ` off `a`. Landau's lemma applies to `g`.
  let G (z : ℂ) : ℂ := (z - a) * Ψ z
  obtain ⟨p, hp⟩ : AnalyticAt ℂ G a :=
    MeromorphicAt.analyticAt (by fun_prop) (by simpa [continuousAt_iff_punctured_nhds, G])
  refine exists_Ioi_subset_integrableExpSet_of_analyticAt hX hX_nonpos ha
    hp.has_fpower_series_dslope_fslope.analyticAt ?_
  filter_upwards [eq_near, self_mem_nhdsWithin] with x hΨx (hx : a < x) using
    ((eqOn_dslope_sub_smul Ψ a).eventuallyEq_of_mem
      (isOpen_ne.mem_nhds (ofReal_injective.ne hx.ne'))).trans hΨx

/-- **No pole to the right of `β`**, by Landau's lemma and the sign of the residues at real points.
Suppose `IsPolar E r`: `|E v| ≤ C e^v` for `v ≥ 0` and the transform
`∫₀^∞ E(v) e^{(1-s)v} dv` has a meromorphic continuation with at most simple poles of residue `r ρ`
in `re ρ > 0`. Let `β > 0`. If `E(v) ≤ e^{(β-1)v}` for all large `v` and the residues at real points
right of `β` have real part `≥ 0`, then there is no pole in `re s > β`, that is, `r ρ = 0`. -/
lemma IsPolar.landau {r : ℂ → ℂ} (h : IsPolar E r) {β : ℝ} (hβ : 0 < β)
    (hr : ∀ x : ℝ, β < x → 0 ≤ (r x).re) (hE_le : ∀ᶠ v : ℝ in atTop, E v ≤ Real.exp ((β - 1) * v))
    {ρ : ℂ} (hρ : β < ρ.re) :
    r ρ = 0 := by
  -- `Ψ(s) = K / (s - β) - Φ(s)` continues the Laplace transform `F` of a measure. Let `a` be the
  -- larger of `β` and the abscissa of convergence of `F`; `Ψ` has no pole in `re s > a`. If
  -- `β < a`, the sign of the residue at `a` makes `F` converge to the left of `a`, which is absurd.
  obtain ⟨hE, C, Φ, hΦ, hE_growth, Φ_eq, _, Φ_res⟩ := h
  obtain ⟨μ, K, hμ⟩ : ∃ (μ : Measure ℝ) (K : ℝ), ∀ s : ℂ, β + 2 < s.re →
      s.re ∈ integrableExpSet (fun v : ℝ ↦ -|v|) μ ∧ complexMGF (fun v : ℝ ↦ -|v|) μ s =
        K / (s - β) - ∫ v : ℝ in Ioi 0, E v * cexp ((1 - s) * v) :=
    exists_measure_laplace_eq hE hE_growth hβ hE_le
  -- `S` is the set of real points where `F` converges.
  let S : Set ℝ := integrableExpSet (fun v ↦ -|v|) μ
  let F : ℂ → ℂ := complexMGF (fun v ↦ -|v|) μ
  let Ψ (s : ℂ) : ℂ := K / (s - β) - Φ s
  have far_right (s : ℂ) (hs : β + 2 < s.re) : Ψ s = F s := by
    simp [Ψ, F, hμ s hs, Φ_eq s (by linarith)]
  have Ψ_res (ρ : ℂ) (hρ : β < ρ.re) : Tendsto (fun z ↦ (z - ρ) * Ψ z) (𝓝[≠] ρ) (𝓝 (-r ρ)) := by
    have hK : ContinuousAt (fun s : ℂ ↦ K / (s - β)) ρ := by
      fun_prop (disch := exact sub_ne_zero.2 fun h_eq ↦ by simp [h_eq] at hρ)
    simpa [Ψ, mul_sub] using (tendsto_sub_mul_of_continuousAt hK).sub (Φ_res ρ (hβ.trans hρ))
  have bdd : BddAbove Sᶜ := ⟨β + 2, fun x hx ↦ le_of_not_gt fun hlt ↦ hx (hμ x hlt).1⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, IsLUB (insert β Sᶜ) a := Real.exists_isLUB (by simp) (bdd.insert β)
  have Ioi_subset : Ioi a ⊆ interior S := interior_maximal
    (fun x hx ↦ of_not_not fun hxS ↦ hx.not_ge (ha.1 (mem_insert_of_mem β hxS))) isOpen_Ioi
  have F_analytic {ρ : ℂ} (hρ : a < ρ.re) : AnalyticAt ℂ F ρ :=
    analyticAt_complexMGF (Ioi_subset hρ)
  have Ψ_eq {ρ : ℂ} (hρ : a < ρ.re) : Ψ =ᶠ[𝓝[≠] ρ] F := eventuallyEq_of_eq_far_right
    (fun z _ ↦ by fun_prop) (fun z hz ↦ (F_analytic hz).meromorphicAt) far_right hρ
  obtain rfl | hβa : β = a ∨ β < a := (ha.1 (mem_insert β Sᶜ)).eq_or_lt
  · -- The residue `-r ρ` of `Ψ` is that of the analytic function `F`.
    simpa using tendsto_nhds_unique ((Ψ_res ρ hρ).congr' (Ψ_eq hρ).mul_left)
      (tendsto_sub_mul_of_continuousAt (F_analytic hρ).continuousAt)
  · have res_nonpos : (-r a).re ≤ 0 := by simpa using hr a hβa
    obtain ⟨b, hba, hb⟩ : ∃ b : ℝ, b < a ∧ Ioi b ⊆ S :=
      exists_Ioi_subset_integrableExpSet (by fun_prop) (by simp) Ioi_subset (Ψ := Ψ) (by fun_prop)
        (fun x hx ↦ Ψ_eq hx) res_nonpos (Ψ_res a hβa)
    -- By the choice of `a`, some `σ ∉ S` lies to the right of `β` and `b`.
    obtain ⟨σ, hσ, hσ_gt, -⟩ : ∃ σ ∈ insert β Sᶜ, max β b < σ ∧ σ ≤ a :=
      ha.exists_between (max_lt hβa hba)
    obtain ⟨hβσ, hbσ⟩ : β < σ ∧ b < σ := max_lt_iff.mp hσ_gt
    exact absurd (hb hbσ) (hσ.resolve_left hβσ.ne')

end SelectedPrimeLandau
end

noncomputable section
open scoped Classical
namespace SelectedPrimeLandau
open ArithmeticFunction DirichletCharacter Complex Finset Filter MeasureTheory Nat Real Topology vonMangoldt

variable (d : ℕ) [Fact d.Prime] (q : ℕ)

/- ### The weights, their partial sums and the error term -/

/-- The weight `λ(n) = Λ(n) (1 - χ_K(n))` for `n ≡ 1` mod `q`, and `0` for other `n`. Here `Λ` is
the von Mangoldt function and `χ_K = chiK d` is the Legendre symbol `(·/d)`. -/
def lambdaClass (n : ℕ) : ℝ := residueClass (1 : ZMod q) n * (1 - chiK d n)

/-- The sum `y ^ (-r) ∑_{1 ≤ n ≤ y} λ(n) n ^ (r - 1)` with `λ = lambdaClass d q`, used for
`r = 0` and `r = 1`. -/
def lambdaSum (r : ℕ) (y : ℝ) : ℝ :=
  (∑ n ∈ Icc 1 ⌊y⌋₊, lambdaClass d q n / n * n ^ r) / y ^ r

/-- The function `G_q` with `φ(q) G_q = (L_q^K)' / L_q^K - L_q' / L_q - 1` away from the zeros of
`L_q` and `L_q^K`, which are the products of the `entireL ψ` and of the `entireL (quadTwist ψ d)`
over all characters `ψ` mod `q`. For odd `d` prime to `q` and `re s > 1` it is
`∑ λ(n) n ^ (-s) - s / (φ(q) (s - 1))`. -/
def logDerivMean [NeZero q] (s : ℂ) : ℂ :=
  (∑ ψ : DirichletCharacter ℂ q,
    (logDeriv (entireL (quadTwist ψ d)) s - logDeriv (entireL ψ) s) - 1) / φ q

/-- The remainder `R_q(x) = ∑_{n ≤ x} λ(n) (1/n - 1/x) - log x / φ(q) - c_q`, with
`λ = lambdaClass d q` and `c_q = re G_q(1)`, where `G_q = logDerivMean d q`. -/
def primeError [NeZero q] (x : ℝ) : ℝ :=
  lambdaSum d q 0 x - lambdaSum d q 1 x - x.log / φ q - re (logDerivMean d q 1)

/-- For a prime `d`, the Legendre symbol `chiK d n = (n/d)` takes the values `0`, `1` and `-1`, so
`0 ≤ 1 - (n/d) ≤ 2`. -/
lemma one_sub_chiK_mem_Icc (n : ℕ) : 1 - (chiK d n : ℝ) ∈ Set.Icc (0 : ℝ) 2 := by
  obtain h_val | h_val | h_val :
      legendreSym d n = 0 ∨ legendreSym d n = 1 ∨ legendreSym d n = -1 :=
    quadraticChar_isQuadratic (ZMod d) ((n : ℤ) : ZMod d) <;>
    norm_num [chiK_eq_legendreSym, h_val]

lemma lambdaClass_nonneg (n : ℕ) : 0 ≤ lambdaClass d q n :=
  mul_nonneg (residueClass_nonneg 1 n) (one_sub_chiK_mem_Icc d n).1

variable {d q} in
/-- For a prime `d` and any `q : ℕ`, the weight `lambdaClass d q n`, which is
`Λ(n) (1 - (n/d))` for `n ≡ 1` mod `q` and `0` otherwise, is at most `2 Λ(n)`, where
`Λ = vonMangoldt`. -/
lemma lambdaClass_le_two_mul_vonMangoldt (n : ℕ) :
    lambdaClass d q n ≤ 2 * vonMangoldt n := by
  obtain ⟨h_chi_nonneg, h_chi_le⟩ := one_sub_chiK_mem_Icc d n
  rw [lambdaClass, mul_comm 2]
  exact mul_le_mul (residueClass_le 1 n) h_chi_le h_chi_nonneg vonMangoldt_nonneg

lemma lambdaClass_le_two_mul (n : ℕ) : lambdaClass d q n ≤ 2 * n :=
  calc
    lambdaClass d q n ≤ 2 * vonMangoldt n := lambdaClass_le_two_mul_vonMangoldt n
    _ ≤ 2 * Real.log n := mul_le_mul_of_nonneg_left vonMangoldt_le_log zero_le_two
    _ ≤ 2 * n := mul_le_mul_of_nonneg_left (Real.log_le_self n.cast_nonneg) zero_le_two

/-- Growth of the partial sums. Let `d` be a prime, `q` any natural number, and
`λ = lambdaClass d q` the weight `Λ(n) (1 - (n/d))` on `n ≡ 1` mod `q` and `0` elsewhere,
with `(·/d)` the Legendre symbol. For every `r : ℕ` and real `v`, the sum `lambdaSum d q r y = y ^
(-r) ∑_{1 ≤ n ≤ y} λ(n) n ^ (r - 1)` at `y = e ^ v` has absolute value at most `2 e ^ v`. -/
lemma abs_lambdaSum_exp_le (r : ℕ) (v : ℝ) : |lambdaSum d q r (rexp v)| ≤ 2 * rexp v := by
  -- There are at most `exp v` terms, each at most `2 * exp v ^ r` since `0 ≤ λ(n) ≤ 2 n`.
  have h_term (n : ℕ) (hn : n ∈ Icc 1 ⌊rexp v⌋₊) :
      |lambdaClass d q n / n * n ^ r| ≤ 2 * rexp v ^ r := by
    have hn_le : (n : ℝ) ≤ rexp v := (le_floor_iff (exp_nonneg v)).1 (mem_Icc.1 hn).2
    have h_div : lambdaClass d q n / n ≤ 2 :=
      div_le_of_le_mul₀ n.cast_nonneg zero_le_two (lambdaClass_le_two_mul d q n)
    rw [abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_of_nonneg (lambdaClass_nonneg d q n)]
    gcongr
  rw [lambdaSum, abs_div, abs_pow, Real.abs_exp, div_le_iff₀ (by positivity), mul_assoc,
    mul_left_comm]
  calc |∑ n ∈ Icc 1 ⌊rexp v⌋₊, lambdaClass d q n / n * n ^ r|
      ≤ ∑ _n ∈ Icc 1 ⌊rexp v⌋₊, 2 * rexp v ^ r :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum h_term)
    _ = ⌊rexp v⌋₊ * (2 * rexp v ^ r) := by simp
    _ ≤ rexp v * (2 * rexp v ^ r) :=
      mul_le_mul_of_nonneg_right (floor_le (exp_nonneg v)) (by positivity)

variable [NeZero q]

/-- The function `G_q = logDerivMean d q` is analytic in `re s ≥ 1`, where no `entireL χ`
vanishes. -/
lemma analyticAt_logDerivMean_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (logDerivMean d q) s := by
  have hlog {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
      AnalyticAt ℂ (logDeriv (entireL χ)) s :=
    (analyticAt_entireL χ s).deriv.div (analyticAt_entireL χ s) (entireL_ne_zero χ hs)
  unfold logDerivMean
  exact ((univ.analyticAt_fun_sum fun χ _ ↦ (hlog (quadTwist χ d)).sub (hlog χ)).sub
    analyticAt_const).div analyticAt_const (Nat.cast_ne_zero.mpr (NeZero.ne (φ q)))

/-- Growth of the remainder: for a prime `d`, `q ≥ 1` and `v ≥ 0`,
`|R_q(e ^ v)| ≤ (|re G_q(1)| + 5) e ^ v`. -/
lemma abs_primeError_exp_le {v : ℝ} (hv : 0 ≤ v) :
    |primeError d q (rexp v)| ≤ (|re (logDerivMean d q 1)| + 5) * rexp v := by
  have h_log : |v / φ q| ≤ rexp v := by
    rw [abs_of_nonneg (by positivity)]
    linarith [div_le_self hv (mod_cast NeZero.one_le : (1 : ℝ) ≤ φ q), add_one_le_exp v]
  set c : ℝ := re (logDerivMean d q 1) with hc
  calc
    |primeError d q (rexp v)|
        ≤ |lambdaSum d q 0 (rexp v)| + |lambdaSum d q 1 (rexp v)| + |v / φ q| + |c| := by
      grw [primeError, Real.log_exp, ← hc, abs_sub, abs_sub, abs_sub]
    _ ≤ 2 * rexp v + 2 * rexp v + rexp v + |c| * rexp v := by
      gcongr
      exacts [abs_lambdaSum_exp_le d q 0 v, abs_lambdaSum_exp_le d q 1 v,
        le_mul_of_one_le_right (abs_nonneg c) (one_le_exp hv)]
    _ = (|c| + 5) * rexp v := by ring

variable {d q}

/- ### The Dirichlet series and the Laplace transform -/

omit [NeZero q] in
/-- Partial summation. For every `r : ℕ` and `re s > 2`, the series `∑ λ(n) n ^ (-s)` is `s + r - 1`
times the Laplace transform at `s - 1` of `v ↦ lambdaSum d q r (e ^ v)`. -/
lemma LSeries_lambdaClass {s : ℂ} (hs : 2 < s.re) (r : ℕ) :
    LSeries (fun n : ℕ ↦ lambdaClass d q n) s =
      (s + r - 1) *
        ∫ v : ℝ in Set.Ioi 0, lambdaSum d q r (rexp v) * Complex.exp ((1 - s) * v) := by
  -- Partial summation for the coefficients `f n = λ(n) n ^ (r - 1)` at `s + r - 1`, followed by
  -- the substitution `t = e ^ v`.
  let f (n : ℕ) : ℂ := lambdaClass d q n / n * n ^ r
  have h_sum : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 + r : ℝ) := by
    refine .of_bound 2 ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := mod_cast hn
    have h_bound := abs_lambdaSum_exp_le d q r (Real.log n)
    rw [Real.exp_log hn_pos] at h_bound
    simpa [f, abs_of_nonneg, lambdaClass_nonneg, lambdaSum, hn, div_le_iff₀, abs_div,
      rpow_add, field] using h_bound
  have h_re : 1 + (r : ℝ) < (s + r - 1).re := by
    linarith [show (s + r - 1).re = s.re + r - 1 by simp]
  have h_subst (v : ℝ) :
      rexp v • ((∑ k ∈ Icc 1 ⌊rexp v⌋₊, f k) * (rexp v : ℂ) ^ (-(s + r - 1 + 1))) =
        lambdaSum d q r (rexp v) * cexp ((1 - s) * v) := by
    simp [f, lambdaSum, field, cpow_add, cpow_neg, sub_mul, Complex.exp_sub, cpow_def _ s,
      Complex.log_exp, mul_comm s, le_of_lt, pi_pos]
  calc
    LSeries (fun n : ℕ ↦ lambdaClass d q n) s = LSeries f (s + r - 1) := by
      refine tsum_congr fun n ↦ ?_
      obtain rfl | hn := eq_or_ne n 0 <;> simp [f, cpow_sub, cpow_add, field, *]
    _ = (s + r - 1) * ∫ t in .Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * t ^ (-(s + r - 1 + 1)) :=
      LSeries_eq_mul_integral' f (by positivity) h_re h_sum
    _ = (s + r - 1) * ∫ v : ℝ in .Ioi 0, lambdaSum d q r (rexp v) * cexp ((1 - s) * v) := by
      simp only [← Real.exp_zero, ← integral_comp_exp_Ioi, h_subst]

/-- Let `d` be an odd prime coprime to `q ≥ 1`, `χ_K = (·/d)` the Legendre symbol, and
`λ = lambdaClass d q` the weight `Λ(n) (1 - χ_K(n))` on `n ≡ 1` mod `q` and `0` elsewhere.
For `re s > 1`, `∑ λ(n) n ^ (-s) = s / (φ(q) (s - 1)) + G_q(s)`. -/
lemma LSeries_lambdaClass_eq_add_logDerivMean (hd : d ≠ 2) (h_cop : q.Coprime d) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ lambdaClass d q n) s =
      s / (φ q * (s - 1)) + logDerivMean d q s := by
  -- Orthogonality of the characters mod `q` expresses `λ` through `ψ Λ - ψ χ_K Λ`.
  let a (ψ : DirichletCharacter ℂ q) : ℕ → ℂ :=
    (fun n : ℕ ↦ ψ n * vonMangoldt n) - fun n : ℕ ↦ quadTwist ψ d n * vonMangoldt n
  have h_orth (n : ℕ) :
      (lambdaClass d q n : ℂ) = ((φ q : ℂ)⁻¹ • ∑ ψ : DirichletCharacter ℂ q, a ψ) n := by
    have h_twist (ψ : DirichletCharacter ℂ q) : quadTwist ψ d n = ψ n * legendreSym d n :=
      mod_cast quadTwist_apply ψ d n
    simp [a, lambdaClass, chiK_eq_legendreSym, residueClass_apply, h_twist, ← sum_mul,
      field]
  -- No twist is principal, so only `ψ = 1` contributes the term `1 / (s - 1)`.
  let D (ψ : DirichletCharacter ℂ q) : ℂ :=
    logDeriv (entireL (quadTwist ψ d)) s - logDeriv (entireL ψ) s
  have h_series (ψ : DirichletCharacter ℂ q) :
      LSeriesHasSum (a ψ) s ((if ψ = 1 then 1 else 0) / (s - 1) + D ψ) := by
    convert (LSeriesHasSum_mul_vonMangoldt ψ hs).sub
      (LSeriesHasSum_mul_vonMangoldt (quadTwist ψ d) hs)
    rw [if_neg (quadTwist_ne_one ψ d hd h_cop)]
    ring
  have h_total : LSeriesHasSum (∑ ψ : DirichletCharacter ℂ q, a ψ) s (1 / (s - 1) + ∑ ψ, D ψ) := by
    simpa [sum_add_distrib, ite_div] using LSeriesHasSum.sum (S := univ) fun ψ _ ↦ h_series ψ
  have hs_sub_ne : s - 1 ≠ 0 := sub_ne_zero.2 (ne_of_apply_ne re hs.ne')
  rw [LSeries_congr (fun _ ↦ h_orth _), (h_total.smul (φ q : ℂ)⁻¹).LSeries_eq, logDerivMean]
  field

/-- For an odd prime `d` coprime to `q ≥ 1` and `re s > 2`, the Laplace transform of
`v ↦ R_q(e ^ v)` at `s - 1` is `(G_q(s) / s - re G_q(1)) / (s - 1)`. -/
lemma integral_primeError (hd : d ≠ 2) (h_cop : q.Coprime d) {s : ℂ} (hs : 2 < s.re) :
    ∫ v : ℝ in Set.Ioi 0, primeError d q (Real.exp v) * Complex.exp ((1 - s) * v) =
      (logDerivMean d q s / s - re (logDerivMean d q 1)) / (s - 1) := by
  -- Transform the four terms of `primeError d q (exp v)`: two sums, `v` and a constant.
  have hs_one : 1 < s.re := by linarith
  let F (r : ℕ) (v : ℝ) : ℂ := lambdaSum d q r (rexp v) * cexp ((1 - s) * v)
  let P (k : ℕ) (v : ℝ) : ℂ := v ^ k * cexp ((1 - s) * v)
  let c : ℂ := re (logDerivMean d q 1)
  have hF_val (r : ℕ) :
      s / (φ q * (s - 1)) + logDerivMean d q s = (s + r - 1) * ∫ v in Set.Ioi 0, F r v :=
    (LSeries_lambdaClass_eq_add_logDerivMean hd h_cop hs_one).symm.trans
      (LSeries_lambdaClass hs r)
  have hF_int (r : ℕ) : IntegrableOn (F r) (Set.Ioi 0) := integrableOn_laplace_of_abs_le
    (by fun_prop [lambdaSum]) (fun v _ ↦ abs_lambdaSum_exp_le d q r v) hs
  have hs_sub_ne : s - 1 ≠ 0 := sub_ne_zero.2 (ne_of_apply_ne re hs_one.ne')
  have hs_ne : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  have hP_val (k : ℕ) : ∫ v in Set.Ioi 0, P k v = k ! / (s - 1) ^ (k + 1) := by
    simpa only [neg_sub] using laplace_pow (s := s - 1) (by simpa using hs_one) k
  have hP_int (k : ℕ) : IntegrableOn (P k) (Set.Ioi 0) :=
    -- The integral of a function that is not integrable is `0`.
    .of_integral_ne_zero (by simp [hP_val, k.factorial_ne_zero, hs_sub_ne])
  have h_split (v : ℝ) : primeError d q (rexp v) * cexp ((1 - s) * v) =
      F 0 v - F 1 v - (φ q : ℂ)⁻¹ * P 1 v - c * P 0 v := by
    simp [F, P, c, primeError, field]
  have h_integral : ∫ v : ℝ in Set.Ioi 0, primeError d q (rexp v) * cexp ((1 - s) * v) =
      (∫ v in Set.Ioi 0, F 0 v) - (∫ v in Set.Ioi 0, F 1 v) -
        (φ q : ℂ)⁻¹ * (∫ v in Set.Ioi 0, P 1 v) - c * ∫ v in Set.Ioi 0, P 0 v := by
    -- `fun_prop` works with `Integrable` for the restricted measure.
    unfold IntegrableOn at hF_int hP_int
    simp (disch := fun_prop) only [h_split, integral_sub, integral_const_mul]
  -- The terms `r = 0` and `r = 1` are the Dirichlet series divided by `s - 1` and by `s`.
  have hF_zero : ∫ v in Set.Ioi 0, F 0 v =
      (s / (φ q * (s - 1)) + logDerivMean d q s) / (s - 1) := by simp [hF_val 0, hs_sub_ne]
  have hF_one : ∫ v in Set.Ioi 0, F 1 v = (s / (φ q * (s - 1)) + logDerivMean d q s) / s := by
    simp [hF_val 1, hs_ne]
  simp [h_integral, hF_zero, hF_one, hP_val, field]

/-- For an odd prime `d` coprime to `q ≥ 1`, the number `G_q(1)` is real, so it equals the constant
`re G_q(1)` subtracted in `primeError d q`. Here `G_q = logDerivMean d q` is
`(∑_ψ (E_{ψ χ_K}' / E_{ψ χ_K} - E_ψ' / E_ψ) - 1) / φ(q)`, summed over the characters `ψ` mod `q`,
where `χ_K = (·/d)` is the Legendre symbol and `E_χ = entireL χ` is `L(s, χ)`, times `s - 1` if `χ`
is principal. -/
lemma ofReal_re_logDerivMean_one (hd : d ≠ 2) (h_cop : q.Coprime d) :
    ((logDerivMean d q 1).re : ℂ) = logDerivMean d q 1 := by
  -- `F s = G_q(s) / s - c_q` is `s - 1` times the transform of a real function, so it is real on
  -- `(2, ∞)`, and then at `1` by analytic continuation.
  let F (s : ℂ) : ℂ := logDerivMean d q s / s - re (logDerivMean d q 1)
  have hF : AnalyticOnNhd ℂ F (ofReal '' Set.Ici 1) := by
    rintro _ ⟨x, hx : 1 ≤ x, rfl⟩
    exact ((analyticAt_logDerivMean_of_one_le_re d q (by simpa)).div analyticAt_id
      (ofReal_ne_zero.2 (by positivity))).sub analyticAt_const
  have h_real (x : ℝ) (hx : 2 < x) : (F x).im = 0 := by
    have h_eq : F x =
        (∫ v : ℝ in .Ioi 0, primeError d q (rexp v) * cexp ((1 - x : ℂ) * v)) * (x - 1) := by
      rw [integral_primeError hd h_cop (by simpa),
        div_mul_cancel₀ _ (mod_cast (by linarith : 0 < x - 1).ne')]
    rw [h_eq]
    norm_cast
  have h_im : Set.EqOn (fun x : ℝ ↦ (F x).im) 0 (.Ici 1) :=
    hF.im_ofReal.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ici
      (z₀ := 3) (by simp) ((lt_mem_nhds (by norm_num)).mono h_real)
  exact Complex.ext (ofReal_re _) (by simpa [F, eq_comm] using h_im Set.self_mem_Ici)

/- ### The poles of the Laplace transform -/

/-- Let `d` be a prime, `q ≥ 1`, `χ_K = (·/d)` the Legendre symbol, `quadTwist ψ d = ψ χ_K`, and let
`E_χ = entireL χ` be `L(s, χ)`, times `s - 1` if `χ` is principal. The function
`G_q = logDerivMean d q`, that is `(∑_ψ (E_{ψ χ_K}' / E_{ψ χ_K} - E_ψ' / E_ψ) - 1) / φ(q)` summed
over the characters `ψ` mod `q`, has at most a simple pole at `ρ`. Its residue is the mean over `ψ`
of `ord_ρ E_{ψ χ_K} - ord_ρ E_ψ`. -/
lemma tendsto_sub_mul_logDerivMean (ρ : ℂ) :
    Tendsto (fun z : ℂ ↦ (z - ρ) * logDerivMean d q z) (𝓝[≠] ρ)
      (𝓝 ((∑ ψ : DirichletCharacter ℂ q, (analyticOrderNatAt (entireL (quadTwist ψ d)) ρ -
        analyticOrderNatAt (entireL ψ) ρ : ℂ)) / φ q)) := by
  have h_term (ψ : DirichletCharacter ℂ q) : Tendsto
      (fun z : ℂ ↦ (z - ρ) * (logDeriv (entireL (quadTwist ψ d)) z - logDeriv (entireL ψ) z))
      (𝓝[≠] ρ) (𝓝 (analyticOrderNatAt (entireL (quadTwist ψ d)) ρ -
        analyticOrderNatAt (entireL ψ) ρ)) := by
    simpa only [mul_sub] using
      (tendsto_sub_mul_logDeriv_entireL_analyticOrderNatAt (quadTwist ψ d) ρ).sub
        (tendsto_sub_mul_logDeriv_entireL_analyticOrderNatAt ψ ρ)
  have h_sub : Tendsto (fun z : ℂ ↦ z - ρ) (𝓝[≠] ρ) (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.2 nhdsWithin_le_nhds
  have h_eq (z : ℂ) : (z - ρ) * logDerivMean d q z =
      (∑ ψ : DirichletCharacter ℂ q, (z - ρ) *
        (logDeriv (entireL (quadTwist ψ d)) z - logDeriv (entireL ψ) z) - (z - ρ)) / φ q := by
    simp [logDerivMean, ← mul_sum, field]
  simpa only [h_eq, sub_zero] using
    ((tendsto_finsetSum univ fun ψ _ ↦ h_term ψ).sub h_sub).div_const (φ q : ℂ)

/-- Let `d` be a prime, `q ≥ 1`, `χ_K = (·/d)` the Legendre symbol, `quadTwist ψ d = ψ χ_K`, and let
`E_χ = entireL χ` be `L(s, χ)`, times `s - 1` if `χ` is principal. At `ρ ≠ 0, 1` and for any
constant `κ`, the function `(G_q(z) / z - κ) / (z - 1)` has at most a simple pole, of residue `∑_ψ
(ord_ρ E_ψ - ord_ρ E_{ψ χ_K}) / (φ(q) ρ (1 - ρ))`. -/
lemma tendsto_logDerivMean_residue (κ : ℂ) {ρ : ℂ} (hρ₀ : ρ ≠ 0) (hρ₁ : ρ ≠ 1) :
    Tendsto (fun z : ℂ ↦ (z - ρ) * ((logDerivMean d q z / z - κ) / (z - 1))) (𝓝[≠] ρ)
      (𝓝 ((∑ ψ : DirichletCharacter ℂ q,
        (analyticOrderNatAt (entireL ψ) ρ - analyticOrderNatAt (entireL (quadTwist ψ d)) ρ : ℂ)) /
        φ q / (ρ * (1 - ρ)))) := by
  -- The pole is that of `G_q`, with residue `m`; it is divided by `z (z - 1)`.
  let m : ℂ := (∑ ψ : DirichletCharacter ℂ q, (analyticOrderNatAt (entireL (quadTwist ψ d)) ρ -
    analyticOrderNatAt (entireL ψ) ρ : ℂ)) / φ q
  have h_id : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] ρ) (𝓝 ρ) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h_lim : Tendsto (fun z : ℂ ↦ ((z - ρ) * logDerivMean d q z / z - (z - ρ) * κ) / (z - 1))
      (𝓝[≠] ρ) (𝓝 ((m / ρ - (ρ - ρ) * κ) / (ρ - 1))) :=
    (((tendsto_sub_mul_logDerivMean ρ).div h_id hρ₀).sub ((h_id.sub_const ρ).mul_const κ)).div
      (h_id.sub_const 1) (sub_ne_zero.2 hρ₁)
  convert h_lim using 2 with z
  · ring
  · simp only [m, sum_sub_distrib]
    field [sub_ne_zero.2 hρ₁, sub_ne_zero.2 hρ₁.symm]

/-- **Poles.** Let `d ≡ 7 mod 8` be a prime coprime to `q ≥ 1`, `χ_K = (·/d)` the character of
`K = ℚ(√-d)`, and `R_q = primeError d q`. The conclusion `IsPolar` says three things. The
function `v ↦ R_q(e ^ v)` is measurable. There is a constant `C` with `|R_q(e ^ v)| ≤ C e ^ v` for
`v ≥ 0`. The transform `∫₀^∞ R_q(e ^ v) e ^ ((1 - s) v) dv` continues from `re s > 2` to a
meromorphic function on `ℂ` with at most simple poles in `re s > 0` and the following residues
there. It has no pole at `1`, where the formula below is a division by zero, of value `0`. The
residue at `s ≠ 1` is `∑_ψ (ord_s E_ψ - ord_s E_{ψ χ_K}) / (φ(q) s (1 - s))`, summed over the
characters `ψ` mod `q`, where `quadTwist ψ d = ψ χ_K` and `E_χ = entireL χ` is `L(s, χ)`, times
`s - 1` if `χ` is principal. -/
lemma isPolar_primeError (hd : d % 8 = 7) (h_cop : q.Coprime d) :
    IsPolar (fun v : ℝ ↦ primeError d q (Real.exp v)) fun s : ℂ ↦
      (∑ ψ : DirichletCharacter ℂ q,
        (analyticOrderNatAt (entireL ψ) s - analyticOrderNatAt (entireL (quadTwist ψ d)) s : ℂ)) /
        φ q / (s * (1 - s)) := by
  -- The continuation is `F s / (s - 1)` with `F s = G_q(s) / s - c_q`, which vanishes at `1`.
  have hd_ne : d ≠ 2 := by lia
  let c : ℝ := re (logDerivMean d q 1)
  let F (s : ℂ) : ℂ := logDerivMean d q s / s - c
  have h_meas : Measurable fun v : ℝ ↦ primeError d q (rexp v) := by
    fun_prop [primeError, lambdaSum]
  have h_mero : Meromorphic fun s : ℂ ↦ F s / (s - 1) := by
    intro z
    have hlog {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
        MeromorphicAt (logDeriv (entireL χ)) z := (analyticAt_entireL χ z).meromorphicAt.logDeriv
    have hmean : MeromorphicAt (logDerivMean d q) z := by
      unfold logDerivMean
      exact ((MeromorphicAt.fun_sum fun χ _ ↦ (hlog (quadTwist χ d)).sub (hlog χ)).sub
        (.const 1 z)).div (.const _ z)
    dsimp only [F]
    fun_prop
  have h_transform (s : ℂ) (hs : 2 < s.re) : F s / (s - 1) =
      ∫ v : ℝ in Set.Ioi 0, primeError d q (rexp v) * cexp ((1 - s) * v) :=
    (integral_primeError hd_ne h_cop hs).symm
  have h_growth (v : ℝ) (hv : 0 ≤ v) : |primeError d q (rexp v)| ≤ (|c| + 5) * rexp v :=
    abs_primeError_exp_le d q hv
  have hF : AnalyticOnNhd ℂ F {z | 1 ≤ z.re} := fun z hz ↦
    ((analyticAt_logDerivMean_of_one_le_re d q hz).div analyticAt_id
      (ne_zero_of_re_pos (zero_lt_one.trans_le hz))).sub analyticAt_const
  have hF_one : F 1 = 0 := by simp [F, c, ofReal_re_logDerivMean_one hd_ne h_cop]
  have hcancel : (fun z ↦ (z - 1) * (F z / (z - 1))) = F := by
    funext z
    obtain rfl | hz := eq_or_ne z 1
    · simp [hF_one]
    · exact mul_div_cancel₀ _ (sub_ne_zero.mpr hz)
  refine ⟨h_meas, |c| + 5, fun s ↦ F s / (s - 1), h_mero, h_growth, h_transform,
    hcancel.symm ▸ hF, fun ρ hρ ↦ ?_⟩
  obtain rfl | hρ₁ := eq_or_ne ρ 1
  · have h_lim : Tendsto F (𝓝[≠] 1) (𝓝 0) := by
      simpa [hF_one] using (hF 1 (by simp)).continuousAt.continuousWithinAt.tendsto
    simp only [sub_self, mul_zero, div_zero]
    exact h_lim.congr' (eventually_nhdsWithin_of_forall fun z hz ↦
      (mul_div_cancel₀ (F z) (sub_ne_zero.2 hz)).symm)
  · exact tendsto_logDerivMean_residue c (ne_zero_of_re_pos hρ) hρ₁

end SelectedPrimeLandau
end

open Complex Filter Nat Real Set MeasureTheory Topology
open SelectedPrimeLandau

theorem checked : OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1.H3 := by
  classical
  intro M d _ _ hd_mod hd_cop
  dsimp only
  intro β ρ hβ hρ_re hρ_lt h_sum h_twistL ψ
  have hρ_ne : ρ ≠ 1 := fun h ↦ by simp [h] at hρ_lt
  have hd_ne : d ≠ 2 := by omega
  have h_twist (χ : DirichletCharacter ℂ M) (z : ℂ)
      (hz : β ≤ z.re) (hi : |z.im| ≤ |ρ.im|) : entireL (quadTwist χ d) z ≠ 0 := by
    rw [entireL, if_neg (quadTwist_ne_one χ d hd_ne hd_cop)]
    exact h_twistL χ z hz hi
  have h_bound : ∀ᶠ x : ℝ in atTop, primeError d M x ≤ x ^ (β - 1) := by
    filter_upwards [h_sum] with x hx
    have e : lambdaSum d M 0 x - lambdaSum d M 1 x =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, lambdaClass d M n * ((n : ℝ)⁻¹ - x⁻¹) := by
      simp only [lambdaSum, pow_zero, pow_one, mul_one, div_one, Finset.sum_div, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
      rw [div_mul_cancel₀ _ hn0]
      ring
    rw [primeError, e]
    simp only [lambdaClass, chiK_eq_legendreSym]
    exact hx
  let n (s : ℂ) : ℕ := ∑ χ : DirichletCharacter ℂ M, analyticOrderNatAt (entireL χ) s
  obtain ⟨r, h_polar, hr⟩ : ∃ r : ℂ → ℂ, IsPolar (fun v : ℝ ↦ primeError d M v.exp) r ∧
      ∀ s : ℂ, β < s.re → |s.im| ≤ |ρ.im| → r s = n s / φ M / (s * (1 - s)) := by
    refine ⟨_, isPolar_primeError hd_mod hd_cop, fun s h_re h_im ↦ ?_⟩
    have h_twist_order (χ : DirichletCharacter ℂ M) :
        analyticOrderNatAt (entireL (quadTwist χ d)) s = 0 :=
      (analyticOrderNatAt_entireL_eq_zero_iff (quadTwist χ d) s).2 (h_twist χ s h_re.le h_im)
    simp [n, h_twist_order]
  -- `x (1 - x) ≥ 0` for `0 ≤ x ≤ 1`, and there is no zero at `x ≥ 1`.
  have h_nonneg (x : ℝ) (hx : β < x) : 0 ≤ (r x).re := by
    have h_real : r x = (n x / φ M / (x * (1 - x)) : ℝ) := by simpa using hr x hx (by simp)
    rw [h_real, ofReal_re]
    obtain hx_le | hx_ge : x ≤ 1 ∨ 1 ≤ x := le_total x 1
    · have h_denom : 0 ≤ x * (1 - x) := mul_nonneg (by linarith) (sub_nonneg.2 hx_le)
      positivity
    · have hn : n x = 0 := Finset.sum_eq_zero fun χ _ ↦
        (analyticOrderNatAt_entireL_eq_zero_iff χ x).2 (entireL_ne_zero χ hx_ge)
      simp [hn]
  have h_exp : ∀ᶠ v : ℝ in atTop, primeError d M v.exp ≤ Real.exp ((β - 1) * v) := by
    filter_upwards [tendsto_exp_atTop.eventually h_bound] with v hv
    rwa [mul_comm, exp_mul]
  have h_landau : r ρ = 0 := h_polar.landau (by linarith) h_nonneg h_exp hρ_re
  have hρ_ne_zero : ρ ≠ 0 := ne_zero_of_re_pos (by linarith)
  rw [hr ρ hρ_re le_rfl] at h_landau
  have h_count : n ρ = 0 := by
    simpa [hρ_ne_zero, sub_ne_zero.2 hρ_ne.symm, NeZero.ne] using h_landau
  have h_entire : entireL ψ ρ ≠ 0 := (analyticOrderNatAt_entireL_eq_zero_iff ψ ρ).1
    (Finset.sum_eq_zero_iff.1 h_count ψ (Finset.mem_univ ψ))
  -- Away from `s = 1`, `entireL ψ` is `L(s, ψ)` or `(s - 1) L(s, ψ)`.
  rw [entireL] at h_entire
  split_ifs at h_entire with hψ
  · subst hψ
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hρ_ne] at h_entire
    exact right_ne_zero_of_mul h_entire
  · exact h_entire
end GoldbachCovolumeBankH3

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2.H2 := by
  intro geom q inst χ z hhalf hlt
  have estimate : OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1.H1 := by
    apply OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1.main GoldbachCovolumeBankH1R1H1.checked GoldbachCovolumeBankH1R1H2.checked
    apply OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1_H3_R1.main GoldbachCovolumeBankH1R1H3R1H1.checked GoldbachCovolumeBankH1R1H3R1H2.checked
    · exact OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1_H1_R1_H3_R1_H3_R1.main geom GoldbachCovolumeBankH1R1H3R1H3R1H2.checked
    · exact GoldbachCovolumeBankH1R1H3R1H4.checked
  exact OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R1.right_strip_nonzero estimate GoldbachCovolumeBankH2.checked GoldbachCovolumeBankH3.checked χ hhalf hlt
