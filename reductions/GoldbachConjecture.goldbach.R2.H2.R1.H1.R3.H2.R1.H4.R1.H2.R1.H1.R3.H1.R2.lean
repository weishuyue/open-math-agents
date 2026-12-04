import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3
import Mathlib

/-! The one-sided prime estimate and the Dirichlet strip argument are reused
from open-math-agents' merged ERH.extended_riemann_hypothesis.R2.H2.R1
sources at 23e87db405465498ddc674904f9b2640ded11096. The source reduction,
credited to @deepqntm, adapts grh-compact at commit
72fead102f663d5c7a407964a13dc0cf9d977207 by Levent Alpöge with Claude,
shortened by Luke Sernau and colleagues. The original copyright and Apache-2.0
notices are retained in the components. This adaptation singles out the
remaining geometric covolume comparison and specializes the final result to zeta. -/
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2
open ArithmeticFunction.vonMangoldt DirichletCharacter Filter Finset Real
open scoped Classical

private theorem rh_of_right_half
    (hnz : ∀ z : ℂ, 1 / 2 < z.re → riemannZeta z ≠ 0) : RiemannHypothesis := by
  intro s hz hnontriv hs1
  apply le_antisymm
  · exact le_of_not_gt fun hright => (hnz s hright) hz
  · by_contra! hleft
    have hs0 : s ≠ 0 := by
      rintro rfl
      norm_num [riemannZeta_zero] at hz
    have hgamma : Complex.Gammaℝ s ≠ 0 := by
      intro h
      obtain ⟨n, he⟩ := Complex.Gammaℝ_eq_zero_iff.mp h
      cases n with
      | zero => exact hs0 (by simpa using he)
      | succ n => exact hnontriv ⟨n, by simpa [Nat.cast_succ, neg_mul] using he⟩
    rw [riemannZeta_def_of_ne_zero hs0] at hz
    have hcompleted := (div_eq_zero_iff.mp hz).resolve_right hgamma
    have hright : 1 / 2 < (1-s).re := by
      rw [Complex.sub_re, Complex.one_re]
      linarith
    apply hnz (1-s) hright
    rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr hs1.symm), completedRiemannZeta_one_sub,
      hcompleted, zero_div]

/-- The common rows of the upper and lower covolume estimates, taken at a single order. -/
def H1 : Prop := ∀ (M d : ℕ) [NeZero M] [Fact d.Prime], 18480 ∣ M → (M ∣ 2 * (d + 1) ∧ ¬ M ∣ d + 1) →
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

/-- The covolume estimate, through weighted prime errors and Landau's lemma, excludes right-strip Dirichlet zeros. -/
def H2 : Prop := (∀ (M d : ℕ) [NeZero M] [Fact d.Prime], 18480 ∣ M → (M ∣ 2 * (d + 1) ∧ ¬ M ∣ d + 1) →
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
          h - 3 * (B * budget) ≤ V + 2 * δ) → ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
    1 / 2 < z.re → z.re < 1 → χ.LFunction z ≠ 0

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3.H1 := by
  intro geom strip
  apply rh_of_right_half
  intro z hz
  by_cases h : z.re < 1
  · simpa using strip geom 1 (1 : DirichletCharacter ℂ 1) z hz h
  · exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt h)

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2
