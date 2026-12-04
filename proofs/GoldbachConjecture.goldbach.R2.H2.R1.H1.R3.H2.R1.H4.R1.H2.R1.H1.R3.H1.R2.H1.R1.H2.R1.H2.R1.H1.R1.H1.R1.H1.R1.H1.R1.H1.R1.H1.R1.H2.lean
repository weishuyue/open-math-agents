import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

open Filter Finset Real
open scoped Classical

local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩
private abbrev PrimePlace := Σ p : Nat.Primes, ℂ ≃+* PadicAlgCl p
private abbrev TwistFactors := PrimePlace → ℂˣ

private def factorHeight (v : TwistFactors) (c : ℝ) : Prop :=
  ∃ (z : ℂ) (α : ℝ) (f : ℕ → ℝ), z ≠ 0 ∧
    (∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ exp α) ∧
    (∀ i : PrimePlace, ‖i.2 (z * (v i : ℂ))‖ ≤ exp (f i.1)) ∧
    ∀ᶠ k in atTop, α + ∑ l ∈ range k with l.Prime, f l ≤ c

private theorem factorHeight_one : factorHeight 1 0 := by
  refine ⟨1, 0, fun _ ↦ 0, one_ne_zero, by simp, ?_, by simp⟩
  intro i
  change ‖i.2 ((1 : ℂ) * 1)‖ ≤ exp 0
  simp

private theorem factorHeight_mul {u v : TwistFactors} {a b : ℝ}
    (hu : factorHeight u a) (hv : factorHeight v b) : factorHeight (u * v) (a + b) := by
  obtain ⟨x, α, f, nx, ax, px, cx⟩ := hu
  obtain ⟨y, β, g, ny, ay, py, cy⟩ := hv
  refine ⟨x*y, α+β, fun l ↦ f l + g l, mul_ne_zero nx ny, ?_, ?_, ?_⟩
  · intro σ
    rw [map_mul, norm_mul, exp_add]
    exact mul_le_mul (ax σ) (ay σ) (norm_nonneg _) (exp_nonneg _)
  · intro i
    change ‖i.2 (x*y*((u i : ℂ)*(v i : ℂ)))‖ ≤ exp (f i.1 + g i.1)
    rw [mul_mul_mul_comm x y, map_mul, norm_mul, exp_add]
    exact mul_le_mul (px i) (py i) (norm_nonneg _) (exp_nonneg _)
  · filter_upwards [cx, cy] with k hx hy
    rw [Finset.sum_add_distrib]
    linarith only [hx, hy]

private theorem factorHeight_pow {v : TwistFactors} {c : ℝ} (hv : factorHeight v c) (n : ℕ) :
    factorHeight (v ^ n) (n*c) := by
  induction n with
  | zero => simpa using factorHeight_one
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact factorHeight_mul ih hv

private theorem factorHeight_prod {ι : Type*} (s : Finset ι) {v : ι → TwistFactors} {c : ι → ℝ}
    (hv : ∀ j ∈ s, factorHeight (v j) (c j)) : factorHeight (∏ j ∈ s, v j) (∑ j ∈ s, c j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using factorHeight_one
  | @insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact factorHeight_mul (hv j (mem_insert_self _ _)) (ih fun k hk ↦ hv k (mem_insert_of_mem hk))

private theorem combineLiftFactors (m N : ℕ) (G h : ℝ) (v u : TwistFactors)
    (w : Fin m → TwistFactors) (hm : 0 < m) (hu : factorHeight u (2*G))
    (hw : ∀ j, factorHeight (w j) (N*(G-h)/m)) (eq : v^(-2:ℤ) = (∏ j, w j)^2 * u^N) :
    factorHeight (v^(-2:ℤ)) (2*N*(2*G-h)) := by
  have span := factorHeight_prod (s := univ) (v := w) (c := fun _ ↦ N*(G-h)/m) (fun j _ ↦ hw j)
  have nonzero : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have total : (∑ _j : Fin m, (N : ℝ)*(G-h)/m) = N*(G-h) := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [total] at span
  rw [eq]
  convert factorHeight_mul (factorHeight_pow span 2) (factorHeight_pow hu N) using 1 <;> push_cast <;> ring

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := combineLiftFactors
