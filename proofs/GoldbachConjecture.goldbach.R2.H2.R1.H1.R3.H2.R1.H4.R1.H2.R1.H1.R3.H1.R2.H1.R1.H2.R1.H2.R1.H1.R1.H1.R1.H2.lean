import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-! Based on Levent Alpöge with Claude, with the grh-compact edition shortened
by Luke Sernau and colleagues, commit 72fead102f663d5c7a407964a13dc0cf9d977207.
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0. -/
open Filter Finset IntermediateField Module Real AdjoinSimple Cardinal IsAlgClosed
open scoped Classical

namespace GoldbachAdelicProduct
/-- Let f : K → ℂ and g : K → L be injective ring maps from a nonzero countable commutative
ring, L an algebraically closed field of the cardinality of ℂ. Then g = σ ∘ f for some
isomorphism σ : ℂ → L. -/
lemma exists_ringEquiv_extend {L K} [Field L] [IsAlgClosed L] [CommRing K] [Countable K]
    (e : #ℂ = #L) (f : K →+* ℂ) (g : K →+* L) (hf : (⇑f).Injective := by apply RingHom.injective)
    (hg : (⇑g).Injective := by apply RingHom.injective) : ∃ σ : ℂ ≃+* L, ∀ a, σ (f a) = g a := by
  algebraize [f, g]
  erw [← faithfulSMul_iff_algebraMap_injective] at *
  choose _ E using @exists_isTranscendenceBasis K
  have := f.domain_nontrivial
  use equivOfTranscendenceBasis _ _ (lift_mk_eq'.1 (by simp_all [← e, aleph0_lt_continuum,
    ↓← cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt (R := K) Subtype.val])).some (E ℂ)
    (E L), fun a ↦ by erw [@IsAlgClosure.equivOfEquiv_algebraMap (s := algebraMap _ _ a)]; aesop

lemma mk_complex_eq_mk_padicAlgCl {p} [Fact p.Prime] : #ℂ = #(PadicAlgCl p) := mk_complex ▸
  (continuum_le_cardinal_of_module ℚ_[p] _).antisymm ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p]
  _).trans (by simpa using! mk_quotient_le.trans (@mk_set_le (ℕ → ℚ) _)))

/-- The product formula for ℚ, in logarithms: for a rational q ≠ 0 whose numerator (in absolute
value) and denominator are less than M, log |q| plus the sum of log |q|_p over the primes p
< M is zero. -/
lemma log_product_formula {M} {q : ℚ} (h : q.num.natAbs ⊔ q.den < M) : log q + ∑ p ∈ range M with
  p.Prime, log (padicNorm p q) = 0 := have := (congr(log $(Nat.prod_pow_prime_padicValNat · · M ·)))
  by by_cases q = 0 <;> simp_all [log_prod, padicValRat, padicValInt, sub_mul, q.cast_def, log_div]


end GoldbachAdelicProduct

open GoldbachAdelicProduct

set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro H α c e H0 algebraic d f eventual
  have := @NumberField.mk _ _ _ (adjoin.finiteDimensional algebraic.isIntegral)
  letI : Countable ℚ⟮H⟯ := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have k {F c} [NormedField F] [CharZero F] [IsAlgClosed F] (card : #ℂ = #F)
      (h : ∀ ι : ℂ ≃+* F, ‖ι H‖ ≤ exp c) :
      log ‖algebraMap ℚ F (Algebra.norm ℚ (gen ℚ H))‖ / finrank ℚ ℚ⟮H⟯ ≤ c := by
    have bound (σ : ℚ⟮H⟯ →ₐ[ℚ] F) : ‖σ (gen ℚ H)‖ ≤ exp c := by
      obtain ⟨τ, agrees⟩ := exists_ringEquiv_extend card ℚ⟮H⟯.val σ.toRingHom
      have same : τ H = σ (gen ℚ H) := agrees (gen ℚ H)
      rw [← same]
      exact h τ
    have nz : gen ℚ H ≠ 0 := fun eq => H0 (congrArg Subtype.val eq)
    have pos : 0 < ‖algebraMap ℚ F (Algebra.norm ℚ (gen ℚ H))‖ :=
      norm_pos_iff.mpr ((map_ne_zero _).mpr (Algebra.norm_ne_zero_iff.mpr nz))
    have degree : (0 : ℝ) < finrank ℚ ℚ⟮H⟯ := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ ℚ⟮H⟯)
    rw [div_le_iff₀ degree, Real.log_le_iff_le_exp pos, Algebra.norm_eq_prod_embeddings, norm_prod]
    calc
      ∏ i : ℚ⟮H⟯ →ₐ[ℚ] F, ‖i (gen ℚ H)‖ ≤ ∏ _i : ℚ⟮H⟯ →ₐ[ℚ] F, exp c :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => bound i)
      _ = exp (c * finrank ℚ ℚ⟮H⟯) := by
        rw [Finset.prod_const, Finset.card_univ, AlgHom.card, ← Real.exp_nat_mul, mul_comm]
  obtain ⟨M, g⟩ := eventually_atTop.1 eventual
  let q := Algebra.norm ℚ (gen ℚ H)
  let cutoff := M + (q.num.natAbs ⊔ q.den) + 1
  have large : M ≤ cutoff := by dsimp [cutoff]; omega
  have nonzero : q.num.natAbs ⊔ q.den < cutoff := by dsimp [cutoff]; omega
  have localUpper (l : ℕ) (hp : l.Prime) : log (padicNorm l q) / finrank ℚ ℚ⟮H⟯ ≤ e l := by
    letI : Fact l.Prime := ⟨hp⟩
    exact @Padic.eq_padicNorm l .. ▸ @PadicAlgCl.norm_extends .. ▸
      k (@mk_complex_eq_mk_padicAlgCl ..) (f l)
  have realUpper : log q / finrank ℚ ℚ⟮H⟯ ≤ α := by
    simpa [q] using k rfl d
  have allUpper := Finset.sum_le_sum (s := (range cutoff).filter Nat.Prime)
    fun l h => localUpper l (mem_filter.mp h).2
  have joint := (add_le_add realUpper allUpper).trans (g cutoff large)
  rw [← Finset.sum_div, ← add_div, log_product_formula nonzero, zero_div] at joint
  exact joint
