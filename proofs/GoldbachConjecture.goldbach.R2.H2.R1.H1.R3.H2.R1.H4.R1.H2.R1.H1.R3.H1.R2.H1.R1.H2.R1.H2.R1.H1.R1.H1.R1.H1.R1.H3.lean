import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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


end GoldbachAdelicProduct
open GoldbachAdelicProduct Polynomial

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z C bounded
  obtain ⟨_, _, ⟨k⟩⟩ := (Polynomial.basisMonomials ℚ).1.injective.countable,
    ((Algebraic.countable ℚ (PadicAlgCl 2)).dense_compl ℚ_[2]).exists_mem_open
      (continuous_norm.1 _ isOpen_Ioi) (NormedField.exists_lt_norm _ C)
  simp [isAlgebraic_iff_not_injective] at *
  intro t
  grind [by simpa using (exists_ringEquiv_extend mk_complex_eq_mk_padicAlgCl _ _ t k).choose_spec .X]
