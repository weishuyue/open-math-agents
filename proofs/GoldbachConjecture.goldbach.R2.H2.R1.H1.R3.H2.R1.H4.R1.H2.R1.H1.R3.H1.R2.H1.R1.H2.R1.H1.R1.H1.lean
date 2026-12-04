import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Based on Levent Alpöge with Claude, with the grh-compact edition shortened
by Luke Sernau and colleagues, commit 72fead102f663d5c7a407964a13dc0cf9d977207.
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0. -/
namespace GoldbachQuadraticArithmetic
noncomputable section
open scoped Classical
open NumberField IsDedekindDomain

abbrev FinPlace (K : Type*) [Field K] := HeightOneSpectrum (𝓞 K)
noncomputable abbrev FinPlace.q {K : Type*} [Field K] [NumberField K] (w : FinPlace K) := w.1.absNorm
abbrev starRingOfInvolution {R} [CommRing R] (star : R →+* R) (star_involutive :
  (⇑star).Involutive) : StarRing R := by refine' { star, .. } <;> grind

section
variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
instance : StarRing (𝓞 E) :=
  starRingOfInvolution (IsCMField.ringOfIntegersComplexConj E) (by aesop_cat)

@[simp] lemma coe_star_ringOfIntegers (x : 𝓞 E) : star x = star x.val := rfl

@[simp] lemma map_star_complex (φ : E →+* ℂ) x :
    φ (star x) = star (φ x) := IsCMField.complexEmbedding_complexConj ..

end

section
open Ideal Set ENNReal Fintype Function MeasureTheory Module NumberField MeasureTheory.Measure

open scoped _root_.Algebra Polynomial

variable (K) {L} [Field K] [Field L] [NumberField K] [NumberField L] [IsTotallyComplex K] {x : 𝓞 L}

lemma differentIdeal_eq_span_of_dvd K {A} [Field K] [NumberField K] [Algebra K L] [CommRing A]
  [IsDedekindDomain A]
  [Algebra A K] [IsFractionRing A K] [Algebra A (𝓞 L)] [IsTorsionFree A (𝓞 L)] [Module.Finite A (𝓞
  L)] [CharZero A] [Algebra A L] [IsScalarTower A K L] [IsScalarTower A (𝓞 L) L] {x y : 𝓞 L} (hx :
  K[x.val] = ⊤) (f : A[X]) (hf : Polynomial.aeval x f = 0) (e : Polynomial.aeval x f.derivative =
  y) (h : span {y} ∣ differentIdeal A _) : differentIdeal A _ = span {y} ∧ A[x] = ⊤ := by
  obtain ⟨⟨⟩, C⟩ := minpoly.isIntegrallyClosed_dvd (.of_finite ..) hf,
    (conductor_mul_differentIdeal A K L x hx).dvd
  have t H := ((C.trans H).trans h).antisymm
  rw [h.antisymm] <;>
    simp_all [← conductor_eq_top_iff_adjoin_eq_top, differentIdeal_ne_bot, ← e, mul_mem_right]

/-- The number of infinite places of the number field K. -/
noncomputable abbrev numInfPlaces := card (InfinitePlace K)

/-- The degree over ℚ of a totally complex number field is twice its number of infinite places. -/
lemma finrank_eq_two_mul_card_infinitePlace :
  finrank ℚ K = 2 * numInfPlaces K := by simp +arith [← InfinitePlace.sum_mult_eq]

set_option maxHeartbeats 1600000 in
/-- An ideal P of the integers of a number field L whose square contains a rational prime
divides the different of L over ℚ. -/
lemma dvd_differentIdeal_of_mem_sq {P : Ideal (𝓞 L)} {p} [Fact (Nat.Prime p)] (h : ↑p ∈ P ^ 2) :
  P ∣ differentIdeal
  ℤ _ := by
  have hd : P ^ 2 ∣ (span {(p : ℤ)}).map (algebraMap ℤ (𝓞 L)) := by
    rw [Ideal.dvd_iff_le, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
    simpa using h
  have hp : Ideal.span {(p : ℤ)} ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have bounds := pow_sub_one_dvd_differentIdeal_aux ℤ ℚ L (p := Ideal.span {(p : ℤ)})
    P (e := 2) (by decide) hp hd
  simpa only [Nat.reduceSub, pow_one] using bounds

end

section
open NumberField Complex Polynomial InfinitePlace Module IntermediateField AddChar


instance (d : Nat.Primes) : Fact d.1.Prime := ⟨d.2⟩

variable {N} [NeZero N] (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

/-- The Legendre symbol (·/d) as an integer-valued Dirichlet character modulo the prime d; for d
≡ 3 mod 4 it is the character χ_K of K = ℚ(√−d). -/
def chiK : DirichletCharacter ℤ d := quadraticChar _

lemma chiK_eq_legendreSym (n : ℕ) : chiK d n = legendreSym d n := by simp [chiK, legendreSym]

variable (d n : ℕ) [NeZero n] {M : Type} [Field M] [CharZero M] {x y : M}

/-- The natural number d is a prime congruent to 7 modulo 8. -/
class PrimeSevenModEight extends Fact d.Prime where mod_eight : d % 8 = 7

/-- The subfield K = ℚ(i√d) of ℂ. -/
def QuadField := ℚ⟮I * √d⟯

namespace QuadField

/-- The generator √−d = i√d of K = ℚ(i√d). -/
def sqrtNegD : QuadField d := AdjoinSimple.gen ..

@[simp] lemma coe_sqrtNegD : (sqrtNegD d : ℂ) = I * √d := rfl

private lemma complexSquare : (I * (√(d : ℝ) : ℂ)) ^ 2 = -(d : ℂ) := by
  rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  simp

@[local simp] lemma sqrtNegD_sq : sqrtNegD d ^ 2 = -d := by
  apply Subtype.ext
  exact complexSquare d

lemma isIntegral_sqrtNegD : IsIntegral ℚ (I * √d) := .of_pow two_pos (by rw [complexSquare]; exact ((isIntegral_natCast d : IsIntegral ℚ (d : ℂ)).neg))

instance : NumberField (QuadField d) where
  to_finiteDimensional := adjoin.finiteDimensional (isIntegral_sqrtNegD d)

instance [PrimeSevenModEight d] : Fact (d % 4 = 3) := ⟨by grind [PrimeSevenModEight]⟩

variable [h : Fact (d % 4 = 3)]

instance : NeZero d := ⟨by grind [Fact]⟩

lemma minpoly_sqrtNegD : X ^ 2 - C (-d : ℚ) = minpoly ℚ (I * √d) :=
  minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime Fact.out
  (sq_nonneg · |>.not_gt <| by simp [·, NeZero.pos d])) (by simp [complexSquare]) (by monicity!)

lemma finrank_K : finrank ℚ (QuadField d) = 2 :=
  adjoin.finrank (isIntegral_sqrtNegD d) ▸ minpoly_sqrtNegD d ▸ natDegree_X_pow_sub_C

instance : IsTotallyComplex (QuadField d) := ⟨fun _ ↦ not_isReal_iff_isComplex.1
  (by simpa [← map_pow, NeZero.ne d] using sq_nonneg <| embedding_of_isReal · (sqrtNegD d))⟩

instance : Unique (InfinitePlace (QuadField d)) := ⟨⟨mk (val _).1⟩,
  (Fintype.card_le_one_iff.1 (by grind [finrank_eq_two_mul_card_infinitePlace, finrank_K]) · _)⟩

open Subalgebra Int Algebra Ideal ZMod

@[simp] lemma four_dvd_d_add_one : 4 ∣ d + 1 := by grind [Fact]

instance : IsQuadraticExtension ℚ (QuadField d) := ⟨finrank_K d⟩

instance : IsCMField (QuadField d) := .ofCMExtension ℚ _

@[simp] lemma coe_star_eq_conj (y : QuadField d) : star y = starRingEnd ℂ y :=
  map_star_complex (QuadField d).val y

@[simp] lemma star_sqrtNegD : star (sqrtNegD d) = -sqrtNegD d := by aesop

lemma abs_norm_eq_norm_sq (x : QuadField d) : |(norm ℚ x : ℝ)| = ‖x.1‖ ^ 2 := by simpa using!
  (prod_eq_abs_norm x).symm

lemma absNorm_span_eq_mul_star (y : 𝓞 (QuadField d)) : (span {y}).absNorm = y * star y := by
  ext
  simp [mul_conj']
  have n := abs_norm_eq_norm_sq d (y : QuadField d)
  rw [← Algebra.coe_norm_int] at n
  have rn : ((|(Algebra.norm ℤ) y| : ℤ) : ℝ) = ‖((y : QuadField d) : ℂ)‖ ^ 2 := by exact_mod_cast n
  rw [← Complex.ofReal_pow, ← Complex.ofReal_intCast]
  exact congrArg Complex.ofReal rn

/-- For d ≡ 3 mod 4, the algebraic integer (1 + √−d)/2 of K = ℚ(√−d). -/
def c₀ : 𝓞 (QuadField d) := ⟨(1 + sqrtNegD d) / 2, X ^ 2 - X + (d.succ / 4).cast, by monicity!,
  by simp; grind [sqrtNegD_sq]⟩

@[simp] lemma coe_c₀ : c₀ d = (1 + sqrtNegD d) / 2 := rfl

@[simp] lemma star_c₀ : star (c₀ d) = 1 - c₀ d := by
  apply Subtype.ext
  change star ((1 + sqrtNegD d) / 2) = 1 - (1 + sqrtNegD d) / 2
  simp <;> ring

lemma c₀_mul_one_sub : c₀ d * (1 - c₀ d) = ↑((d + 1) / 4) := by
  apply Subtype.ext
  change (1 + sqrtNegD d) / 2 * (1 - (1 + sqrtNegD d) / 2) = (((d+1)/4 : ℕ) : QuadField d)
  have multiple : (((d+1)/4 : ℕ) : QuadField d) * 4 = (d : QuadField d) + 1 := by
    exact_mod_cast Nat.div_mul_cancel (four_dvd_d_add_one d)
  linear_combination -(sqrtNegD_sq d) / 4 - multiple / 4

/-- For d ≡ 3 mod 4, the element √−d = i√d of the ring of integers of K = ℚ(√−d), defined as
2·(1 + √−d)/2 − 1. -/
abbrev sqrtNegDInt := 2 * c₀ d - 1

lemma sqrtNegDInt_sq : sqrtNegDInt d ^ 2 = -d := by
  apply Subtype.ext
  change (2 * ((1 + sqrtNegD d) / 2) - 1) ^ 2 = -(d : QuadField d)
  convert sqrtNegD_sq d using 1 <;> ring

/-- For a prime d ≡ 7 mod 8, K = ℚ(√−d) and c₀ = (1 + √−d)/2, the different of K over ℚ is
generated by 2c₀ − 1, and ℤ[c₀] is the whole ring of integers of K. -/
lemma different_eq_span_and_adjoin_c₀ [PrimeSevenModEight d] : differentIdeal ℤ _ =
  span {sqrtNegDInt d} ∧ ℤ[c₀ d] = ⊤ := differentIdeal_eq_span_of_dvd ℚ (((
  isSimpleOrder_of_finrank (finrank_K d)).2 _).resolve_left ((·.le (subset_adjoin rfl)).mt fun ⟨_,
  e⟩ ↦ by simpa [NeZero.ne d] using congr(-($e + $e).1.im))) ((d.succ / 4).cast - X * (1 - X)) (by simp [
  c₀_mul_one_sub]) (by simp [two_mul, add_sub]) (dvd_differentIdeal_of_mem_sq (p :=
  d) (by simp [span_singleton_pow, sqrtNegDInt_sq]))
end QuadField
end

section
open Ideal FiniteField Int NumberField ZMod legendreSym Ideal.Quotient
  IsDedekindDomain.HeightOneSpectrum

variable {F} [Field F] [NumberField F] {d p : ℕ} [hp : Fact p.Prime] {R} [CommRing R] [CharP R p]
  [PrimeSevenModEight d] (h2 : p ≠ 2) (φ : 𝓞 (QuadField d) →+* R) (w : FinPlace F)

variable (F p) in
lemma FinPlace.exists_natCast_mem : ∃ w : FinPlace F, ↑p ∈ w.1 :=
  (span {(p : ℤ)}).nonempty_primesOver (S := 𝓞 F).elim
  fun ⟨P, i, ⟨e⟩⟩ ↦ ⟨⟨P, i, (by simp [·, NeZero.ne] at e)⟩, by simpa using e.le⟩

local instance (A : Type*) [CommRing A] (I : Ideal A) [I.IsMaximal] : Field (A ⧸ I) :=
  Ideal.Quotient.field I

lemma FinPlace.charP_quotient (h : ↑p ∈ w.1) : CharP (_ ⧸ w.1) p :=
  (CharP.charP_iff_prime_eq_zero hp.1).2 (eq_zero_iff_mem.2 h)

protected lemma FinPlace.natCast_mem_iff_dvd (h : ↑p ∈ w.1) {n} :
    ↑n ∈ w.1 ↔ p ∣ n := by erw [← (w.charP_quotient h).1, eq_zero_iff_mem]

local instance (A : Type*) [CommRing A] (p : ℕ) [CharP A p] : Algebra (ZMod p) A :=
  ZMod.algebra A p

/-- For a finite place w of a number field F above the prime p there is f with Nw = p^f, such
that x^{pⁿ} ≡ x mod w holds for all integers x of F if and only if f divides n. -/
lemma FinPlace.exists_q_eq_pow (h : ↑p ∈ w.1) : ∃ f, w.q = p ^ f ∧ ∀ n, f ∣ n ↔ ∀ x,
  Ideal.Quotient.mk w.1 x ^ p ^ n = Ideal.Quotient.mk _ x := have := w.charP_quotient h
  ⟨_, .symm (pow_finrank_eq_natCard p (_ ⧸ w.1)), by simp [AlgHom.ext_iff, mk_surjective.forall,
    ← orderOf_frobeniusAlgHom, coe_frobeniusAlgHom, orderOf_dvd_iff_pow_eq_one]⟩

lemma QuadField.map_sqrtNegDInt_sq :
  φ (sqrtNegDInt d) ^ 2 = -d := by simp [↓← map_pow, sqrtNegDInt_sq]

omit [Fact p.Prime] in
/-- For a prime d ≡ 7 mod 8, χ_K(p) = 1 when p = 2: the Legendre symbol (2/d) is 1, that is, 2
splits in K = ℚ(√−d). -/
lemma QuadField.chiK_two : p = 2 →
  chiK d p = 1 := by grind [chiK_eq_legendreSym, PrimeSevenModEight, at_two, χ₈_nat_eq_if_mod_eight]

lemma QuadField.legendreSym_eq_pow_of_sq_eq_neg (h2 : p ≠ 2) {x : R} (e : x ^ 2 = -d) : chiK d p =
  x ^ (p - 1) := by simpa [*, chiK_eq_legendreSym, neg_one_pow_eq_ite,
  quadratic_reciprocity' h2, neg_pow (d : R), pow_mul, ← p.two_mul_odd_div_two,
  hp.1.mod_two_eq_one_iff_ne_two, (by grind [PrimeSevenModEight] : d ≠ 2 ∧ Odd (d / 2))
  ] using congr((-1) ^ (p / 2) * (cast $(eq_pow p d) : R))

include h2 in
/-- Let d be a prime ≡ 7 mod 8, p an odd prime, φ : 𝓞_K → R a ring map to characteristic p, ε =
(1 + √−d)/2. Then x = φ(ε)^{p^n} if and only if 2x − 1 = (p/d)^n (2φ(ε) − 1). -/
lemma QuadField.eq_map_c₀_pow_iff n x : x = φ (c₀ d) ^ p ^ n ↔ 2 * x - 1 =
  chiK d p ^ n * φ (sqrtNegDInt d) := by
  rw [show _ * φ _ = φ (sqrtNegDInt d) ^ p ^ n by induction n <;> simp_all [pow_succ', pow_mul,
    mul_assoc, ← iterateFrobenius_def, ← pow_sub_one_mul hp.1.ne_zero,
    ← legendreSym_eq_pow_of_sq_eq_neg h2 (map_sqrtNegDInt_sq φ), -map_sub]]
  simp [← iterateFrobenius_def, IsUnit.mul_right_inj, map_ofNat, *, CharP.isUnit_ofNat_iff,
    p.prime_dvd_prime_iff_eq, Fact.out]

lemma chiK_cases (d p : ℕ) [hp : Fact p.Prime] [Fact d.Prime] :
    p = d ∧ chiK d p = 0 ∨ p ≠ d ∧ (chiK d p = 1 ∨ chiK d p = -1) := by
  simp [chiK, quadraticCharFun]; grind [prime_ne_zero, natCast_self d]

variable {q : ℤ} {o s d p : ℕ} [Fact (d % 4 = 3)] [hp : Fact p.Prime] (w : FinPlace (QuadField d))

/-- Let d be a prime ≡ 7 mod 8 and w a prime of K = ℚ(√−d) above the rational prime p. Then w
has absolute norm p if and only if the Legendre symbol (p/d) is not −1. -/
lemma QuadField.q_eq_iff_legendreSym_ne_neg_one (hw : ↑p ∈ w.1) [PrimeSevenModEight d] : w.q = p ↔
  chiK d p ≠ -1 := by
  obtain ⟨c, ⟨⟩⟩ := w.charP_quotient hw, w.exists_q_eq_pow hw, chiK_cases d p
  simp [*, hp.1.pow_eq_iff, ← Nat.dvd_one]
  apply Iff.trans ⟨(· (c₀ d)), fun _ ↦
    (by induction (different_eq_span_and_adjoin_c₀ d).2.ge (x := ·) ⟨⟩ using
    Algebra.adjoin_induction <;> simp_all [← frobenius_def])⟩
  obtain rfl | h := eq_or_ne p 2
  grind [chiK_two rfl, PrimeSevenModEight, c.1, congr(Ideal.Quotient.mk w $(c₀_mul_one_sub d)),
    map_natCast]
  erw [← pow_one p, eq_comm, eq_map_c₀_pow_iff h, eq_comm, mul_left_eq_self₀, ← sq_eq_zero_iff,
    map_sqrtNegDInt_sq]
  aesop (add simp [_root_.neg_one_eq_one_iff, ringChar.eq, (c.1), Nat.dvd_prime, Fact.out])

/-- Let d ≡ 3 mod 4 and let w lie above the prime p in K = ℚ(√−d). For some J the primes above p
are w and J, and either J = w, Nw = p², or Nw = NJ = p, (p) = wJ. -/
lemma QuadField.prime_inert_or_eq_mul (hw : ↑p ∈ w.1) : ∃ J, (∀ u, ↑p ∈ u.1 ↔ u = w ∨ u = J) ∧
    (w = J ∧ w.q = p ^ 2 ∨ w.q = p ∧ J.q = p ∧ span {↑p} = w.1 * J.1) :=
    (dvd_span_singleton.2 hw).elim fun J _ ↦ by by_cases J = ⊤
  <;> (have := by simpa [*, ← Nat.cast_mul, sq p ▸ hp.1.mul_eq_prime_sq_iff, w.2.1]
    using absNorm_span_eq_mul_star d p) <;> [use w; use (ofPrime (irreducible_of_irreducible_absNorm
  (this.2 ▸ hp.1)).prime)] <;> generalize_proofs <;> simp_all [← dvd_span_singleton, prime, ofPrime,
  sq, Prime.dvd_mul, prime_dvd_prime_iff_eq, IsDedekindDomain.HeightOneSpectrum.ext_iff]

end

open Finset ClassGroup QuadField IntermediateField Real

/-- Pigeonhole in the class group: among h + 1 pairs of prime ideals (I_i, J_i) of a number
field of class number h, with every I_i J_i principal, there are i ≠ j with I_i J_j
principal. -/
lemma exists_mul_principal {K} [Field K] [NumberField K] {I J : Fin (classNumber K + 1) → FinPlace
  K} (H : ∀ i, ((I i).1 * (J i).1).IsPrincipal) : ∃ i j, i ≠ j ∧ ((I i).1 * (J j).1).IsPrincipal :=
  let c (v : FinPlace K) := mk0 ⟨_, mem_nonZeroDivisors_of_ne_zero v.3⟩
  have e v w : _ ↔ c v * c w = 1 := by rw [← map_mul, mk0_eq_one_iff]
  by simp_all; grind [Fintype.exists_ne_map_eq_of_card_lt (c ∘ I) (card_fin _).ge]

theorem cross : ∀ d : ℕ, d.Prime → d % 8 = 7 → ∃ h : ℕ,
  ∀ g : Fin (h + 1) → ℕ, (∀ i, (g i).Prime ∧ g i ≡ 1 [MOD d]) →
  ∃ i j, i ≠ j ∧ ∃ z : ℂ, z ∈ ℚ⟮Complex.I * √(d : ℝ)⟯ ∧ IsIntegral ℤ z ∧
    z * star z = (g i : ℂ) * g j := by
  intro d hd remainder
  letI : Fact d.Prime := ⟨hd⟩
  letI : PrimeSevenModEight d := {mod_eight := remainder}
  refine ⟨classNumber (QuadField d), ?_⟩
  intro g hp
  have splits i : chiK d (g i) = 1 := by
    rw [show ((g i : ℕ) : ZMod d) = 1 from by simpa using (CharP.natCast_eq_natCast' (ZMod d) d (hp i).2)]
    exact map_one _
  choose I J nI nJ eJ using fun i => have := Fact.mk (hp i).1; (FinPlace.exists_natCast_mem (QuadField d)
      (g i)).imp fun w h => (prime_inert_or_eq_mul w h).imp fun _ =>
      (·.2.resolve_left (by
        simp [(q_eq_iff_legendreSym_ne_neg_one w h).2, sq, splits i]
        intro _
        have bigger := Nat.mul_lt_mul_of_pos_left (hp i).1.one_lt (hp i).1.pos
        simpa only [Nat.mul_one] using (ne_of_lt bigger)))
  obtain ⟨i, j, ne, α, hα⟩ := exists_mul_principal (⟨_, eJ · |>.symm⟩)
  have hn : α * star α = (g i : 𝓞 (QuadField d)) * g j := by
    simp [← absNorm_span_eq_mul_star, ← hα, nI, nJ]
  refine ⟨i, j, ne, (α.val : ℂ), α.val.property, map_isIntegral_int (QuadField d).val.toRingHom α.property, ?_⟩
  simpa using congrArg (fun y : 𝓞 (QuadField d) => (y.val : ℂ)) hn

end
end GoldbachQuadraticArithmetic

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H1_R1.H1 := GoldbachQuadraticArithmetic.cross
