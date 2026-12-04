import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Based on Levent Alpöge with Claude, with the grh-compact edition shortened
by Luke Sernau and colleagues, commit 72fead102f663d5c7a407964a13dc0cf9d977207.
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0. -/
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2
open ArithmeticFunction.vonMangoldt DirichletCharacter Filter Finset IntermediateField Real
open ZMod (unitsMap)
open Complex (I)
open scoped Classical

open Module
open Set (Icc)
open Real renaming eulerMascheroniConstant → γ

open scoped BigOperators

/-- Use the least multiple of the level above the archimedean cutoff. -/
def H1 : Prop := ∀ (M d:ℕ) [NeZero M] [Fact d.Prime],18480∣M→(M∣2*(d+1)∧¬M∣d+1)→
  ∃ C:ℝ,∀ X B:ℝ,1≤X→C≤log B→∀ e:ℕ,
  let x:=exp X
  let m:ℕ:=2^(e+1)
  let s:=(e+1)*22
  let A:=3^(Nat.log 3 s+5)
  let q:ℕ:=A*2^s
  let b:=exp B
  let Q:=M*A*2^s
  let K:=ZMod Q
  (m:ℝ)∈Icc (√x) (2*√x)→
  let L:=(M*d)^((s+6)*2)
  (∃ g:Fin 2→ℕ,g.Injective∧(∀ i,(g i).Prime∧g i≡1 [MOD L]∧
  (g i:ℝ)∈Icc (b^10) (b^11))∧∃ z:ℂ,z∈ℚ⟮I*√(d:ℝ)⟯∧
    IsIntegral ℤ z∧z*star z=(g 0:ℂ)*g 1)→(∀ U∈Icc (100*B) (2^s),∃ n:ℕ,n.Prime∧n≡1 [MOD L]∧log n∈Icc U (U+√B))→
  ∀ (p:2^(s+1)∣Q) (T:Finset Kˣ),
  (∀ σ∈T,unitsMap (dvd_mul_right _ _) σ=-1)→
  (∀ i j,0 < i→i < j→j≤324*s→∀ σ∈T,∀ τ∈T,∀ ρ∈T,
  unitsMap p (τ/σ)^j=unitsMap p (ρ/σ)^i→unitsMap p (τ/σ)=1)→
  ∀ u,100*log B≤log x→1e6*log x≤u→1e6*u≤B→6*log u≤log B→
  let a:=Q*⌈x*b/Q⌉₊
  let χ:=quadraticChar (ZMod d)
  let κ:=(logDeriv (LFunction (χ.ringHomComp (Int.castRingHom ℂ))) 1).re -
  γ-1
  let v (n:ℕ):Kˣ:=if h:IsUnit (-(n:K)) then h.unit else 1
  let W (σ:Kˣ):=(a:ℝ)/(if σ∈T then x else exp u)
  let ask τ:=∑n∈Finset.Icc 1 a,residueClass (1:ZMod 1) n*
  (1-(χ n:ℝ))*((a:ℝ)/n-W (v n*τ))⁺
  let R:=∑τ:Kˣ with unitsMap (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) τ=1,(ask τ-a*(log a+κ-(∑σ,log (W σ))/(M.totient*(q:ℝ))))
  let β:=(M.totient:ℝ)*q*a*B^3
  let V j:=Fin j→ℂ
  ∃ h:ℝ,∃ N c k:ℕ,∃ S:Fin (k+1)→V c→ₗ[ℂ]V N,0<N∧0<c∧|h|≤b^2*x^98∧
  (∀ L:Submodule ℂ (V N),((𝔼 j,(finrank ℂ (L.comap (S j)):ℝ))/c-(b^2)⁻¹)⁺^2≤finrank ℂ L/(N:ℝ))∧
  ∀ t:Finset (Set.range S),∃ L:Submodule ℂ (V N),∃ i:ℝ,(⨆ s∈t,s.1.range)≤L∧i≤(t.card:ℝ)*c*β∧
  let n:=finrank ℂ L
  letI (p:Nat.Primes):Fact p.1.Prime:=⟨p.2⟩
  let I:=Σ p:Nat.Primes,ℂ≃+*PadicAlgCl p
  let F:=I→ℂˣ
  let H (v:F) c:=∃ (z:ℂ) (α:ℝ) (f:ℕ→ℝ),z≠0∧(∀ σ:ℂ≃+*ℂ,‖σ z‖≤exp α)∧
    (∀ i:I,‖i.2 (z*(v i:ℂ))‖≤exp (f i.1))∧∀ᶠ k in atTop,α+∑l∈range k with l.Prime,f l≤c
  let G:=B*β
  ∃ v:F,H v (n*(h-m*R+G)+2*i+finrank ℂ (V N⧸L)*(b^2*G/4))∧
  ∃ u:F,∃ a d:Fin m→F,H u (2*G)∧
  (∀ j,H (a j) (N*(G/2)/m)∧H (d j) ((G/2-h)/m))∧
  v^(-2:ℤ)=(∏j,a j*d j^N)^2*u^N

/-- Uniform rounding window at all sufficiently large scales for each positive base modulus. -/
def H2 : Prop := ∀ M : ℕ, 0 < M → ∃ C : ℝ, ∀ X B : ℝ, 1 ≤ X → C ≤ log B → ∀ e : ℕ,
      (2:ℝ)^(e+1) ≤ 2 * √(exp X) → ∀ u : ℝ, 1e6*X ≤ u → 1e6*u ≤ B →
      let s := (e+1)*22
      let Q := M * 3^(Nat.log 3 s+5) * 2^s
      let a := Q * ⌈exp X * exp B / Q⌉₊
      exp B ≤ (a:ℝ) ∧ (a:ℝ) ≤ (exp B)^2

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro geometry rounding M d _ _ hd hm
  obtain ⟨C, rows⟩ := geometry M d hd hm
  obtain ⟨W, bounds⟩ := rounding M (Nat.pos_of_ne_zero (NeZero.ne M))
  refine ⟨max C W, ?_⟩
  intro X B hX threshold e x m s A q b Q K scaleMod L pair prime p T hclass hthree u h0 h1 h2 h3
  have dyadic : (2:ℝ)^(e+1) ≤ 2*√(exp X) := by simpa [m, x] using scaleMod.2
  have low : 1e6*X ≤ u := by simpa [x] using h1
  have range := bounds X B hX ((le_max_right _ _).trans threshold) e dyadic u low h2
  have estimate := rows X B hX ((le_max_left _ _).trans threshold) e scaleMod pair prime p T
    hclass hthree u h0 h1 h2 h3
  exact ⟨Q*⌈x*b/Q⌉₊, range.1, range.2, estimate⟩

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2
