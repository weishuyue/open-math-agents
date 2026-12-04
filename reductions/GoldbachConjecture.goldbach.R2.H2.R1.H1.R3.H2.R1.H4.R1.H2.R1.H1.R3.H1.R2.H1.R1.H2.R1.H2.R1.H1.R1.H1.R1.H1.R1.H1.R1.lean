import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Based on Levent Alpöge with Claude, with the grh-compact edition shortened
by Luke Sernau and colleagues, commit 72fead102f663d5c7a407964a13dc0cf9d977207.
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0. -/
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
open ArithmeticFunction.vonMangoldt DirichletCharacter Filter Finset IntermediateField Real
open ZMod (unitsMap)
open Complex (I)
open scoped Classical

open Module
open Set (Icc)

/-- The spreading matrix family and the two volume-height witnesses for any finite selection
whose span has the requisite rank. The index cost scales with the number of selected matrices. -/
def H1 : Prop := ∀ (M d:ℕ) [NeZero M] [Fact d.Prime],18480∣M→(M∣2*(d+1)∧¬M∣d+1)→
  ∃ C:ℝ,∀ X B:ℝ,1≤X→C≤log B→∀ j:ℕ,
  (3:ℝ)^(j+1)∈Icc (exp (5*X)) (3*exp (5*X))→∀ e:ℕ,
  let x:=exp X
  let m:ℕ:=2^(e+1)
  let s:=(e+1)*22
  let A:=3^(Nat.log 3 s+5)
  let q:ℕ:=A*2^s
  let b:=exp B
  let Q:=M*A*2^s
  let K:=ZMod Q
  (m:ℝ)∈Icc (√x) (2*√x)→(s:ℝ)≤32*log x→
  let L:=(M*d)^((s+6)*2)
  (∃ g:Fin 2→ℕ,g.Injective∧(∀ i,(g i).Prime∧g i≡1 [MOD L]∧
  (g i:ℝ)∈Icc (b^10) (b^11))∧∃ z:ℂ,z∈ℚ⟮I*√(d:ℝ)⟯∧
    IsIntegral ℤ z∧z*star z=(g 0:ℂ)*g 1)→(∀ U∈Icc (100*B) (2^s),∃ n:ℕ,n.Prime∧n≡1 [MOD L]∧log n∈Icc U (U+√B))→
  ∀ (p:2^(s+1)∣Q) (T:Finset Kˣ),
  (∀ σ∈T,unitsMap (dvd_mul_right _ _) σ=-1)→
  (∀ i j:ℕ,0 < i→i < j→j≤324*s→∀ σ∈T,∀ τ∈T,∀ ρ∈T,
  unitsMap p (τ/σ)^j=unitsMap p (ρ/σ)^i→unitsMap p (τ/σ)=1)→
  ∀ u:ℝ,100*log B≤log x→1e6*log x≤u→1e6*u≤B→6*log u≤log B→
  ∃ a:ℕ,b≤a∧(a:ℝ)≤b^2∧
  let χ:=quadraticChar (ZMod d)
  let κ:=(logDeriv (LFunction (χ.ringHomComp (Int.castRingHom ℂ))) 1).re -
  eulerMascheroniConstant-1
  let S:=univ.filter fun τ:Kˣ↦unitsMap (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) τ=1
  let v (n:ℕ):Kˣ:=if h:IsUnit (-(n:K)) then h.unit else 1
  let W (σ:Kˣ):=(a:ℝ)/(if σ∈T then x else exp u)
  let ask τ:=∑n∈Finset.Icc 1 a,residueClass (1:ZMod 1) n*
  (1-(χ n:ℝ))*((a:ℝ)/n-W (v n*τ))⁺
  let avg:=a*(log a+κ-(∑σ,log (W σ))/(M.totient*(q:ℝ)))
  let rem:=∑τ∈S,(ask τ-avg)
  let bgt:=(M.totient:ℝ)*q*a*B^3
  let V j:=Fin j→ℂ
  ∃ h:ℝ,∃ N c:ℕ,∃ S:Set (V c→ₗ[ℂ]V N),0<N∧0<c∧|h|≤b^2*x^98∧0≤bgt∧
  (∀ L:Submodule ℂ (V N),∃ s:S,finrank ℂ (L.comap s.1)≤((1+finrank ℂ L/(N:ℝ))/2+(b^2)⁻¹)*c)∧
  ∀ t:Finset S,let r:=finrank ℂ ↥(⨆ s∈t,s.1.range)
  (1-4/b^2)*N≤r→∃ n:ℕ,∃ i:ℝ,r≤n∧n≤N∧i≤(t.card:ℝ)*c*bgt∧
  ∃ (z w:ℂ) (α β:ℝ) (f g:ℕ→ℝ),z*w≠0∧(∀ σ:ℂ≃+*ℂ,‖σ z‖≤exp α∧‖σ w‖≤exp β)∧
  (∀ (p:ℕ) [Fact p.Prime] (ι:ℂ≃+*PadicAlgCl p),∃ v:ℂ,v≠0∧
  ‖ι (z*v)‖≤exp (f p)∧‖ι (w/v^2)‖≤exp (g p))∧
  (∀ᶠ k:ℕ in atTop,α+∑l∈range k with l.Prime,f l≤n*(h-m*rem+B*bgt)+2*i+N*(B*bgt))∧
  ∀ᶠ k:ℕ in atTop,β+∑l∈range k with l.Prime,g l≤2*N*(2*(B*bgt)-h)

/-- The finite-dimensional greedy covering estimate extracts enough matrices of bounded total cost. -/
def H2 : Prop := let V (j : ℕ) := Fin j → ℂ
  ∀ (c N : ℕ) (b : ℝ) (S : Set (V c →ₗ[ℂ] V N)), 0 < c → 0 < b →
  (∀ L : Submodule ℂ (V N), ∃ s : S, finrank ℂ (L.comap s.1) ≤
    ((1 + finrank ℂ L / (N : ℝ)) / 2 + (b ^ 2)⁻¹) * c) →
  ∃ t : Finset S, (t.card : ℝ) * c ≤ 5 * N * log (1 + b ^ 2) ∧
    (1 - 4 / b ^ 2) * N ≤ finrank ℂ ↥(⨆ s ∈ t, s.1.range)

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro geometry cover M d _ _ hd hm
  obtain ⟨C, rows⟩ := geometry M d hd hm
  refine ⟨C, ?_⟩
  intro X B hX hB j hj e x m s A q b Q scaleMod scaleLevel L primes windows
    p T hclass hthree u h0 h1 h2 h3
  obtain ⟨a, ha, ha', h, N, c, S, positive, columns, height, budget,
    spreading, lengths⟩ :=
    rows X B hX hB j hj e scaleMod scaleLevel primes windows p T hclass hthree u h0 h1 h2 h3
  obtain ⟨t, cost, large⟩ := cover c N b S columns (exp_pos _) spreading
  obtain ⟨n, i, lo, hi, packed, volume⟩ := lengths t large
  refine ⟨a, ha, ha', h, i, N, n, positive, hi, large.trans (by exact_mod_cast lo), height, ?_, volume⟩
  exact packed.trans ((mul_le_mul_of_nonneg_right cost budget).trans_eq (by ring))

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
