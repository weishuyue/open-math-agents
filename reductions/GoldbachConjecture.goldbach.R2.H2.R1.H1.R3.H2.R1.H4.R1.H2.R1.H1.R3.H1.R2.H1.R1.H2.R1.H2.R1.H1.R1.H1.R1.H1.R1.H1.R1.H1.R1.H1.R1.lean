import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Based on Levent Alpöge with Claude, with the grh-compact edition shortened
by Luke Sernau and colleagues, commit 72fead102f663d5c7a407964a13dc0cf9d977207.
Copyright 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0. -/
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open ArithmeticFunction.vonMangoldt DirichletCharacter Filter Finset IntermediateField Real
open ZMod (unitsMap)
open Complex (I)
open scoped Classical

open Module
open Set (Icc)
open Real renaming eulerMascheroniConstant → γ

/-- The twist volume and the inverse lift factors share one fixed family over every p-adic embedding.
Each of the m lift factors carries its own height bound. -/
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
  (m:ℝ)∈Icc (√x) (2*√x)→(s:ℝ)≤32*log x→
  let L:=(M*d)^((s+6)*2)
  (∃ g:Fin 2→ℕ,g.Injective∧(∀ i,(g i).Prime∧g i≡1 [MOD L]∧
  (g i:ℝ)∈Icc (b^10) (b^11))∧∃ z:ℂ,z∈ℚ⟮I*√(d:ℝ)⟯∧
    IsIntegral ℤ z∧z*star z=(g 0:ℂ)*g 1)→(∀ U∈Icc (100*B) (2^s),∃ n:ℕ,n.Prime∧n≡1 [MOD L]∧log n∈Icc U (U+√B))→
  ∀ (p:2^(s+1)∣Q) (T:Finset Kˣ),
  (∀ σ∈T,unitsMap (dvd_mul_right _ _) σ=-1)→
  (∀ i j,0 < i→i < j→j≤324*s→∀ σ∈T,∀ τ∈T,∀ ρ∈T,
  unitsMap p (τ/σ)^j=unitsMap p (ρ/σ)^i→unitsMap p (τ/σ)=1)→
  ∀ u,100*log B≤log x→1e6*log x≤u→1e6*u≤B→6*log u≤log B→
  ∃ a:ℕ,b≤a∧(a:ℝ)≤b^2∧
  let χ:=quadraticChar (ZMod d)
  let κ:=(logDeriv (LFunction (χ.ringHomComp (Int.castRingHom ℂ))) 1).re -
  γ-1
  let v (n:ℕ):Kˣ:=if h:IsUnit (-(n:K)) then h.unit else 1
  let W (σ:Kˣ):=(a:ℝ)/(if σ∈T then x else exp u)
  let ask τ:=∑n∈Finset.Icc 1 a,residueClass (1:ZMod 1) n*
  (1-(χ n:ℝ))*((a:ℝ)/n-W (v n*τ))⁺
  let rem:=∑τ:Kˣ with unitsMap (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) τ=1,(ask τ-a*(log a+κ-(∑σ,log (W σ))/(M.totient*(q:ℝ))))
  let bgt:=(M.totient:ℝ)*q*a*B^3
  let V j:=Fin j→ℂ
  ∃ h:ℝ,∃ N c:ℕ,∃ S:Set (V c→ₗ[ℂ]V N),0<N∧0<c∧|h|≤b^2*x^98∧0≤bgt∧
  (∀ L:Submodule ℂ (V N),∃ s:S,finrank ℂ (L.comap s.1)≤((1+finrank ℂ L/(N:ℝ))/2+(b^2)⁻¹)*c)∧
  ∀ t:Finset S,∃ L:Submodule ℂ (V N),∃ i:ℝ,(⨆ s∈t,s.1.range)≤L∧i≤(t.card:ℝ)*c*bgt∧
  let n:=finrank ℂ L
  letI (p:Nat.Primes):Fact p.1.Prime:=⟨p.2⟩
  let I:=Σ p:Nat.Primes,ℂ≃+*PadicAlgCl p
  let F:=I→ℂˣ
  let H (v:F) c:=∃ (z:ℂ) (α:ℝ) (f:ℕ→ℝ),z≠0∧(∀ σ:ℂ≃+*ℂ,‖σ z‖≤exp α)∧
    (∀ i:I,‖i.2 (z*(v i:ℂ))‖≤exp (f i.1))∧∀ᶠ k in atTop,α+∑l∈range k with l.Prime,f l≤c
  ∃ v:F,H v (n*(h-m*rem+B*bgt)+2*i+finrank ℂ (V N⧸L)*(b^2*B*bgt/4))∧
  ∃ (u:F) (w:Fin m→F),H u (2*(B*bgt))∧(∀ j,H (w j) (N*(B*bgt-h)/m))∧
    v^(-2:ℤ)=(∏j,w j)^2*u^N

/-- Combining m inverse lift factors and the determinant normalization bounds the inverse squared twist volume. -/
def H2 : Prop := letI (p:Nat.Primes):Fact p.1.Prime:=⟨p.2⟩
  let I:=Σ p:Nat.Primes,ℂ≃+*PadicAlgCl p
  let F:=I→ℂˣ
  let H (v:F) c:=∃ (z:ℂ) (α:ℝ) (f:ℕ→ℝ),z≠0∧(∀ σ:ℂ≃+*ℂ,‖σ z‖≤exp α)∧
    (∀ i:I,‖i.2 (z*(v i:ℂ))‖≤exp (f i.1))∧∀ᶠ k in atTop,α+∑l∈range k with l.Prime,f l≤c
  ∀ (m N : ℕ) (G h : ℝ) (v u : F) (w : Fin m → F), 0 < m → H u (2*G) →
  (∀ j, H (w j) (N*(G-h)/m)) → v^(-2:ℤ) = (∏ j, w j)^2 * u^N →
  H (v^(-2:ℤ)) (2*N*(2*G-h))

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro geometry combine M d _ _ hd hm
  obtain ⟨C, rows⟩ := geometry M d hd hm
  refine ⟨C, ?_⟩
  intro X B hX hB j hj e x m s A q b Q K scaleMod scaleLevel L primes windows p T hclass hthree u h0 h1 h2 h3
  obtain ⟨a, ha, ha', h, N, c, S, positive, columns, height, budget, spreading, selection⟩ :=
    rows X B hX hB e scaleMod scaleLevel primes windows p T hclass hthree u h0 h1 h2 h3
  refine ⟨a, ha, ha', h, N, c, S, positive, columns, height, budget, spreading, ?_⟩
  intro t
  obtain ⟨E, i, covers, paid, v, ⟨z, α, f, nz, az, fz, direct⟩, u', w, hu, hw, eq⟩ := selection t
  have pos : 0 < m := pow_pos (by decide) _
  obtain ⟨w', β, g, nw, aw, fw, inverse⟩ := combine m N _ h v u' w pos hu hw eq
  refine ⟨E, i, covers, paid, z, w', α, β, f, g, mul_ne_zero nz nw, fun σ => ⟨az σ, aw σ⟩, ?_, direct, inverse⟩
  intro l hl ι
  let place := (⟨⟨l, hl.out⟩, ι⟩ : Sigma fun p : Nat.Primes => ℂ ≃+* @PadicAlgCl p ⟨p.2⟩)
  refine ⟨v place, Units.ne_zero _, fz place, ?_⟩
  simpa only [zpow_neg, zpow_ofNat, Pi.inv_apply, Pi.pow_apply, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, div_eq_mul_inv, place] using fw place

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H1_R3_H1_R2_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
