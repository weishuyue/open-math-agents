import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1_H2_R1
open Finset ArithmeticFunction
def H1 : Prop :=
  ∀ n : ℕ,
    let ps := (Icc 3 1024).filter Nat.Prime
    let u : ℝ := (100/131) * ∏ p ∈ ps,
      ((if p ∣ n then ((p:ℚ)-2)/((p:ℚ)-1) else 1 : ℚ) : ℝ)
    let a (p : ℕ) : ℝ := (1+1/(((p:ℝ)-1)*(Real.sqrt p-1)))/(1-1/((p:ℝ)-1)^2)
    let b (r : ℝ) (p : ℕ) : ℝ := (1+1/Real.sqrt p)/(p:ℝ)^r
    let v (r : ℝ) := (15/14)*b r 2*∏ p ∈ ps, (if p ∣ n then b r p else a p)
    v (1/38) ≤ 49/2 ∧ v (1/38)*u ≤ 83/10 ∧
      v (1/38)*u^2 ≤ 87/20 ∧ v (1/50)*u^3 ≤ 67/20
def H2 : Prop :=
  (∀ n : ℕ,
    let ps := (Icc 3 1024).filter Nat.Prime
    let u : ℝ := (100/131) * ∏ p ∈ ps,
      ((if p ∣ n then ((p:ℚ)-2)/((p:ℚ)-1) else 1 : ℚ) : ℝ)
    let a (p : ℕ) : ℝ := (1+1/(((p:ℝ)-1)*(Real.sqrt p-1)))/(1-1/((p:ℝ)-1)^2)
    let b (r : ℝ) (p : ℕ) : ℝ := (1+1/Real.sqrt p)/(p:ℝ)^r
    let v (r : ℝ) := (15/14)*b r 2*∏ p ∈ ps, (if p ∣ n then b r p else a p)
    v (1/38) ≤ 49/2 ∧ v (1/38)*u ≤ 83/10 ∧
      v (1/38)*u^2 ≤ 87/20 ∧ v (1/50)*u^3 ≤ 67/20) →
  (∀ y : ℝ, 0 < y → y ≤ 49152 →
    (Real.sqrt y * |∑ j ∈ Ioc 0 ⌊y⌋₊, (moebius j : ℝ) / (j : ℝ)| ≤ Real.sqrt 2 ∧
     Real.sqrt y * |(∑ j ∈ Ioc 0 ⌊y⌋₊,
       (moebius j : ℝ) / (j : ℝ) * Real.log (y / (j : ℝ))) - 1| ≤ 1) ∧
    (4 ≤ y → Real.sqrt y * |∑ j ∈ Ioc 0 ⌊y⌋₊, (moebius j : ℝ) / (j : ℝ)| ≤ 0.56)) →
  ∀ (cap : ℝ) (n : ℕ), n ≠ 0 → Even n →
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    1048576 ≤ D → (D : ℝ) ≤ cap →
    (∀ x : ℝ, 11815 ≤ x → x ≤ cap →
      |∑ d ∈ Ioc 0 ⌊x⌋₊, (moebius d : ℝ) / (d : ℝ)| ≤ 0.03 / Real.log x) →
    1 < -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
      (moebius d : ℝ) * Real.log d / (Nat.totient d : ℝ))
theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1.H2 := by
  intro mixed transfer
  exact transfer mixed
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1_H2_R1
