import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H1_R1_H3_R1_H4_R1_H2_R1
import Mathlib

/-! Standalone local Goldbach H1 proof material. -/

section
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
open Finset ArithmeticFunction
set_option maxRecDepth 200000 in
def H1 : Prop :=
  let a : Array (Array ℕ) := eval% (Array.range 128).map (fun b =>
    (Array.range 128).map (fun c => (List.range 64).foldl (fun v i =>
      let n := 8192*b+64*c+i
      let ps := n.primeFactorsList
      let qs := ps.eraseDups
      let h := qs.foldl (fun (x p : ℕ) => x/p*(p-1)) n
      let m : ℤ := if n=0 ∨ ps.length≠qs.length then 0 else if ps.length%2=0 then 1 else -1
      let k := (n^256).log2
      let w := -m * ((if 0≤ -m then k*6931471803 else (k+1)*6931471808 : ℕ):ℤ)/(2560*h:ℕ)
      let z := ((if n.minFac=n then 0 else n.minFac) <<< 70)+(k <<< 57)+(m+1).toNat+4*(h+1048576*(qs.length+8*(w+2147483648).toNat))
      v ||| (z <<< (80*i))) 0))
  let z (d : ℕ) := ((a[d/8192]?.getD #[])[d/64%128]?.getD 0 >>> (80*(d%64))) % 2^80
  (∀ d≤1048575, Odd d →
    let m := moebius d
    let k := (d^256).log2
    let w := -m*((if 0≤ -m then k*6931471803 else (k+1)*6931471808:ℕ):ℤ)/(2560*d.totient:ℕ)
    ((z d%4:ℕ):ℤ)-1=m ∧ (((z d >>>25)%2^32:ℕ):ℤ)-2147483648=w ∧
    (Squarefree d → (z d >>>2)%2^20=d.totient ∧ (z d >>>22)%8=d.primeFactors.card)) →
  ∀ n : ℕ, 50000<n → Even n →
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    786431<D → D≤908818 →
    (1000000001:ℝ)/1000000000 ≤ -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
      (moebius d : ℝ) * Real.log d / (Nat.totient d : ℝ))
set_option maxRecDepth 200000 in
def H2 : Prop :=
  let a : Array (Array ℕ) := eval% (Array.range 128).map (fun b =>
    (Array.range 128).map (fun c => (List.range 64).foldl (fun v i =>
      let n := 8192*b+64*c+i
      let ps := n.primeFactorsList
      let qs := ps.eraseDups
      let h := qs.foldl (fun (x p : ℕ) => x/p*(p-1)) n
      let m : ℤ := if n=0 ∨ ps.length≠qs.length then 0 else if ps.length%2=0 then 1 else -1
      let k := (n^256).log2
      let w := -m * ((if 0≤ -m then k*6931471803 else (k+1)*6931471808 : ℕ):ℤ)/(2560*h:ℕ)
      let z := ((if n.minFac=n then 0 else n.minFac) <<< 70)+(k <<< 57)+(m+1).toNat+4*(h+1048576*(qs.length+8*(w+2147483648).toNat))
      v ||| (z <<< (80*i))) 0))
  let z (d : ℕ) := ((a[d/8192]?.getD #[])[d/64%128]?.getD 0 >>> (80*(d%64))) % 2^80
  (∀ d≤1048575, Odd d →
    let m := moebius d
    let k := (d^256).log2
    let w := -m*((if 0≤ -m then k*6931471803 else (k+1)*6931471808:ℕ):ℤ)/(2560*d.totient:ℕ)
    ((z d%4:ℕ):ℤ)-1=m ∧ (((z d >>>25)%2^32:ℕ):ℤ)-2147483648=w ∧
    (Squarefree d → (z d >>>2)%2^20=d.totient ∧ (z d >>>22)%8=d.primeFactors.card)) →
  ∀ n : ℕ, 50000<n → Even n →
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    908818<D → D≤976978 →
    (1000000001:ℝ)/1000000000 ≤ -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
      (moebius d : ℝ) * Real.log d / (Nat.totient d : ℝ))
set_option maxRecDepth 200000 in
def H3 : Prop :=
  let a : Array (Array ℕ) := eval% (Array.range 128).map (fun b =>
    (Array.range 128).map (fun c => (List.range 64).foldl (fun v i =>
      let n := 8192*b+64*c+i
      let ps := n.primeFactorsList
      let qs := ps.eraseDups
      let h := qs.foldl (fun (x p : ℕ) => x/p*(p-1)) n
      let m : ℤ := if n=0 ∨ ps.length≠qs.length then 0 else if ps.length%2=0 then 1 else -1
      let k := (n^256).log2
      let w := -m * ((if 0≤ -m then k*6931471803 else (k+1)*6931471808 : ℕ):ℤ)/(2560*h:ℕ)
      let z := ((if n.minFac=n then 0 else n.minFac) <<< 70)+(k <<< 57)+(m+1).toNat+4*(h+1048576*(qs.length+8*(w+2147483648).toNat))
      v ||| (z <<< (80*i))) 0))
  let z (d : ℕ) := ((a[d/8192]?.getD #[])[d/64%128]?.getD 0 >>> (80*(d%64))) % 2^80
  (∀ d≤1048575, Odd d →
    let m := moebius d
    let k := (d^256).log2
    let w := -m*((if 0≤ -m then k*6931471803 else (k+1)*6931471808:ℕ):ℤ)/(2560*d.totient:ℕ)
    ((z d%4:ℕ):ℤ)-1=m ∧ (((z d >>>25)%2^32:ℕ):ℤ)-2147483648=w ∧
    (Squarefree d → (z d >>>2)%2^20=d.totient ∧ (z d >>>22)%8=d.primeFactors.card)) →
  ∀ n : ℕ, 50000<n → Even n →
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    976978<D → D≤1048575 →
    (1000000001:ℝ)/1000000000 ≤ -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
      (moebius d : ℝ) * Real.log d / (Nat.totient d : ℝ))
theorem main : H1 → H2 → H3 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro a b c
  dsimp only [OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H1_R1_H3_R1_H4_R1_H2_R1.H2]
  intro ar n hn he lo hi
  by_cases h1 : Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) ≤ 908818
  · exact a ar n hn he lo h1
  by_cases h2 : Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) ≤ 976978
  · exact b ar n hn he (lt_of_not_ge h1) h2
  exact c ar n hn he (lt_of_not_ge h2) hi
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
end
