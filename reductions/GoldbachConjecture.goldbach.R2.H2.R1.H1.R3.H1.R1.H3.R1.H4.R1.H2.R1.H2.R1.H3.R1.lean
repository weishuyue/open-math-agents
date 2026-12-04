import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
open Finset ArithmeticFunction

set_option maxRecDepth 200000 in
def H1 : Prop :=
  let a:Array (Array ℕ):=eval% (Array.range 128).map (fun b =>
    (Array.range 128).map (fun c => (List.range 64).foldl (fun v i =>
      let n:=8192*b+64*c+i
      let ps:=n.primeFactorsList
      let qs:=ps.eraseDups
      let h:=qs.foldl (fun (x p:ℕ) => x/p*(p-1)) n
      let m:ℤ:=if n=0 ∨ ps.length≠qs.length then 0 else if ps.length%2=0 then 1 else -1
      let k:=(n^256).log2
      let w:=-m * ((if 0≤ -m then k*6931471803 else (k+1)*6931471808:ℕ):ℤ)/(2560*h:ℕ)
      let z:=((if n.minFac=n then 0 else n.minFac) <<< 70)+(k <<< 57)+(m+1).toNat+4*(h+1048576*(qs.length+8*(w+2147483648).toNat))
      v ||| (z <<< (80*i))) 0))
  let z (d:ℕ):=((a[d/8192]?.getD #[])[d/64%128]?.getD 0 >>> (80*(d%64))) % 2^80
  (∀ d≤1048575, Odd d→
    let m:=moebius d
    let k:=(d^256).log2
    let w:=-m*((if 0≤ -m then k*6931471803 else (k+1)*6931471808:ℕ):ℤ)/(2560*d.totient:ℕ)
    ((z d%4:ℕ):ℤ)-1=m ∧ (((z d >>>25)%2^32:ℕ):ℤ)-2147483648=w ∧
    (Squarefree d→ (z d >>>2)%2^20=d.totient ∧ (z d >>>22)%8=d.primeFactors.card))→
  let f (i : ℕ) := (#[2,6,10,14,22,26,30,42,66,70,78,110,130,154,182,210,286,330,390,462,546,770,858,910,1430,2002,2310,2730,4290,6006,10010,30030]:Array ℕ)[i]?.getD 2
  (∑ j∈Icc 1 488489, let d:=2*j-1; let m:=moebius d; let k:=(d^256).log2
    let w:=-m*((if 0≤ -m then k*6931471803 else (k+1)*6931471808:ℕ):ℤ)/(2560*d.totient:ℕ)
    w*∑ i∈range 32, if d.Coprime (f i) then (2:ℤ)^(64*i) else 0)=
   ∑ i∈range 32, (((0x97b90ef3a611dd629c884fedafd84acec88e174e945b245d74e3cb65467ea40607447903f52f8fd77e116f380fecd8f878a68ad143c3918c8339d135e7845ea21b767d9f68e41998779b4d08ab5e071daf7ce39fb56fe2acd1fe98fad28c1aae5de05e5e376499345a4666caa1bbe9c569e8c852eddb7399a10588d139c0b0084dda3f65 >>> (33*i))%2^33:ℕ):ℤ)*(2:ℤ)^(64*i)

set_option maxRecDepth 200000 in
def H2 : Prop :=
  let a:Array (Array ℕ):=eval% (Array.range 128).map (fun b =>
    (Array.range 128).map (fun c => (List.range 64).foldl (fun v i =>
      let n:=8192*b+64*c+i
      let ps:=n.primeFactorsList
      let qs:=ps.eraseDups
      let h:=qs.foldl (fun (x p:ℕ) => x/p*(p-1)) n
      let m:ℤ:=if n=0 ∨ ps.length≠qs.length then 0 else if ps.length%2=0 then 1 else -1
      let k:=(n^256).log2
      let w:=-m * ((if 0≤ -m then k*6931471803 else (k+1)*6931471808:ℕ):ℤ)/(2560*h:ℕ)
      let z:=((if n.minFac=n then 0 else n.minFac) <<< 70)+(k <<< 57)+(m+1).toNat+4*(h+1048576*(qs.length+8*(w+2147483648).toNat))
      v ||| (z <<< (80*i))) 0))
  let z (d:ℕ):=((a[d/8192]?.getD #[])[d/64%128]?.getD 0 >>> (80*(d%64))) % 2^80
  (∀ d≤1048575, Odd d→
    let m:=moebius d
    let k:=(d^256).log2
    let w:=-m*((if 0≤ -m then k*6931471803 else (k+1)*6931471808:ℕ):ℤ)/(2560*d.totient:ℕ)
    ((z d%4:ℕ):ℤ)-1=m ∧ (((z d >>>25)%2^32:ℕ):ℤ)-2147483648=w ∧
    (Squarefree d→ (z d >>>2)%2^20=d.totient ∧ (z d >>>22)%8=d.primeFactors.card))→
  (let f (i : ℕ) := (#[2,6,10,14,22,26,30,42,66,70,78,110,130,154,182,210,286,330,390,462,546,770,858,910,1430,2002,2310,2730,4290,6006,10010,30030]:Array ℕ)[i]?.getD 2
  (∑ j∈Icc 1 488489, let d:=2*j-1; let m:=moebius d; let k:=(d^256).log2
    let w:=-m*((if 0≤ -m then k*6931471803 else (k+1)*6931471808:ℕ):ℤ)/(2560*d.totient:ℕ)
    w*∑ i∈range 32, if d.Coprime (f i) then (2:ℤ)^(64*i) else 0)=
   ∑ i∈range 32, (((0x97b90ef3a611dd629c884fedafd84acec88e174e945b245d74e3cb65467ea40607447903f52f8fd77e116f380fecd8f878a68ad143c3918c8339d135e7845ea21b767d9f68e41998779b4d08ab5e071daf7ce39fb56fe2acd1fe98fad28c1aae5de05e5e376499345a4666caa1bbe9c569e8c852eddb7399a10588d139c0b0084dda3f65 >>> (33*i))%2^33:ℕ):ℤ)*(2:ℤ)^(64*i)) →
  ∀ n : ℕ, 50000<n → Even n →
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    976978<D → D≤1048575 →
    (1000000001:ℝ)/1000000000 ≤ -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
      (moebius d : ℝ) * Real.log d / (Nat.totient d : ℝ))

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro a b hc
  exact b hc (a hc)

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
