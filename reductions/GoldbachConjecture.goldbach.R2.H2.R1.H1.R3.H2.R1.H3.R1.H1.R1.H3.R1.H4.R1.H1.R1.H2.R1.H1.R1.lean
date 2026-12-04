import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1

/-! Join the certified bounds for the von Mangoldt sums at N = 655360. -/
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
open Finset Real
open scoped ArithmeticFunction.vonMangoldt

def H1 : Prop := (let n : ℕ := 524288; let K : ℝ := 10^24; let a := ∑ k ∈ Icc 2 n, |Λ k-1|; let g := ∑ k ∈ Icc 2 n, |Λ k-1|/k; let h := ∑ k ∈ Icc 2 n, |Λ k-1|/sqrt k; (13169796430638960878867931≤K*log 524288 ∧ K*log 524288≤13169796430638960879028149) ∧ K*a≤961614986159989578764567702523 ∧ (∀ m : ℕ, 1 ≤ m → m ≤ n → (∑ k ∈ Icc 2 m, |Λ k-1|) ≤ 2*((m:ℝ)-1)) ∧ (18728661294368596694796265≤K*g ∧ K*g≤18728661294368596695337469) ∧ (2613350871834481995899820271≤K*h ∧ K*h≤2613350871834482014636111812)) → (let n : ℕ := 655360; let K : ℝ := 10^24; let a := ∑ k ∈ Icc 2 n, |Λ k-1|; let g := ∑ k ∈ Icc 2 n, |Λ k-1|/k; let h := ∑ k ∈ Icc 2 n, |Λ k-1|/sqrt k; (13392935404305974473683883≤K*log 655357 ∧ K*log 655357≤13392935404305974473876006) ∧ K*a≤1203768123514912004125484752104 ∧ (∀ m : ℕ, 1 ≤ m → m ≤ n → (∑ k ∈ Icc 2 m, |Λ k-1|) ≤ 2*((m:ℝ)-1)) ∧ (19140901430081059253075140≤K*g ∧ K*g≤19140901430081059253750446) ∧ (2929138692153033398395318928≤K*h ∧ K*h≤2929138692153033417546241148)) ∧ (∀ i : ℕ, i<1 → ∀ b : Bool, let r : ℕ := 190585795706201624319141/2^(78*i); let n : ℕ := r%2^21; let q : ℕ := if b then r/2^46%2^32 else r/2^21%2^25; let x : ℝ := ∑ k ∈ Icc 2 n, |Λ k-1|/(if b then sqrt k else (k:ℝ)); (q:ℝ)/10^6≤x ∧ x≤(q+3:ℕ)/10^6)

def H2 : Prop := (let n : ℕ := 655360; let K : ℝ := 10^24; let a := ∑ k ∈ Icc 2 n, |Λ k-1|; let g := ∑ k ∈ Icc 2 n, |Λ k-1|/k; let h := ∑ k ∈ Icc 2 n, |Λ k-1|/sqrt k; (13392935404305974473683883≤K*log 655357 ∧ K*log 655357≤13392935404305974473876006) ∧ K*a≤1203768123514912004125484752104 ∧ (∀ m : ℕ, 1 ≤ m → m ≤ n → (∑ k ∈ Icc 2 m, |Λ k-1|) ≤ 2*((m:ℝ)-1)) ∧ (19140901430081059253075140≤K*g ∧ K*g≤19140901430081059253750446) ∧ (2929138692153033398395318928≤K*h ∧ K*h≤2929138692153033417546241148)) → (let n : ℕ := 786432; let K : ℝ := 10^24; let a := ∑ k ∈ Icc 2 n, |Λ k-1|; let g := ∑ k ∈ Icc 2 n, |Λ k-1|/k; let h := ∑ k ∈ Icc 2 n, |Λ k-1|/sqrt k; (13575260267180561612070121≤K*log 786431 ∧ K*log 786431≤13575260267180561612293068) ∧ K*a≤1446533621723837305846869064484 ∧ (∀ m : ℕ, 1 ≤ m → m ≤ n → (∑ k ∈ Icc 2 m, |Λ k-1|) ≤ 2*((m:ℝ)-1)) ∧ (19478574177113896776560421≤K*g ∧ K*g≤19478574177113896777369597) ∧ (3215352894775134145954247127≤K*h ∧ K*h≤3215352894775134165445350947)) ∧ (∀ i : ℕ, i<1 → ∀ b : Bool, let r : ℕ := 220806213451832279920966/2^(78*i); let n : ℕ := r%2^21; let q : ℕ := if b then r/2^46%2^32 else r/2^21%2^25; let x : ℝ := ∑ k ∈ Icc 2 n, |Λ k-1|/(if b then sqrt k else (k:ℝ)); (q:ℝ)/10^6≤x ∧ x≤(q+3:ℕ)/10^6)

set_option maxRecDepth 20000 in
theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro first second initial
  obtain ⟨seed,lo⟩ := first initial
  obtain ⟨bound,hi⟩ := second seed
  refine ⟨bound,?_⟩
  intro i h b
  by_cases low : i < 1
  · interval_cases i
    · exact lo 0 (by decide) b
  · have lower : 1 ≤ i := Nat.le_of_not_gt low
    interval_cases i
    · exact hi 0 (by decide) b
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
