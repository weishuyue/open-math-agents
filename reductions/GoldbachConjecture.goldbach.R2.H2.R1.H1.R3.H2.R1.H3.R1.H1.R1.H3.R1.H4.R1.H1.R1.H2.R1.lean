import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1

/-! Join the certified bounds for the von Mangoldt sums at N = 786432. -/
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
open Finset Real
open scoped ArithmeticFunction.vonMangoldt

def H1 : Prop := (let n : ℕ := 524288; let K : ℝ := 10^24; let a := ∑ k ∈ Icc 2 n, |Λ k-1|; let g := ∑ k ∈ Icc 2 n, |Λ k-1|/k; let h := ∑ k ∈ Icc 2 n, |Λ k-1|/sqrt k; (13169796430638960878867931≤K*log 524288 ∧ K*log 524288≤13169796430638960879028149) ∧ K*a≤961614986159989578764567702523 ∧ (∀ m : ℕ, 1 ≤ m → m ≤ n → (∑ k ∈ Icc 2 m, |Λ k-1|) ≤ 2*((m:ℝ)-1)) ∧ (18728661294368596694796265≤K*g ∧ K*g≤18728661294368596695337469) ∧ (2613350871834481995899820271≤K*h ∧ K*h≤2613350871834482014636111812)) → (let n : ℕ := 786432; let K : ℝ := 10^24; let a := ∑ k ∈ Icc 2 n, |Λ k-1|; let g := ∑ k ∈ Icc 2 n, |Λ k-1|/k; let h := ∑ k ∈ Icc 2 n, |Λ k-1|/sqrt k; (13575260267180561612070121≤K*log 786431 ∧ K*log 786431≤13575260267180561612293068) ∧ K*a≤1446533621723837305846869064484 ∧ (∀ m : ℕ, 1 ≤ m → m ≤ n → (∑ k ∈ Icc 2 m, |Λ k-1|) ≤ 2*((m:ℝ)-1)) ∧ (19478574177113896776560421≤K*g ∧ K*g≤19478574177113896777369597) ∧ (3215352894775134145954247127≤K*h ∧ K*h≤3215352894775134165445350947)) ∧ (∀ i : ℕ, i<2 → ∀ b : Bool, let r : ℕ := 66734583143314774199496812687314513693512340645/2^(78*i); let n : ℕ := r%2^21; let q : ℕ := if b then r/2^46%2^32 else r/2^21%2^25; let x : ℝ := ∑ k ∈ Icc 2 n, |Λ k-1|/(if b then sqrt k else (k:ℝ)); (q:ℝ)/10^6≤x ∧ x≤(q+3:ℕ)/10^6)

def H2 : Prop := (let n : ℕ := 786432; let K : ℝ := 10^24; let a := ∑ k ∈ Icc 2 n, |Λ k-1|; let g := ∑ k ∈ Icc 2 n, |Λ k-1|/k; let h := ∑ k ∈ Icc 2 n, |Λ k-1|/sqrt k; (13575260267180561612070121≤K*log 786431 ∧ K*log 786431≤13575260267180561612293068) ∧ K*a≤1446533621723837305846869064484 ∧ (∀ m : ℕ, 1 ≤ m → m ≤ n → (∑ k ∈ Icc 2 m, |Λ k-1|) ≤ 2*((m:ℝ)-1)) ∧ (19478574177113896776560421≤K*g ∧ K*g≤19478574177113896777369597) ∧ (3215352894775134145954247127≤K*h ∧ K*h≤3215352894775134165445350947)) → (∀ n : ℕ, 1≤n → n≤2^20 → ∑ k ∈ Icc 2 n, |Λ k-1| ≤ 2*((n:ℝ)-1)) ∧ (∀ i : ℕ, i<2 → ∀ b : Bool, let r : ℕ := 79200565106743709610162037111419582534787220032/2^(78*i); let n : ℕ := r%2^21; let q : ℕ := if b then r/2^46%2^32 else r/2^21%2^25; let x : ℝ := ∑ k ∈ Icc 2 n, |Λ k-1|/(if b then sqrt k else (k:ℝ)); (q:ℝ)/10^6≤x ∧ x≤(q+3:ℕ)/10^6)

set_option maxRecDepth 20000 in
theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro first second initial
  obtain ⟨seed,lo⟩ := first initial
  obtain ⟨bound,hi⟩ := second seed
  refine ⟨bound,?_⟩
  intro i h b
  by_cases low : i < 2
  · interval_cases i
    · exact lo 0 (by decide) b
    · exact lo 1 (by decide) b
  · have lower : 2 ≤ i := Nat.le_of_not_gt low
    interval_cases i
    · exact hi 0 (by decide) b
    · exact hi 1 (by decide) b
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
