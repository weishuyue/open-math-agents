import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R2_H4_R1

/-! The four consecutive certificates give the uniform von Mangoldt bound and all 45 weighted samples. -/
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R2_H4_R1_H1_R1
open Finset Real
open scoped ArithmeticFunction.vonMangoldt

def H1 : Prop := (let n : ℕ := 262144; let K : ℝ := 10^24; let a := ∑ k ∈ Icc 2 n, |Λ k-1|; let g := ∑ k ∈ Icc 2 n, |Λ k-1|/k; let h := ∑ k ∈ Icc 2 n, |Λ k-1|/sqrt k; (12476649250079015569476094≤K*log 262144 ∧ K*log 262144≤12476649250079015569566651) ∧ K*a≤477888975817635016584541668106 ∧ (∀ m : ℕ, 1 ≤ m → m ≤ n → (∑ k ∈ Icc 2 m, |Λ k-1|) ≤ 2*((m:ℝ)-1)) ∧ (17449983839991197009902800≤K*g ∧ K*g≤17449983839991197010175300) ∧ (1830786393656811592391579253≤K*h ∧ K*h≤1830786393656811609844833993)) ∧ (∀ i : ℕ, i<38 → ∀ b : Bool, let r : ℕ := 7631061658281823781858740085699372946083092693150335970296645480761569243097319033997390433840861110568798421457233660594637968924391789608024634382461313327028597429221141139677587541962004401452686260744091573600792405369117566849560397141521229809672625808531568936972570960844957824778493375933352656925554523817111102034204802287851546128761294824849741234348485686740688149004763638588143296276016505311585330746994261565956080001779928810234335519244321932911139555799886333672460352551823302969866353096709122806991683670157049906995346191852379108880349745934844127984349207583760930480040736207792859371299824581491513286820486168337727211907858462004710482718944239948647851310193401363269399537557171264597900379290394427248214575471782756196463697192276975121334957302582850475107780389630346446012666738348329835330323633386973033855276677927345821648420683756615984514500395010/2^(78*i); let n : ℕ := r%2^21; let q : ℕ := if b then r/2^46%2^32 else r/2^21%2^25; let x : ℝ := ∑ k ∈ Icc 2 n, |Λ k-1|/(if b then sqrt k else (k:ℝ)); (q:ℝ)/10^6≤x ∧ x≤(q+3:ℕ)/10^6)

def H2 : Prop := (let n : ℕ := 262144; let K : ℝ := 10^24; let a := ∑ k ∈ Icc 2 n, |Λ k-1|; let g := ∑ k ∈ Icc 2 n, |Λ k-1|/k; let h := ∑ k ∈ Icc 2 n, |Λ k-1|/sqrt k; (12476649250079015569476094≤K*log 262144 ∧ K*log 262144≤12476649250079015569566651) ∧ K*a≤477888975817635016584541668106 ∧ (∀ m : ℕ, 1 ≤ m → m ≤ n → (∑ k ∈ Icc 2 m, |Λ k-1|) ≤ 2*((m:ℝ)-1)) ∧ (17449983839991197009902800≤K*g ∧ K*g≤17449983839991197010175300) ∧ (1830786393656811592391579253≤K*h ∧ K*h≤1830786393656811609844833993)) → (let n : ℕ := 524288; let K : ℝ := 10^24; let a := ∑ k ∈ Icc 2 n, |Λ k-1|; let g := ∑ k ∈ Icc 2 n, |Λ k-1|/k; let h := ∑ k ∈ Icc 2 n, |Λ k-1|/sqrt k; (13169796430638960878867931≤K*log 524288 ∧ K*log 524288≤13169796430638960879028149) ∧ K*a≤961614986159989578764567702523 ∧ (∀ m : ℕ, 1 ≤ m → m ≤ n → (∑ k ∈ Icc 2 m, |Λ k-1|) ≤ 2*((m:ℝ)-1)) ∧ (18728661294368596694796265≤K*g ∧ K*g≤18728661294368596695337469) ∧ (2613350871834481995899820271≤K*h ∧ K*h≤2613350871834482014636111812)) ∧ (∀ i : ℕ, i<3 → ∀ b : Bool, let r : ℕ := 16797971747589021507576208030904328487961015696355599579270764957061955/2^(78*i); let n : ℕ := r%2^21; let q : ℕ := if b then r/2^46%2^32 else r/2^21%2^25; let x : ℝ := ∑ k ∈ Icc 2 n, |Λ k-1|/(if b then sqrt k else (k:ℝ)); (q:ℝ)/10^6≤x ∧ x≤(q+3:ℕ)/10^6)

def H3 : Prop := (let n : ℕ := 524288; let K : ℝ := 10^24; let a := ∑ k ∈ Icc 2 n, |Λ k-1|; let g := ∑ k ∈ Icc 2 n, |Λ k-1|/k; let h := ∑ k ∈ Icc 2 n, |Λ k-1|/sqrt k; (13169796430638960878867931≤K*log 524288 ∧ K*log 524288≤13169796430638960879028149) ∧ K*a≤961614986159989578764567702523 ∧ (∀ m : ℕ, 1 ≤ m → m ≤ n → (∑ k ∈ Icc 2 m, |Λ k-1|) ≤ 2*((m:ℝ)-1)) ∧ (18728661294368596694796265≤K*g ∧ K*g≤18728661294368596695337469) ∧ (2613350871834481995899820271≤K*h ∧ K*h≤2613350871834482014636111812)) → (let n : ℕ := 786432; let K : ℝ := 10^24; let a := ∑ k ∈ Icc 2 n, |Λ k-1|; let g := ∑ k ∈ Icc 2 n, |Λ k-1|/k; let h := ∑ k ∈ Icc 2 n, |Λ k-1|/sqrt k; (13575260267180561612070121≤K*log 786431 ∧ K*log 786431≤13575260267180561612293068) ∧ K*a≤1446533621723837305846869064484 ∧ (∀ m : ℕ, 1 ≤ m → m ≤ n → (∑ k ∈ Icc 2 m, |Λ k-1|) ≤ 2*((m:ℝ)-1)) ∧ (19478574177113896776560421≤K*g ∧ K*g≤19478574177113896777369597) ∧ (3215352894775134145954247127≤K*h ∧ K*h≤3215352894775134165445350947)) ∧ (∀ i : ℕ, i<2 → ∀ b : Bool, let r : ℕ := 66734583143314774199496812687314513693512340645/2^(78*i); let n : ℕ := r%2^21; let q : ℕ := if b then r/2^46%2^32 else r/2^21%2^25; let x : ℝ := ∑ k ∈ Icc 2 n, |Λ k-1|/(if b then sqrt k else (k:ℝ)); (q:ℝ)/10^6≤x ∧ x≤(q+3:ℕ)/10^6)

def H4 : Prop := (let n : ℕ := 786432; let K : ℝ := 10^24; let a := ∑ k ∈ Icc 2 n, |Λ k-1|; let g := ∑ k ∈ Icc 2 n, |Λ k-1|/k; let h := ∑ k ∈ Icc 2 n, |Λ k-1|/sqrt k; (13575260267180561612070121≤K*log 786431 ∧ K*log 786431≤13575260267180561612293068) ∧ K*a≤1446533621723837305846869064484 ∧ (∀ m : ℕ, 1 ≤ m → m ≤ n → (∑ k ∈ Icc 2 m, |Λ k-1|) ≤ 2*((m:ℝ)-1)) ∧ (19478574177113896776560421≤K*g ∧ K*g≤19478574177113896777369597) ∧ (3215352894775134145954247127≤K*h ∧ K*h≤3215352894775134165445350947)) → (∀ n : ℕ, 1≤n → n≤2^20 → ∑ k ∈ Icc 2 n, |Λ k-1| ≤ 2*((n:ℝ)-1)) ∧ (∀ i : ℕ, i<2 → ∀ b : Bool, let r : ℕ := 79200565106743709610162037111419582534787220032/2^(78*i); let n : ℕ := r%2^21; let q : ℕ := if b then r/2^46%2^32 else r/2^21%2^25; let x : ℝ := ∑ k ∈ Icc 2 n, |Λ k-1|/(if b then sqrt k else (k:ℝ)); (q:ℝ)/10^6≤x ∧ x≤(q+3:ℕ)/10^6)

set_option maxRecDepth 20000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R2_H4_R1.H1 := by
  intro a b c d
  obtain ⟨s₁,p₁⟩ := a
  obtain ⟨s₂,p₂⟩ := b s₁
  obtain ⟨s₃,p₃⟩ := c s₂
  obtain ⟨bound,p₄⟩ := d s₃
  refine ⟨bound,?_⟩
  intro i inside which
  interval_cases i
  · exact p₁ 0 (by decide) which
  · exact p₁ 1 (by decide) which
  · exact p₁ 2 (by decide) which
  · exact p₁ 3 (by decide) which
  · exact p₁ 4 (by decide) which
  · exact p₁ 5 (by decide) which
  · exact p₁ 6 (by decide) which
  · exact p₁ 7 (by decide) which
  · exact p₁ 8 (by decide) which
  · exact p₁ 9 (by decide) which
  · exact p₁ 10 (by decide) which
  · exact p₁ 11 (by decide) which
  · exact p₁ 12 (by decide) which
  · exact p₁ 13 (by decide) which
  · exact p₁ 14 (by decide) which
  · exact p₁ 15 (by decide) which
  · exact p₁ 16 (by decide) which
  · exact p₁ 17 (by decide) which
  · exact p₁ 18 (by decide) which
  · exact p₁ 19 (by decide) which
  · exact p₁ 20 (by decide) which
  · exact p₁ 21 (by decide) which
  · exact p₁ 22 (by decide) which
  · exact p₁ 23 (by decide) which
  · exact p₁ 24 (by decide) which
  · exact p₁ 25 (by decide) which
  · exact p₁ 26 (by decide) which
  · exact p₁ 27 (by decide) which
  · exact p₁ 28 (by decide) which
  · exact p₁ 29 (by decide) which
  · exact p₁ 30 (by decide) which
  · exact p₁ 31 (by decide) which
  · exact p₁ 32 (by decide) which
  · exact p₁ 33 (by decide) which
  · exact p₁ 34 (by decide) which
  · exact p₁ 35 (by decide) which
  · exact p₁ 36 (by decide) which
  · exact p₁ 37 (by decide) which
  · exact p₂ 0 (by decide) which
  · exact p₂ 1 (by decide) which
  · exact p₂ 2 (by decide) which
  · exact p₃ 0 (by decide) which
  · exact p₃ 1 (by decide) which
  · exact p₄ 0 (by decide) which
  · exact p₄ 1 (by decide) which
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R2_H4_R1_H1_R1
