import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1

/-! Join the certified bounds for the von Mangoldt sums at N = 262144. -/
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
open Finset Real
open scoped ArithmeticFunction.vonMangoldt

def H1 : Prop := (let n : ℕ := 262144; let K : ℝ := 10^24; let a := ∑ k ∈ Icc 2 n, |Λ k-1|; let g := ∑ k ∈ Icc 2 n, |Λ k-1|/k; let h := ∑ k ∈ Icc 2 n, |Λ k-1|/sqrt k; (12476649250079015569476094≤K*log 262144 ∧ K*log 262144≤12476649250079015569566651) ∧ K*a≤477888975817635016584541668106 ∧ (∀ m : ℕ, 1 ≤ m → m ≤ n → (∑ k ∈ Icc 2 m, |Λ k-1|) ≤ 2*((m:ℝ)-1)) ∧ (17449983839991197009902800≤K*g ∧ K*g≤17449983839991197010175300) ∧ (1830786393656811592391579253≤K*h ∧ K*h≤1830786393656811609844833993)) ∧ (∀ i : ℕ, i<38 → ∀ b : Bool, let r : ℕ := 7631061658281823781858740085699372946083092693150335970296645480761569243097319033997390433840861110568798421457233660594637968924391789608024634382461313327028597429221141139677587541962004401452686260744091573600792405369117566849560397141521229809672625808531568936972570960844957824778493375933352656925554523817111102034204802287851546128761294824849741234348485686740688149004763638588143296276016505311585330746994261565956080001779928810234335519244321932911139555799886333672460352551823302969866353096709122806991683670157049906995346191852379108880349745934844127984349207583760930480040736207792859371299824581491513286820486168337727211907858462004710482718944239948647851310193401363269399537557171264597900379290394427248214575471782756196463697192276975121334957302582850475107780389630346446012666738348329835330323633386973033855276677927345821648420683756615984514500395010/2^(78*i); let n : ℕ := r%2^21; let q : ℕ := if b then r/2^46%2^32 else r/2^21%2^25; let x : ℝ := ∑ k ∈ Icc 2 n, |Λ k-1|/(if b then sqrt k else (k:ℝ)); (q:ℝ)/10^6≤x ∧ x≤(q+3:ℕ)/10^6)

def H2 : Prop := (let n : ℕ := 262144; let K : ℝ := 10^24; let a := ∑ k ∈ Icc 2 n, |Λ k-1|; let g := ∑ k ∈ Icc 2 n, |Λ k-1|/k; let h := ∑ k ∈ Icc 2 n, |Λ k-1|/sqrt k; (12476649250079015569476094≤K*log 262144 ∧ K*log 262144≤12476649250079015569566651) ∧ K*a≤477888975817635016584541668106 ∧ (∀ m : ℕ, 1 ≤ m → m ≤ n → (∑ k ∈ Icc 2 m, |Λ k-1|) ≤ 2*((m:ℝ)-1)) ∧ (17449983839991197009902800≤K*g ∧ K*g≤17449983839991197010175300) ∧ (1830786393656811592391579253≤K*h ∧ K*h≤1830786393656811609844833993)) → (let n : ℕ := 524288; let K : ℝ := 10^24; let a := ∑ k ∈ Icc 2 n, |Λ k-1|; let g := ∑ k ∈ Icc 2 n, |Λ k-1|/k; let h := ∑ k ∈ Icc 2 n, |Λ k-1|/sqrt k; (13169796430638960878867931≤K*log 524288 ∧ K*log 524288≤13169796430638960879028149) ∧ K*a≤961614986159989578764567702523 ∧ (∀ m : ℕ, 1 ≤ m → m ≤ n → (∑ k ∈ Icc 2 m, |Λ k-1|) ≤ 2*((m:ℝ)-1)) ∧ (18728661294368596694796265≤K*g ∧ K*g≤18728661294368596695337469) ∧ (2613350871834481995899820271≤K*h ∧ K*h≤2613350871834482014636111812)) ∧ (∀ i : ℕ, i<3 → ∀ b : Bool, let r : ℕ := 16797971747589021507576208030904328487961015696355599579270764957061955/2^(78*i); let n : ℕ := r%2^21; let q : ℕ := if b then r/2^46%2^32 else r/2^21%2^25; let x : ℝ := ∑ k ∈ Icc 2 n, |Λ k-1|/(if b then sqrt k else (k:ℝ)); (q:ℝ)/10^6≤x ∧ x≤(q+3:ℕ)/10^6)

set_option maxRecDepth 20000 in
theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro first second
  obtain ⟨seed,lo⟩ := first
  obtain ⟨bound,hi⟩ := second seed
  refine ⟨bound,?_⟩
  intro i h b
  by_cases low : i < 38
  · interval_cases i
    · exact lo 0 (by decide) b
    · exact lo 1 (by decide) b
    · exact lo 2 (by decide) b
    · exact lo 3 (by decide) b
    · exact lo 4 (by decide) b
    · exact lo 5 (by decide) b
    · exact lo 6 (by decide) b
    · exact lo 7 (by decide) b
    · exact lo 8 (by decide) b
    · exact lo 9 (by decide) b
    · exact lo 10 (by decide) b
    · exact lo 11 (by decide) b
    · exact lo 12 (by decide) b
    · exact lo 13 (by decide) b
    · exact lo 14 (by decide) b
    · exact lo 15 (by decide) b
    · exact lo 16 (by decide) b
    · exact lo 17 (by decide) b
    · exact lo 18 (by decide) b
    · exact lo 19 (by decide) b
    · exact lo 20 (by decide) b
    · exact lo 21 (by decide) b
    · exact lo 22 (by decide) b
    · exact lo 23 (by decide) b
    · exact lo 24 (by decide) b
    · exact lo 25 (by decide) b
    · exact lo 26 (by decide) b
    · exact lo 27 (by decide) b
    · exact lo 28 (by decide) b
    · exact lo 29 (by decide) b
    · exact lo 30 (by decide) b
    · exact lo 31 (by decide) b
    · exact lo 32 (by decide) b
    · exact lo 33 (by decide) b
    · exact lo 34 (by decide) b
    · exact lo 35 (by decide) b
    · exact lo 36 (by decide) b
    · exact lo 37 (by decide) b
  · have lower : 38 ≤ i := Nat.le_of_not_gt low
    interval_cases i
    · exact hi 0 (by decide) b
    · exact hi 1 (by decide) b
    · exact hi 2 (by decide) b
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
