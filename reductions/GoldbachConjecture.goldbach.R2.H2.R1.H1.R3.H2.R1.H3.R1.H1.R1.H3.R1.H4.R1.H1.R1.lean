import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1

/-! The certificate is joined at N = 524288. Its running bounds for the logarithm, total weight and two weighted sums initialize the second interval. -/
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
open Finset Real
open scoped ArithmeticFunction.vonMangoldt

def H1 : Prop := (let n : ℕ := 524288; let K : ℝ := 10^24; let a := ∑ k ∈ Icc 2 n, |Λ k-1|; let g := ∑ k ∈ Icc 2 n, |Λ k-1|/k; let h := ∑ k ∈ Icc 2 n, |Λ k-1|/sqrt k; (13169796430638960878867931≤K*log 524288 ∧ K*log 524288≤13169796430638960879028149) ∧ K*a≤961614986159989578764567702523 ∧ (∀ m : ℕ, 1 ≤ m → m ≤ n → (∑ k ∈ Icc 2 m, |Λ k-1|) ≤ 2*((m:ℝ)-1)) ∧ (18728661294368596694796265≤K*g ∧ K*g≤18728661294368596695337469) ∧ (2613350871834481995899820271≤K*h ∧ K*h≤2613350871834482014636111812)) ∧ (∀ i : ℕ, i<41 → ∀ b : Bool, let r : ℕ := 300721164551863076944027016694245017221394697168775986419818621347577017750976538604843606272150765433648336363434376150698694673491806001707341583169715748386884017971087656979903179666497403383637316480749977786922863630662381395587550044610967443621808502061173741732946102133659095751022302319959875293238360710390208059909964902865644991312941692547039012847334686910276171146942252101192169703626361949540630132465315004822681348406277214551889543194705898135069190349523212864074966806993553212676542896082466947695940253150173319629457437639568353315836683789599952429229895543477027294341707971522006303200979582012032750611082823292937514231474137903044315372737583553431042792766231381368103185332864849080752469452320907590272656132477419975602247373724612727287765742365525361723412440002486385738609009738372436213551344395352934488856424821846364827725250303485390049719956942534754529833103940915518047888288819394629883092002779382412839158284290/2^(78*i); let n : ℕ := r%2^21; let q : ℕ := if b then r/2^46%2^32 else r/2^21%2^25; let x : ℝ := ∑ k ∈ Icc 2 n, |Λ k-1|/(if b then sqrt k else (k:ℝ)); (q:ℝ)/10^6≤x ∧ x≤(q+3:ℕ)/10^6)

def H2 : Prop := (let n : ℕ := 524288; let K : ℝ := 10^24; let a := ∑ k ∈ Icc 2 n, |Λ k-1|; let g := ∑ k ∈ Icc 2 n, |Λ k-1|/k; let h := ∑ k ∈ Icc 2 n, |Λ k-1|/sqrt k; (13169796430638960878867931≤K*log 524288 ∧ K*log 524288≤13169796430638960879028149) ∧ K*a≤961614986159989578764567702523 ∧ (∀ m : ℕ, 1 ≤ m → m ≤ n → (∑ k ∈ Icc 2 m, |Λ k-1|) ≤ 2*((m:ℝ)-1)) ∧ (18728661294368596694796265≤K*g ∧ K*g≤18728661294368596695337469) ∧ (2613350871834481995899820271≤K*h ∧ K*h≤2613350871834482014636111812)) → (∀ n : ℕ, 1≤n → n≤2^20 → ∑ k ∈ Icc 2 n, |Λ k-1| ≤ 2*((n:ℝ)-1)) ∧ (∀ i : ℕ, i<4 → ∀ b : Bool, let r : ℕ := 7234484723814919340744179869783994143347404511491497977171318212425243645968910377859475346597/2^(78*i); let n : ℕ := r%2^21; let q : ℕ := if b then r/2^46%2^32 else r/2^21%2^25; let x : ℝ := ∑ k ∈ Icc 2 n, |Λ k-1|/(if b then sqrt k else (k:ℝ)); (q:ℝ)/10^6≤x ∧ x≤(q+3:ℕ)/10^6)

set_option maxRecDepth 20000 in
theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro first second
  obtain ⟨seed,lo⟩ := first
  obtain ⟨bound,hi⟩ := second seed
  refine ⟨bound,?_⟩
  intro i h b
  by_cases low : i < 41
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
    · exact lo 38 (by decide) b
    · exact lo 39 (by decide) b
    · exact lo 40 (by decide) b
  · have lower : 41 ≤ i := Nat.le_of_not_gt low
    interval_cases i
    · exact hi 0 (by decide) b
    · exact hi 1 (by decide) b
    · exact hi 2 (by decide) b
    · exact hi 3 (by decide) b
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
