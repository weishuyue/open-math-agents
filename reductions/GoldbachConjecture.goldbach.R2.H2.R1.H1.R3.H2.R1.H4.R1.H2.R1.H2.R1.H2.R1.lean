import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H2_R1

/- The left limit of ψ at n+1 is ψ(n). The square root is increasing, so
the lower guard at the next endpoint follows from the closed-interval bound. -/
namespace GoldbachPsiWalk

theorem gap_of_bound {L R : ℕ} (hL : 0 < L) (hLR : L ≤ R)
    (bound : ∀ x : ℝ, (L : ℝ) ≤ x → x ≤ R →
      |Chebyshev.psi x - x| ≤ (4/5) * Real.sqrt x) :
    (∀ n : ℕ, L ≤ n → n < R → ∃ a b : ℕ, 0 < a ∧ a ≤ n ∧ n < b ∧
      (∀ m : ℕ, a < m → m < b → ¬ IsPrimePow m) ∧
      Chebyshev.psi a - a ≤ (4/5)*Real.sqrt a ∧
      (b : ℝ) - Chebyshev.psi a ≤ (4/5)*Real.sqrt b) ∧
    |Chebyshev.psi R - R| ≤ (4/5)*Real.sqrt R := by
  constructor
  · intro n hn hnR
    have low : (L : ℝ) ≤ n := by exact_mod_cast hn
    have high : (n : ℝ) + 1 ≤ R := by exact_mod_cast (Nat.succ_le_of_lt hnR)
    refine ⟨n, n+1, hL.trans_le hn, le_rfl, Nat.lt_succ_self n, ?_, ?_, ?_⟩
    · intro m ha hb
      omega
    · exact (le_abs_self _).trans (bound n low (by linarith only [high]))
    · push_cast
      by_contra! bad
      let t := max (n : ℝ) (Chebyshev.psi n + (4/5)*Real.sqrt (n+1))
      have ht : t < (n : ℝ)+1 := max_lt_iff.mpr ⟨by linarith, by linarith only [bad]⟩
      let x := (t + (n:ℝ) + 1) / 2
      have tx : t < x := by dsimp [x]; linarith only [ht]
      have xb : x < (n:ℝ)+1 := by dsimp [x]; linarith only [ht]
      have nx : (n:ℝ) ≤ x := (le_max_left _ _).trans tx.le
      have fl : ⌊x⌋₊ = n := (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans nx)).mpr ⟨nx, xb⟩
      have px : Chebyshev.psi x = Chebyshev.psi n := by rw [Chebyshev.psi_eq_psi_coe_floor x, fl]
      have bnd := (neg_le_abs (Chebyshev.psi x-x)).trans (bound x (low.trans nx) (xb.le.trans high))
      have mono := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt xb.le) (by norm_num : (0:ℝ) ≤ 4/5)
      rw [px] at bnd
      have lower : Chebyshev.psi n + (4/5)*Real.sqrt (n+1) ≤ t := le_max_right _ _
      linarith only [lower,tx,bnd,mono]
  · exact bound R (by exact_mod_cast hLR) le_rfl

end GoldbachPsiWalk

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ((10013396693262983521053440538486993:ℕ):ℝ) ≤ ((1000000000000000000000000000000:ℕ):ℝ) * Chebyshev.psi (10000:ℕ) ∧ ((1000000000000000000000000000000:ℕ):ℝ) * Chebyshev.psi (10000:ℕ) ≤ ((10013396693263160145856910841316409:ℕ):ℝ) ∧
    ((9210340371976077481578637322766:ℕ):ℝ) ≤ ((1000000000000000000000000000000:ℕ):ℝ) * Real.log (10000:ℕ) ∧ ((1000000000000000000000000000000:ℕ):ℝ) * Real.log (10000:ℕ) ≤ ((9210340371976219110227839171900:ℕ):ℝ)

def H2 : Prop :=
  (((10013396693262983521053440538486993:ℕ):ℝ) ≤ ((1000000000000000000000000000000:ℕ):ℝ) * Chebyshev.psi (10000:ℕ) ∧ ((1000000000000000000000000000000:ℕ):ℝ) * Chebyshev.psi (10000:ℕ) ≤ ((10013396693263160145856910841316409:ℕ):ℝ) ∧
    ((9210340371976077481578637322766:ℕ):ℝ) ≤ ((1000000000000000000000000000000:ℕ):ℝ) * Real.log (10000:ℕ) ∧ ((1000000000000000000000000000000:ℕ):ℝ) * Real.log (10000:ℕ) ≤ ((9210340371976219110227839171900:ℕ):ℝ)) →
  (((10000041663657657182357308769541526478554:ℕ):ℝ) ≤ ((1000000000000000000000000000000:ℕ):ℝ) * Chebyshev.psi (10000000000:ℕ) ∧ ((1000000000000000000000000000000:ℕ):ℝ) * Chebyshev.psi (10000000000:ℕ) ≤ ((10000042576031513067834400412816526806254:ℕ):ℝ) ∧
    ((23025850929940351585686484898885:ℕ):ℝ) ≤ ((1000000000000000000000000000000:ℕ):ℝ) * Real.log (10000000000:ℕ) ∧ ((1000000000000000000000000000000:ℕ):ℝ) * Real.log (10000000000:ℕ) ≤ ((23025850929940493214335794934502:ℕ):ℝ)) ∧
  (∀ x : ℝ, (10000:ℕ) ≤ x → x ≤ (10000000000:ℕ) → |Chebyshev.psi x - x| ≤ (4/5)*Real.sqrt x)

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro anchor walk
  exact GoldbachPsiWalk.gap_of_bound (by decide) (by decide) (walk anchor).2

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
