import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H1_R1_H3_R1_H4_R1
import Mathlib

/-! Standalone local Goldbach H1 proof material. -/

section
namespace GoldbachClasses
open Finset ArithmeticFunction
theorem divisorClasses (n D f : ℕ) (hf : f ∣ n) (w : ℕ → ℤ) :
    ∑ d ∈ (Icc 1 D).filter (fun d => Nat.Coprime d n), w d =
      ∑ e ∈ (Icc 1 D).filter (fun e => e ∣ n), moebius e *
        ∑ d ∈ ((Icc 1 D).filter (fun d => Nat.Coprime d f)).filter (fun d => e ∣ d), w d := by
  let S := (Icc 1 D).filter (fun d => Nat.Coprime d f)
  let E := (Icc 1 D).filter (fun e => e ∣ n)
  have sf : (Icc 1 D).filter (fun d => Nat.Coprime d n) = S.filter (fun d => Nat.Coprime d n) := by
    ext d
    simp only [S, mem_filter]
    constructor
    · rintro ⟨hd, hn⟩
      exact ⟨⟨hd,hn.of_dvd_right hf⟩,hn⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  rw [sf, sum_filter]
  change _ = ∑ e ∈ E, moebius e * ∑ d ∈ S.filter (fun d => e ∣ d), w d
  simp_rw [sum_filter, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  have hd' := mem_Icc.mp (mem_filter.mp hd).1
  have hg : 0 < d.gcd n := Nat.gcd_pos_of_pos_left _ (by omega)
  have hdiv : E.filter (fun e => e ∣ d) = (d.gcd n).divisors := by
    ext e
    simp only [E, mem_filter, mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨_,hen⟩,hed⟩
      exact ⟨⟨hed,hen⟩,hg.ne'⟩
    · rintro ⟨⟨hed,hen⟩,_⟩
      exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hed (by omega), le_trans (Nat.le_of_dvd (by omega) hed) hd'.2⟩,hen⟩,hed⟩
  have hmu : (∑ e ∈ (d.gcd n).divisors, moebius e) = if d.Coprime n then 1 else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta]
    simp [ArithmeticFunction.one_apply, Nat.coprime_iff_gcd_eq_one]
  simp_rw [mul_ite, mul_zero]
  rw [← sum_filter, hdiv, ← sum_mul, hmu]
  split_ifs <;> simp
theorem largePrimeCard (n : ℕ) (hn : n ≤ 106527628) (hn0 : n ≠ 0) :
    (n.primeFactors.filter (17 ≤ ·)).card ≤ 6 := by
  let T := n.primeFactors.filter (17 ≤ ·)
  change T.card ≤ 6
  have hsub : T ⊆ n.primeFactors := filter_subset _ _
  have h1 : 17 ^ T.card ≤ T.prod id := by
    simpa using (Finset.prod_le_prod' (s:=T) (f:=fun _ => (17:ℕ)) (g:=id)
      (fun p hp => (mem_filter.mp hp).2))
  have h2 : T.prod id ∣ n :=
    dvd_trans (prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd n)
  have h3 := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h2
  by_contra! h
  have h4 : 17 ^ 7 ≤ (17 : ℕ) ^ T.card := Nat.pow_le_pow_right (by decide) (by omega)
  omega
theorem chargeLoss (S U T : Finset ℕ) (key : ℕ → ℕ) (c : ℕ → ℤ) (L : ℤ)
    (hLU : S ⊆ U) (hkey : ∀ e ∈ S, key e ∈ T)
    (hL : 0 ≤ L) (hT : T.card ≤ 6)
    (hbound : ∀ p ∈ T, ∑ e ∈ U.filter (fun e => key e = p), max 0 (-c e) ≤ L) :
    -(6 * L) ≤ ∑ e ∈ S, c e := by
  let loss := fun e => max 0 (-c e)
  have hneg : -(∑ e ∈ S, c e) ≤ ∑ e ∈ S, loss e := by
    rw [← sum_neg_distrib]
    exact sum_le_sum (fun e _ => le_max_right 0 (-c e))
  have hsum : ∑ e ∈ S, loss e ≤ ∑ p ∈ T, L := by
    rw [← sum_fiberwise_of_maps_to hkey loss]
    apply sum_le_sum
    intro p hp
    apply le_trans _ (hbound p hp)
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun e he => mem_filter.mpr ⟨hLU (mem_filter.mp he).1, (mem_filter.mp he).2⟩
    · exact fun e _ _ => le_max_left _ _
  have hmul : (T.card : ℤ) * L ≤ 6 * L := by
    apply mul_le_mul_of_nonneg_right _ hL
    exact_mod_cast hT
  simp only [sum_const, nsmul_eq_mul] at hsum
  omega
def primeKey (d : ℕ) := d.primeFactors.sup id
theorem primeKey_mem (e : ℕ) (he : 2 ≤ e) : primeKey e ∈ e.primeFactors := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : e ≠ 1)
  have hmem := Nat.mem_primeFactors.mpr ⟨hp,hd,(by omega : e ≠ 0)⟩
  simpa [primeKey] using (Finset.sup_mem_of_nonempty (f:=id) ⟨p,hmem⟩)
def largeClasses (D : ℕ) := (Icc 2 D).filter (fun e => Nat.Coprime e 30030)
theorem primeKey_maps (n D : ℕ) (hn : n ≠ 0) (e : ℕ)
    (he : e ∈ (largeClasses D).filter (fun e => e ∣ n)) :
    primeKey e ∈ n.primeFactors.filter (17 ≤ ·) := by
  obtain ⟨heU, hen⟩ := mem_filter.mp he
  obtain ⟨heI, heC⟩ := mem_filter.mp heU
  have hmem := primeKey_mem e (mem_Icc.mp heI).1
  have hP := (Nat.mem_primeFactors.mp hmem).1
  refine mem_filter.mpr ⟨Nat.primeFactors_mono hen hn hmem, ?_⟩
  by_contra! hlt
  have hsmall : ∀ j : Fin 17, (j : ℕ).Prime → (j : ℕ) ∣ 30030 := by decide +kernel
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨_, hP, (Nat.mem_primeFactors.mp hmem).2.1, hsmall ⟨_,hlt⟩ hP⟩) heC
def classWeight (D f : ℕ) (w : ℕ → ℤ) (e : ℕ) : ℤ :=
  moebius e * ∑ d ∈ ((Icc 1 D).filter (fun d => Nat.Coprime d f)).filter (fun d => e ∣ d), w d
theorem classWeight_zero (n D e : ℕ) (w : ℕ → ℤ) (hen : e ∣ n) (he : ¬ e.Coprime 30030) :
    classWeight D (n.gcd 30030) w e = 0 := by
  obtain ⟨p,hp,hpe,hps⟩ := Nat.Prime.not_coprime_iff_dvd.mp he
  have hpgn := Nat.dvd_gcd (hpe.trans hen) hps
  have hempty : ((Icc 1 D).filter (fun d => Nat.Coprime d (n.gcd 30030))).filter (fun d => e ∣ d) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨hdF,hed⟩ := mem_filter.mp hd
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpe.trans hed,hpgn⟩) (mem_filter.mp hdF).2
  simp [classWeight, hempty]
theorem uniformBound (n D : ℕ) (w : ℕ → ℤ) (L target : ℤ)
    (hn : n ≠ 0) (hn' : n ≤ 106527628) (hD : 1 ≤ D) (hL : 0 ≤ L)
    (hb : target + 6*L ≤ classWeight D (n.gcd 30030) w 1)
    (hrow : ∀ p ∈ (largeClasses D).image primeKey,
      ∑ e ∈ (largeClasses D).filter (fun e => primeKey e = p),
        max 0 (-classWeight D (n.gcd 30030) w e) ≤ L) :
    target ≤ ∑ d ∈ (Icc 1 D).filter (fun d => Nat.Coprime d n), w d := by
  let c := classWeight D (n.gcd 30030) w
  let U := largeClasses D
  let S := U.filter (fun e => e ∣ n)
  let A := (Icc 1 D).filter (fun e => e ∣ n)
  have hsub : S ⊆ A.erase 1 := by
    intro e he
    obtain ⟨hu,hen⟩ := mem_filter.mp he
    have hei := mem_Icc.mp (mem_filter.mp hu).1
    exact mem_erase.mpr ⟨by omega, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hei.2⟩,hen⟩⟩
  have hsame : ∑ e ∈ S, c e = ∑ e ∈ A.erase 1, c e := by
    apply sum_subset hsub
    intro e he hnot
    obtain ⟨hne,ha⟩ := mem_erase.mp he
    obtain ⟨hi,hen⟩ := mem_filter.mp ha
    have hei := mem_Icc.mp hi
    apply classWeight_zero n D e w hen
    intro hc
    apply hnot
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hei.2⟩,hc⟩,hen⟩
  let T := n.primeFactors.filter (17 ≤ ·)
  have hrow' : ∀ p ∈ T, ∑ e ∈ U.filter (fun e => primeKey e = p), max 0 (-c e) ≤ L := by
    intro p hp
    by_cases h : p ∈ U.image primeKey
    · exact hrow p h
    · have hnil : U.filter (fun e => primeKey e = p) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        exact h (mem_image.mpr ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2⟩)
      simpa [hnil] using hL
  have hh := chargeLoss S U T primeKey c L (filter_subset _ _) (primeKey_maps n D hn)
    hL (largePrimeCard n hn' hn) hrow'
  have h1 : 1 ∈ A := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide, hD⟩,one_dvd _⟩
  have hs := sum_erase_add A c h1
  rw [divisorClasses n D (n.gcd 30030) (Nat.gcd_dvd_left ..) w]
  change target ≤ ∑ e ∈ A, c e
  change target + 6 * L ≤ c 1 at hb
  omega
theorem classWeight_multiples (D f e : ℕ) (w : ℕ → ℤ) (he : 0 < e) :
    classWeight D f w e =
      moebius e * ∑ k ∈ (Icc 1 (D/e)).filter (fun k => (k*e).Coprime f), w (k*e) := by
  unfold classWeight
  congr 1
  apply sum_bij' (fun d _ => d/e) (fun k _ => k*e)
  · intro d hd
    obtain ⟨hF,hed⟩ := mem_filter.mp hd
    obtain ⟨hI,hC⟩ := mem_filter.mp hF
    have h := mem_Icc.mp hI
    have hdpos : 0 < d/e := Nat.div_pos (Nat.le_of_dvd (by omega) hed) he
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hdpos, Nat.div_le_div_right h.2⟩,by simpa [Nat.div_mul_cancel hed] using hC⟩
  · intro k hk
    obtain ⟨hI,hC⟩ := mem_filter.mp hk
    obtain ⟨hk1,hkD⟩ := mem_Icc.mp hI
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hk1 he, (Nat.le_div_iff_mul_le he).mp hkD⟩,hC⟩,dvd_mul_left _ _⟩
  · intro d hd
    exact Nat.div_mul_cancel (mem_filter.mp hd).2
  · intro k _
    exact Nat.mul_div_cancel k he
  · intro d hd
    rw [Nat.div_mul_cancel (mem_filter.mp hd).2]
def smallMasks := (Nat.divisors 30030).filter Even
theorem mask_mem (n : ℕ) (he : Even n) : n.gcd 30030 ∈ smallMasks := by
  apply mem_filter.mpr
  exact ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,by decide⟩,
    even_iff_two_dvd.mpr (Nat.dvd_gcd (even_iff_two_dvd.mp he) (by decide))⟩
end GoldbachClasses
namespace GoldbachSlabTable
open Finset ArithmeticFunction GoldbachClasses
def packedWeights : ℕ := 0x800080007eb880a380007f3181847f08800080a480007f4f80008126816b7f30800080a57eb3800080007f4681f580a6800080007eb07f3b800080a781a68119800080a87d987f2c800080008177800080007f397eac812180007f2a800080aa80007eff80007f44800080ab8181800080007f47820680ac80007efc819780ac800080fc7ea47efb800080007d5d80ae800080007ea2800080007f3f7ea07ef8800080af80007f318000814f7e9e7f3b800080b07dd08000800080b182177f208000813e81917f3e80007f407e99813080007f1e821e7f3d8000800081c87f2b800080b47e948159800080b5800080b680007eed7e9280b6800080008194800080007f357d357f32800080007e8d7f17800080b97e8b814c800080b97d6680ba8000800081bb80bb80007f3680007ee5800080008000800080007ee37e848000800080bd7e83800080007f108240800080007ee081e380bf800080c081c88000800080c0824680c1800080007e7a7f2e80007f0b81b77eda800080c3800080c380007ed881b6812b80007f247e74800080007f297d2480c68000817b7e717f2480007f1481f97ed3800080c8825d7f038000800081bf7f1f80007f257e6a816b80008000800080cb80007ecd7d7180cc80007f1e7e64800080007f0d826d80ce800081647e6080cf80007efa81d17ec6800080d080007f09800080007e5b7ef7800080d281f48169800080d380007f13800080007e5580d480007f18821c8000800080d68000800080007ebb80007f01800080d87e4d7eb9800081437cd67f1480008000822a80db80007efd7e4781a480007f10800080dd80007eb27e427f0e80007ee77e408000800080df7c917f0880007eac80007ee4800080e182017eaa80007ef482ae80e3800080007e3580e480007eff82457ea580007f06800081638000818f7e2e80e8800080e9822b800080007ed982c480ea800081a980007ef8800080ec821281c6800080ee82cf80ee800080008220800080007ed17e1d7e94800080f180007ef7800081a67e17800080007edf7e158000800080f582e880f6800081d97e0f80f780007eec827781c3800080f982f4800080008000825780fb800080fc823c7e8180008188800080fe80007e7e82897ee8800081007dfb800080007ede830e7ece80007e78800081048000800082717e74800081077bee8107800080007dec7eb18000810a7de981d380007ed68000810c800082067de27ec080007ed780008000800081107bf57ea780007e627dd88113800080007dd57e5e80007ea1834a7eca8000800082c8800080007ecb7dca80008000811a8000811c80007e5182ab7ebe80007e957dbf800080007eaa7b80812180008000829b7e90800081247db37e4580008126837e7ea28000800082a57eb88000812a80007e3c8000812c80007e83800082287d9e7ead800081307d9a80008000800083a47ea580007e2d83167e90800081377d8d825c800081397b46813a800080007d84813d800081f67d807e1d80007e968000814180007e187d757e658000814582ed80008000814783e57e9480008280831c814b8000814d8353825480007e7183fe8000800080007d5681538000815583187dfa80007e4d80007e6680007df48378815c80007e75834c800080007e76843081618000828e7d35816480007e3a7d2f7de080007e6e7a42816a800080007d2282498000816f7d1c7dd28000817380007e5e80008000836b817780007e3f83ca80008000817d848a7e1b800080007cfa8000800081847cf382d280007e0f84a98189800080008000818d8000818f7cdc83108000800080007e3480007d998000819980007df77cc380008000819f794c7e0e80007d857cb2800080007e2584097d7c80007e18851d81ae800080007c9881b2800081b484687d66800081b980007dcb80007d5c7c7a7de880007e007c70800080007dbb800081cb80007d4584ab800080007dd28459839e800081d885a681db800080007c3b81e1800080007c2f8397800081ea800081ec80007d1184c47d84800081f67c09800080007d9e86188200800083fe7bef7dad8000820a80007ce380007da486598000800080008000821b8000821f85427cc380007d418000822b8000842e85b48232800082367b8680008000823f86ea7d6680007c8a7b637d3d80007d0c7b527c758000825a75b57d41800080007b2d7cec80007d137b177c49800082768000827c800085107aed82868000828c86b8800080007cf988087ca580007bfb86aa82a9800082af7a8e7be180008000888082c28000800087688000800082d77a3b85e3800082e680007c7080007b7d7a0082fc80007c1d87c08000800083168000831f8000800079987be480007c2c79757b088000834c8a5183568000800079227bd080008376895a7aa78000838c8000800080007a707899800080007b657865800080007b028c2383e4800079f58ad984028000841077b688f08000842f8d588442800080008000846580007a2776de790480007a35800084b4800078a076307994800084f975d380008000852a90c0794c8000800074f185808000859d9055771d800085e0934c77f580008000734486518000867b729b759c800076b980008709800074a080008000800087b76fe88000800088439cc0888c800071e06d5589408000724a6ba06fd980008a91a7408b128000800066ea800080008d226366688080008f0e80009050800060a0575593aa800096194ac0800080009dd52d00a5008000b280c0007f008000
def weight (d : ℕ) : ℤ := Int.ofNat ((packedWeights >>> (16*d)) % 65536) - 32768
namespace GoldbachBundlePrivate1
private def masks : Finset ℕ := {2,6,10,14,22,26,30,42,66,70,78,110,130,154,182,210,286,330,390,462,546,770,858,910,1430,2002,2310,2730,4290,6006,10010,30030}
end GoldbachBundlePrivate1
open GoldbachBundlePrivate1
namespace GoldbachBundlePrivate1
private def keys : Finset ℕ := {17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997}
end GoldbachBundlePrivate1
namespace GoldbachBundlePrivate1
private def fiber (p : ℕ) : Finset ℕ := match p with
  | 17 => {17,289}
  | 19 => {19,323,361}
  | 23 => {23,391,437,529}
  | 29 => {29,493,551,667,841}
  | 31 => {31,527,589,713,899,961}
  | 37 => {37,629,703,851}
  | 41 => {41,697,779,943}
  | 43 => {43,731,817,989}
  | 47 => {47,799,893}
  | 53 => {53,901}
  | q => {q}
end GoldbachBundlePrivate1
def lim (f : ℕ) : ℤ := match f with
  | 2 => 1017
  | 6 => 1017
  | 10 => 1017
  | 14 => 1017
  | 22 => 1017
  | 26 => 1017
  | 30 => 1144
  | 42 => 1017
  | 66 => 1017
  | 70 => 1017
  | 78 => 1017
  | 110 => 1017
  | 130 => 1017
  | 154 => 1017
  | 182 => 1017
  | 210 => 1851
  | 286 => 1017
  | 330 => 1604
  | 390 => 1538
  | 462 => 1316
  | 546 => 1250
  | 770 => 1017
  | 858 => 1017
  | 910 => 1017
  | 1430 => 1017
  | 2002 => 1017
  | 2310 => 2311
  | 2730 => 2245
  | 4290 => 1998
  | 6006 => 1710
  | 10010 => 1017
  | 30030 => 2705
  | _ => 0
namespace GoldbachBundlePrivate1
private def signedMu (d : ℕ) : ℤ := Int.ofNat ((0x161891909258169012945a19199058181296165a91929250909a189492111a145a9692121419955a5258581050169891181a5a129890949a151a1a58121891969011961851599292941a191a9a52999098161899121058119010145a91925a501218105410911892589914921692191299529a1698945a51189a5a1492909491919292549892121612991a9050901018561099981858121a9a161291941850965218151215991a529a58981610919a9a591858101616111892581291985510991012509a9a92969a911210589812941452119a1851169a901690915a5a58181210151a991a92509610909612991952501a1a901652911a1252109 >>> (2*d)) % 4) - 1
end GoldbachBundlePrivate1
namespace GoldbachBundlePrivate1
private def quick (f e : ℕ) : ℤ := signedMu e *
    ∑ k ∈ Icc 1 (1000/e), if (k*e).Coprime f then weight (k*e) else 0
end GoldbachBundlePrivate1
namespace GoldbachBundlePrivate1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem signedMuEq : ∀ j : Fin 1001, signedMu j = moebius j := by decide +kernel
end GoldbachBundlePrivate1
namespace GoldbachBundlePrivate1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem quick_eq (f e : ℕ) (he : 0 < e) (h'e : e ≤ 1000) :
    quick f e = classWeight 1000 f weight e := by
  rw [classWeight_multiples _ _ _ _ he, sum_filter]
  exact congrArg (· * _) (signedMuEq ⟨e, by omega⟩)
end GoldbachBundlePrivate1
namespace GoldbachBundlePrivate1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem small_subset : smallMasks ⊆ masks := by decide +kernel
end GoldbachBundlePrivate1
namespace GoldbachBundlePrivate1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem keys_cover : ∀ e ∈ largeClasses 1000, primeKey e ∈ keys ∧ e ∈ fiber (primeKey e) := by
  decide +kernel
end GoldbachBundlePrivate1
namespace GoldbachBundlePrivate1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem numerics : ∀ f ∈ masks, 0 ≤ lim f ∧ 24576 + 6*lim f ≤ quick f 1 ∧
    ∀ p ∈ keys, ∑ e ∈ fiber p, max 0 (-quick f e) ≤ lim f := by decide +kernel
end GoldbachBundlePrivate1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem slabInt (n : ℕ) (hen : Even n) (hn : n ≠ 0) (hu : n ≤ 106527628) :
    (24576 : ℤ) ≤ ∑ d ∈ (Icc 1 1000).filter (fun d => Nat.Coprime d n), weight d := by
  let f := n.gcd 30030
  have hf : f ∈ masks := small_subset (mask_mem n hen)
  obtain ⟨hL,hbase,hmax⟩ := numerics f hf
  rw [quick_eq _ _ (by decide) (by decide)] at hbase
  apply uniformBound n 1000 weight (lim f) 24576 hn hu (by decide) hL hbase
  intro p hp
  obtain ⟨e0,he0,rfl⟩ := mem_image.mp hp
  apply le_trans _ (hmax _ (keys_cover e0 he0).1)
  let S := (largeClasses 1000).filter (fun e => primeKey e = primeKey e0)
  calc
    _ = ∑ e ∈ S, max 0 (-quick f e) := by
      refine sum_congr rfl fun e he => ?_
      have hi := mem_Icc.mp (mem_filter.mp (mem_filter.mp he).1).1
      rw [quick_eq _ _ (by omega) hi.2]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro e he
        obtain ⟨he',hkey⟩ := mem_filter.mp he
        exact hkey ▸ (keys_cover e he').2
      · intro e he h
        exact le_max_left _ _
end GoldbachSlabTable
namespace GoldbachTransfer
open Finset
theorem padded (f : ℕ → ℚ) (n D : ℕ) (hn : Even n) (hD : 1000 ≤ D) (hD' : D ≤ 1026)
    (hbase : 96 ≤ ∑ d ∈ (Icc 1 1000).filter (fun d => Nat.Coprime d n), f d)
    (hcost : -3 ≤ ∑ d ∈ Icc 1001 1026, if Odd d then min 0 (f d) else 0) :
    93 ≤ ∑ d ∈ (Icc 1 D).filter (fun d => Nat.Coprime d n), f d := by
  let S := (Icc 1 1000).filter (fun d => Nat.Coprime d n)
  let T := (Icc 1 D).filter (fun d => Nat.Coprime d n)
  let pay := fun d => if Odd d then min 0 (f d) else 0
  have hST : S ⊆ T := fun d hd => by
    obtain ⟨hd, hc⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hd).1, (mem_Icc.mp hd).2.trans hD⟩, hc⟩
  have hsub : T \ S ⊆ Icc 1001 1026 := by
    intro d hd
    obtain ⟨ht,hs⟩ := mem_sdiff.mp hd
    obtain ⟨hi,hc⟩ := mem_filter.mp ht
    have hi' := mem_Icc.mp hi
    apply mem_Icc.mpr
    constructor
    · by_contra! h
      exact hs (mem_filter.mpr ⟨mem_Icc.mpr ⟨hi'.1, by omega⟩,hc⟩)
    · omega
  have hpay : ∑ d ∈ Icc 1001 1026, pay d ≤ ∑ d ∈ T \ S, f d := by
    calc
      _ ≤ ∑ d ∈ T \ S, pay d := by
        apply neg_le_neg_iff.mp
        rw [← sum_neg_distrib, ← sum_neg_distrib]
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro d hd h
        dsimp [pay]
        split_ifs <;> simp
      _ ≤ _ := by
        apply sum_le_sum
        intro d hd
        have hc := (mem_filter.mp (mem_sdiff.mp hd).1).2
        have ho : Odd d := by
          by_contra! h
          have hv : Even d := Nat.not_odd_iff_even.mp h
          exact (Nat.Prime.not_coprime_iff_dvd.mpr
              ⟨2,Nat.prime_two,even_iff_two_dvd.mp hv,even_iff_two_dvd.mp hn⟩) hc
        simp [pay,ho]
  have h := sum_sdiff hST (f := f)
  change 96 ≤ ∑ d ∈ S, f d at hbase
  change -3 ≤ ∑ d ∈ Icc 1001 1026, pay d at hcost
  change 93 ≤ ∑ d ∈ T, f d
  linarith
theorem d_bounds (n : ℕ) (hl : 100000000 ≤ n) (hu : n ≤ 106527628) :
    1000 ≤ Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) ∧ Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) ≤ 1026 := by
  let q := Nat.sqrt (Nat.sqrt n)
  have hqL : 100 ≤ q := (by decide +kernel : Nat.sqrt (Nat.sqrt 100000000) = 100) ▸ Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt hl)
  have hqU : q ≤ 101 := (by decide +kernel : Nat.sqrt (Nat.sqrt 106527628) = 101) ▸ Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt hu)
  change 1000 ≤ Nat.sqrt (n/q) ∧ Nat.sqrt (n/q) ≤ 1026
  by_cases hq : q = 100
  · have lt : n < 104060401 := by
      by_contra! h
      have h' := Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt h)
      change Nat.sqrt (Nat.sqrt 104060401) ≤ q at h'
      have x : Nat.sqrt (Nat.sqrt 104060401) = 101 := by decide +kernel
      omega
    rw [hq]
    constructor
    · exact (by decide +kernel : Nat.sqrt (100000000/100) = 1000) ▸ Nat.sqrt_le_sqrt (Nat.div_le_div_right (c:=100) hl)
    · have x : n ≤ 104060400 := by omega
      exact le_trans (Nat.sqrt_le_sqrt (Nat.div_le_div_right (c:=100) x)) (by decide +kernel)
  · have h : q = 101 := by omega
    have lo : 101000000 ≤ n := by
      by_contra! hlow
      have h' : n ≤ 100999999 := by omega
      have hh := Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt h')
      change q ≤ Nat.sqrt (Nat.sqrt 100999999) at hh
      have x : Nat.sqrt (Nat.sqrt 100999999) = 100 := by decide +kernel
      omega
    rw [h]
    constructor
    · exact (by decide +kernel : Nat.sqrt (101000000/101) = 1000) ▸ Nat.sqrt_le_sqrt (Nat.div_le_div_right (c:=101) lo)
    · exact le_trans (Nat.sqrt_le_sqrt (Nat.div_le_div_right (c:=101) hu)) (by decide +kernel)
end GoldbachTransfer
namespace GoldbachLogCertificate
open Finset ArithmeticFunction
def k (d : ℕ) := Nat.log2 (d ^ 64)
def coeff (d : ℕ) : ℚ :=
  let w := -(moebius d)
  let j := if 0 ≤ w then k d else k d + 1
  (w : ℚ) * (j : ℚ) / (Nat.totient d : ℚ)
namespace GoldbachBundlePrivate1
private theorem logBounds (d : ℕ) (hd : 0 < d) :
    (k d : ℝ) * Real.log 2 ≤ 64 * Real.log d ∧
      64 * Real.log d ≤ ((k d : ℝ) + 1) * Real.log 2 := by
  have hpos : 0 < d ^ 64 := pow_pos hd 64
  have hlo : (2 : ℝ) ^ (k d) ≤ (d : ℝ) ^ 64 := by
    exact_mod_cast Nat.log2_self_le (Nat.ne_of_gt hpos)
  have hhi : (d : ℝ) ^ 64 ≤ (2 : ℝ) ^ (k d + 1) := by
    exact_mod_cast (Nat.lt_log2_self (n := d ^ 64)).le
  have a := Real.log_le_log (by positivity) hlo
  have b := Real.log_le_log (by positivity) hhi
  rw [Real.log_pow, Real.log_pow] at a b
  push_cast at a b
  exact ⟨a,b⟩
end GoldbachBundlePrivate1
open GoldbachBundlePrivate1
namespace GoldbachBundlePrivate1
private theorem coeff_bound (d : ℕ) (hd : 0 < d) :
    (coeff d : ℝ) * Real.log 2 ≤
      64 * (-((moebius d : ℤ) : ℝ) * Real.log d / (Nat.totient d : ℝ)) := by
  obtain ⟨hlo,hhi⟩ := logBounds d hd
  have ht : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr hd
  unfold coeff
  dsimp only
  split_ifs with h
  · push_cast
    have hw : (0 : ℝ) ≤ -((moebius d : ℤ) : ℝ) := by exact_mod_cast h
    have hm := mul_le_mul_of_nonneg_left hlo hw
    field_simp [ht]
    linarith only [hm]
  · push_cast
    have hw : -((moebius d : ℤ) : ℝ) ≤ (0 : ℝ) := by exact_mod_cast (le_of_not_ge h)
    have hm := mul_le_mul_of_nonpos_left hhi hw
    field_simp [ht]
    linarith only [hm]
end GoldbachBundlePrivate1
theorem certified (n D : ℕ)
    (hc : 93 ≤ ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d n), coeff d) :
    (1 : ℝ) < -(∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d n),
      (moebius d : ℝ) * Real.log d / (Nat.totient d : ℝ)) := by
  let S := (Finset.Icc 1 D).filter (fun d => Nat.Coprime d n)
  have hc' : (93 : ℝ) ≤ ∑ d ∈ S, (coeff d : ℝ) := by exact_mod_cast hc
  have h := Finset.sum_le_sum (s := S) (fun d hd => coeff_bound d (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1)
  rw [← Finset.sum_mul, ← Finset.mul_sum] at h
  have hneg : (∑ d ∈ S, -((moebius d : ℤ) : ℝ) * Real.log d / (Nat.totient d : ℝ))
      = -(∑ d ∈ S, (moebius d : ℝ) * Real.log d / (Nat.totient d : ℝ)) := by
    simp only [neg_mul, neg_div, Finset.sum_neg_distrib]
  rw [hneg] at h
  have hlo := mul_le_mul_of_nonneg_right hc' (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  change (1 : ℝ) < -(∑ d ∈ S, (moebius d : ℝ) * Real.log d / (Nat.totient d : ℝ))
  linarith only [h, hlo, Real.log_two_gt_d9]
open GoldbachSlabTable
namespace GoldbachBundlePrivate1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem weight_bounds : ∀ d : Fin 1001, ((weight (d:ℕ) : ℤ) : ℚ) ≤ 256 * coeff d := by
  have blocks : ∀ q : Fin 32, ∀ j : Fin 32,
      let d := min ((j:ℕ) + 32 * (q:ℕ)) 1000
      ((weight d : ℤ) : ℚ) ≤ 256 * coeff d := by
    intro q
    fin_cases q <;> decide +kernel
  intro d
  let q : Fin 32 := ⟨d.val / 32, by have := d.isLt; omega⟩
  let j : Fin 32 := ⟨d.val % 32, Nat.mod_lt _ (by decide)⟩
  have rebuild : min ((j:ℕ) + 32 * (q:ℕ)) 1000 = (d:ℕ) := by
    dsimp [j,q]
    have := d.isLt
    omega
  simpa only [rebuild] using blocks q j
end GoldbachBundlePrivate1
namespace GoldbachBundlePrivate1
private theorem checked_slab (n : ℕ)
    (h : (24576 : ℤ) ≤ ∑ d ∈ (Finset.Icc 1 1000).filter (fun d => Nat.Coprime d n), weight d) :
    (96 : ℚ) ≤ ∑ d ∈ (Finset.Icc 1 1000).filter (fun d => Nat.Coprime d n), coeff d := by
  have hi : (24576 : ℚ) ≤ ∑ d ∈ (Finset.Icc 1 1000).filter (fun d => Nat.Coprime d n), ((weight d : ℤ) : ℚ) := by exact_mod_cast h
  have hs := Finset.sum_le_sum (s := (Finset.Icc 1 1000).filter (fun d => Nat.Coprime d n))
      (g := fun d => 256 * coeff d) (f := fun d => ((weight d : ℤ) : ℚ)) (fun d hd => by
        exact weight_bounds ⟨d, by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2; omega⟩)
  rw [← Finset.mul_sum] at hs
  linarith
end GoldbachBundlePrivate1
theorem newRange (n : ℕ) (he : Even n) (hl : 100000000 ≤ n) (hu : n ≤ 106527628) :
    (1 : ℝ) < -(∑ d ∈ (Finset.Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter
       (fun d => Nat.Coprime d n), (moebius d : ℝ) * Real.log d / (Nat.totient d : ℝ)) := by
  obtain ⟨h1,h2⟩ := GoldbachTransfer.d_bounds n hl hu
  apply certified
  apply GoldbachTransfer.padded coeff n _ he h1 h2
  · exact checked_slab n (slabInt n he (by omega) hu)
  · decide +kernel
end GoldbachLogCertificate
end

section
namespace GoldbachMoebiusSieve
open ArithmeticFunction
def stamp (p : ℕ) : ℕ → Array ℕ → Array ℕ
  | 0, a => a
  | k+1, a => stamp p k (a.setIfInBounds (p*(k+1)) p)
namespace GoldbachBundlePrivate2
private theorem stamp_size (p k : ℕ) (a : Array ℕ) : (stamp p k a).size = a.size := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp [stamp, ih]
end GoldbachBundlePrivate2
open GoldbachBundlePrivate2
namespace GoldbachBundlePrivate2
private theorem stamp_hit (p k j : ℕ) (a : Array ℕ) (hp : 0 < p)
    (hj : 0 < j) (hk : j ≤ k) (ha : p*j < a.size) :
    (stamp p k a)[p*j]? = some p := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    by_cases h : j ≤ k
    · exact ih _ h (by simpa using ha)
    · have he : j = k+1 := by omega
      subst j
      have keep (t : ℕ) (ht : t ≤ k) (b : Array ℕ) :
          (stamp p t b)[p*(k+1)]? = b[p*(k+1)]? := by
        induction t generalizing b with
        | zero => rfl
        | succ t it =>
          rw [stamp, it (by omega)]
          apply Array.getElem?_setIfInBounds_ne
          exact Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left (by omega) hp)
      rw [stamp, keep k le_rfl, Array.getElem?_setIfInBounds_self_of_lt ha]
end GoldbachBundlePrivate2
namespace GoldbachBundlePrivate2
private theorem stamp_miss (p k n : ℕ) (a : Array ℕ) (hd : ¬p ∣ n) :
    (stamp p k a)[n]? = a[n]? := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [stamp, ih]
    apply Array.getElem?_setIfInBounds_ne
    intro h
    exact hd ⟨k+1,h.symm⟩
end GoldbachBundlePrivate2
def table (N : ℕ) : ℕ → Array ℕ
  | 0 => Array.replicate (N+1) 0
  | k+1 =>
    let a := table N k
    if (k+1).Prime then stamp (k+1) (N/(k+1)) a else a
namespace GoldbachBundlePrivate2
private theorem table_size (N k : ℕ) : (table N k).size = N+1 := by
  induction k with
  | zero => simp [table]
  | succ k ih => simp only [table]; split <;> simp [stamp_size, ih]
end GoldbachBundlePrivate2
namespace GoldbachBundlePrivate2
private theorem table_spec (N k n : ℕ) (hn : 0<n) (hN : n≤N) :
    let p := ((table N k)[n]?).getD 0
    (p.Prime ∧ p ∣ n) ∨ (p = 0 ∧ ∀ q ≤ k, q.Prime → ¬q ∣ n) := by
  induction k with
  | zero =>
    simp [table, Nat.not_prime_zero, show n<N+1 by omega]
  | succ k ih =>
    by_cases hp : (k+1).Prime
    · simp only [table, if_pos hp]
      by_cases hd : k+1 ∣ n
      · obtain ⟨j,hj⟩ := hd
        have pos : 0 < j := by by_contra! hh; simp [show j=0 by omega] at hj; omega
        have bound : j ≤ N/(k+1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [hj,Nat.mul_comm] using hN)
        have hi : (k+1)*j < (table N k).size := by rw [←hj, table_size]; omega
        rw [hj,stamp_hit _ _ _ _ (by omega) pos bound hi]
        exact Or.inl ⟨hp,dvd_mul_right _ _⟩
      · rw [stamp_miss _ _ _ _ hd]
        exact ih.imp_right fun ⟨hz,h⟩ => ⟨hz,fun q hq pq => by
          by_cases e : q=k+1
          · simpa [e] using hd
          · exact h q (by omega) pq⟩
    · simp only [table, if_neg hp]
      exact ih.imp_right fun ⟨hz,h⟩ => ⟨hz,fun q hq pq => by
        have : q ≠ k+1 := fun he => hp (he ▸ pq)
        exact h q (by omega) pq⟩
end GoldbachBundlePrivate2
def factor (a : Array ℕ) (n : ℕ) :=
  let p := (a[n]?).getD 0
  if p=0 then n else p
theorem factor_spec (N n : ℕ) (hn : 2≤n) (hN : n≤N) :
    (factor (table N N.sqrt) n).Prime ∧ factor (table N N.sqrt) n ∣ n := by
  rcases table_spec N N.sqrt n (by omega) hN with h|⟨hz,h⟩
  · simpa [factor, h.1.ne_zero] using h
  · simp only [factor, hz, if_true, dvd_refl, and_true]
    by_contra hnp
    have hle : n.minFac ≤ N.sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.minFac_sq_le_self (by omega : 0<n) hnp])
    exact h _ hle (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _)
def value (a : Array ℕ) : ℕ → ℕ → ℤ
  | 0, n => if n = 1 then 1 else 0
  | fuel+1, n =>
    if n ≤ 1 then (n : ℤ) else
      let p := factor a n
      let q := n/p
      if q % p = 0 then 0 else -value a fuel q
theorem value_spec (N fuel n : ℕ) (hN : n ≤ N) (hf : n < 2^(fuel+1)) :
    value (table N N.sqrt) fuel n = moebius n := by
  induction fuel generalizing n with
  | zero =>
    have h : n=0 ∨ n=1 := by norm_num at hf; omega
    rcases h with rfl|rfl <;> simp [value]
  | succ k ih =>
    by_cases h : n ≤ 1
    · have hh : n=0 ∨ n=1 := by omega
      rcases hh with rfl|rfl <;> simp [value]
    let p := factor (table N N.sqrt) n
    let q := n/p
    obtain ⟨hp,hd⟩ := factor_spec N n (by omega) hN
    have hp' : p.Prime := hp
    have eqn : p*q=n := Nat.mul_div_cancel' hd
    have le : q ≤ n := Nat.div_le_self ..
    have small : q < 2^(k+1) := by
      rw [pow_succ] at hf
      nlinarith [hp'.two_le, Nat.mul_le_mul_right q hp'.two_le]
    change (if n≤1 then _ else if q%p=0 then _ else -value _ k q) = _
    rw [if_neg h]
    by_cases dup : p ∣ q
    · rw [if_pos (Nat.dvd_iff_mod_eq_zero.mp dup)]
      symm
      apply moebius_eq_zero_of_not_squarefree
      intro sf
      apply Nat.squarefree_iff_prime_squarefree.mp sf p hp'
      rw [← eqn]
      exact mul_dvd_mul_left p dup
    · rw [if_neg (dup ∘ Nat.dvd_iff_mod_eq_zero.mpr), ih q (le.trans hN) small]
      conv_rhs => rw [←eqn, isMultiplicative_moebius.map_mul_of_coprime (hp'.coprime_iff_not_dvd.mpr dup),
        moebius_apply_prime hp']
      ring
end GoldbachMoebiusSieve
end

section
namespace GoldbachPrimeBitset
def progression (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 =>
    let row := progression p t
    row ||| (row <<< (p * 2^t))
theorem progression_spec (p t n : ℕ) :
    (progression p t).testBit n = true ↔ ∃ j < 2^t, n = p*j := by
  induction t generalizing n with
  | zero => simp [progression, Nat.testBit_one_eq_true_iff_self_eq_zero]
  | succ t ih =>
    simp only [progression, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, ih, pow_succ]
    constructor
    · rintro (⟨j,hj,eq⟩ | ⟨hle,j,hj,eq⟩)
      · exact ⟨j,by omega,eq⟩
      · refine ⟨2^t+j,by omega,?_⟩
        rw [Nat.mul_add]
        omega
    · rintro ⟨j,hj,rfl⟩
      by_cases h : j < 2^t
      · exact Or.inl ⟨j,h,rfl⟩
      · right
        have le : 2^t ≤ j := by omega
        exact ⟨Nat.mul_le_mul_left _ le, j-2^t, by omega, (Nat.mul_sub _ _ _).symm⟩
theorem progression_mul (p t : ℕ) (hp : 0 < p) :
    progression p t * (2^p-1) + 1 = 2^(p*2^t) := by
  have hbase : 1 < 2^p := Nat.one_lt_two_pow (by omega)
  induction t with
  | zero => simp [progression, Nat.sub_add_cancel (by omega : 1 ≤ 2^p)]
  | succ t ih =>
    have below : progression p t < 2^(p*2^t) := by
      have := Nat.mul_le_mul_left (progression p t) (show 1 ≤ 2^p-1 by omega)
      rw [Nat.mul_one] at this
      omega
    have scale : p*2^(t+1) = p*2^t+p*2^t := by rw [pow_succ]; ring
    rw [progression, Nat.shiftLeft_eq, Nat.or_comm, Nat.mul_comm (progression p t),
      ←Nat.two_pow_add_eq_or_of_lt below, scale, pow_add]
    nlinarith only [ih, congrArg (fun z => z*2^(p*2^t)) ih]
theorem progression_closed (p t : ℕ) (hp : 0 < p) :
    progression p t = ((1 <<< (p*2^t))-1)/((1 <<< p)-1) := by
  simp only [Nat.shiftLeft_eq,Nat.one_mul]
  have h := progression_mul p t hp
  have hp' : 1 < 2^p := Nat.one_lt_two_pow (by omega)
  have num : 2^(p*2^t)-1 = progression p t * (2^p-1) := by omega
  rw [num, Nat.mul_div_cancel _ (by omega)]
def row (N p : ℕ) :=
  (((1 <<< (p*2^((N/p).log2+1)))-1) / ((1 <<< p)-1)) <<< (p*p)
theorem row_spec {N p n : ℕ} (hn : n ≤ N) (hp : 0 < p) :
    (row N p).testBit n = true ↔ p*p ≤ n ∧ p ∣ n := by
  rw [row, ←progression_closed _ _ hp]
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, progression_spec]
  constructor
  · rintro ⟨le,j,_,eq⟩
    refine ⟨le, p+j, ?_⟩
    rw [Nat.mul_add]
    omega
  · rintro ⟨le,j,rfl⟩
    have q : p ≤ j := Nat.le_of_mul_le_mul_left le hp
    have jN : j ≤ N/p := (Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using hn)
    refine ⟨le,j-p,?_,(Nat.mul_sub _ _ _).symm⟩
    have upper := Nat.lt_log2_self (n := N/p)
    omega
def sieve (N : ℕ) : List ℕ → ℕ
  | [] => 0
  | p::ps => row N p ||| sieve N ps
theorem sieve_append (N : ℕ) (ps qs : List ℕ) :
    sieve N (ps++qs) = sieve N ps ||| sieve N qs := by
  induction ps with
  | nil => simp [sieve]
  | cons p ps ih => simp only [List.cons_append,sieve,ih,Nat.or_assoc]
theorem sieve_spec {N n : ℕ} (ps : List ℕ) (hn : n ≤ N) (pos : ∀ p ∈ ps, 0 < p) :
    (sieve N ps).testBit n = true ↔ ∃ p ∈ ps, p*p ≤ n ∧ p ∣ n := by
  induction ps with
  | nil => simp [sieve]
  | cons p ps ih =>
    simp only [sieve, Nat.testBit_or, Bool.or_eq_true, row_spec hn (pos p (by simp)),
      ih (fun q hq => pos q (by simp [hq])), List.mem_cons]
    aesop
theorem composite {N K n : ℕ} (ps : List ℕ)
    (prime : ∀ p ∈ ps, p.Prime) (cover : ∀ p ≤ K, p.Prime → p ∈ ps)
    (bound : N ≤ K^2) (hn : n ≤ N) (hn₂ : 2 ≤ n) :
    (sieve N ps).testBit n = true ↔ ¬ n.Prime := by
  rw [sieve_spec ps hn (fun p hp => (prime p hp).pos)]
  constructor
  · rintro ⟨p,hp,sq,dv⟩ hn'
    have ep := prime p hp
    rcases (Nat.dvd_prime hn').mp dv with h | h
    · exact ep.ne_one h
    · subst p
      nlinarith
  · intro notprime
    have p := Nat.minFac_prime (by omega : n ≠ 1)
    have sq := Nat.minFac_sq_le_self (by omega : 0<n) notprime
    have small : n.minFac ≤ K := by
      by_contra! h
      nlinarith [Nat.mul_self_le_mul_self (show K+1 ≤ n.minFac by omega)]
    exact ⟨n.minFac,cover _ small p, by simpa [pow_two] using sq, Nat.minFac_dvd n⟩
def pick (N n : ℕ) : List ℕ → ℕ
  | [] => 0
  | p::ps => if (row N p).testBit n then p else pick N n ps
def extend (N bit : ℕ) (seed : ℕ) : List ℕ → ℕ
  | [] => seed
  | p::ps =>
    let marked := row N p
    let later := extend N bit seed ps
    if p.testBit bit then marked ||| later else later &&& (((1 <<< (N+1))-1) ^^^ marked)
def plane (N bit : ℕ) (ps : List ℕ) := extend N bit 0 ps
theorem extend_append (N bit seed : ℕ) (ps qs : List ℕ) :
    extend N bit seed (ps++qs) = extend N bit (extend N bit seed qs) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.cons_append, extend, ih]
theorem plane_spec (N n bit : ℕ) (ps : List ℕ) (hn : n ≤ N) :
    (plane N bit ps).testBit n = (pick N n ps).testBit bit := by
  induction ps with
  | nil => simp [plane, extend, pick]
  | cons p ps ih =>
    change Nat.testBit (if p.testBit bit then row N p ||| plane N bit ps else
      plane N bit ps &&& (((1 <<< (N+1))-1) ^^^ row N p)) n = _
    simp only [pick]
    by_cases b : p.testBit bit <;> by_cases m : (row N p).testBit n <;>
      simp [b, m, Nat.shiftLeft_eq, show n < N+1 by omega, ih]
theorem pick_valid {N n : ℕ} (ps : List ℕ) (hn : n ≤ N)
    (prime : ∀ p ∈ ps, p.Prime) :
    pick N n ps = 0 ∨ (pick N n ps).Prime ∧ pick N n ps ∣ n ∧ pick N n ps ∈ ps := by
  induction ps with
  | nil => simp [pick]
  | cons p ps ih =>
    have pp := prime p (by simp)
    cases m : (row N p).testBit n
    · simp only [pick,m,Bool.false_eq_true,if_false]
      rcases ih (fun q hq => prime q (by simp [hq])) with h|⟨h₁,h₂,h₃⟩
      · exact Or.inl h
      · exact Or.inr ⟨h₁,h₂,List.mem_cons_of_mem p h₃⟩
    · exact Or.inr (by simpa [pick,m] using
        (show p.Prime ∧ p ∣ n from ⟨pp,((row_spec hn pp.pos).mp m).2⟩))
theorem pick_zero {N n : ℕ} (ps : List ℕ) (prime : ∀ p ∈ ps, p.Prime) :
    pick N n ps = 0 ↔ (sieve N ps).testBit n = false := by
  induction ps with
  | nil => simp [pick,sieve]
  | cons p ps ih =>
    have pp := prime p (by simp)
    by_cases m : (row N p).testBit n
    · simp [pick,sieve,m,pp.ne_zero]
    · simpa [pick,sieve,m] using ih (fun q hq => prime q (by simp [hq]))
def collect (bank : ℕ → ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | b+1 => collect bank n b ||| (if (bank b).testBit n then 2^b else 0)
theorem collect_bits (bank : ℕ → ℕ) (n w i : ℕ) :
    (collect bank n w).testBit i = (decide (i<w) && (bank i).testBit n) := by
  induction w with
  | zero => simp [collect]
  | succ w ih =>
    simp only [collect, Nat.testBit_or, ih]
    rcases lt_trichotomy i w with lt|rfl|gt
    · have h : i < w+1 := by omega
      by_cases bit : (bank w).testBit n <;> simp [bit, lt, h, lt.ne']
    · by_cases bit : (bank i).testBit n <;> simp [bit]
    · have h : ¬ i < w+1 := by omega
      by_cases bit : (bank w).testBit n <;> simp [bit, h, gt.ne, Nat.not_lt_of_ge gt.le]
theorem collect_eq {N n width : ℕ} (ps : List ℕ) (bank : ℕ → ℕ)
    (hb : ∀ i < width, bank i = plane N i ps) (hfit : pick N n ps < 2^width) (hn : n ≤ N) :
    collect bank n width = pick N n ps := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [collect_bits]
  by_cases h : i < width
  · simp [h,hb i h,plane_spec N n i ps hn]
  · have hi : pick N n ps < 2^i := hfit.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    simp [h,Nat.testBit_lt_two_pow hi]
def factor (bank : ℕ → ℕ) (width n : ℕ) : ℕ :=
  let p := collect bank n width
  if p = 0 then n else p
theorem factor_spec {N K n width : ℕ} (ps : List ℕ) (bank : ℕ → ℕ)
    (prime : ∀ p ∈ ps, p.Prime) (cover : ∀ p ≤ K, p.Prime → p ∈ ps)
    (fit : ∀ p ∈ ps, p < 2^width) (hb : ∀ i < width, bank i = plane N i ps)
    (bound : N ≤ K^2) (hn : n ≤ N) (hn₂ : 2 ≤ n) :
    (factor bank width n).Prime ∧ factor bank width n ∣ n := by
  have valid := pick_valid ps hn prime
  have hfit : pick N n ps < 2^width := by
    rcases valid with z|v
    · rw [z]
      positivity
    · exact fit _ v.2.2
  simp only [factor, collect_eq ps bank hb hfit hn]
  rcases valid with z|v
  · rw [if_pos z]
    refine ⟨?_,dvd_refl _⟩
    by_contra np
    have bit := (composite ps prime cover bound hn hn₂).mpr np
    rw [(pick_zero ps prime).mp z] at bit
    contradiction
  · rw [if_neg v.1.ne_zero]
    exact ⟨v.1,v.2.1⟩
end GoldbachPrimeBitset
end

section
namespace GoldbachLossBudget
open Finset
theorem largeFactors_card {n z k : ℕ} (hn : n ≠ 0) (hz : 1 ≤ z)
    (h : n < z^(k+1)) : (n.primeFactors.filter (z ≤ ·)).card ≤ k := by
  let T := n.primeFactors.filter (z ≤ ·)
  have sub : T ⊆ n.primeFactors := filter_subset _ _
  have hdvd : T.prod id ∣ n :=
    dvd_trans (prod_dvd_prod_of_subset _ _ _ sub) (Nat.prod_primeFactors_dvd n)
  have hlow : z^T.card ≤ T.prod id := by
    simpa using (Finset.prod_le_prod' (s:=T) (f:=fun _ => z) (g:=id)
      (fun p hp => (mem_filter.mp hp).2))
  change T.card ≤ k
  by_contra! hf
  exact (not_lt_of_ge ((Nat.pow_le_pow_right hz hf).trans
    (hlow.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd)))) h
theorem squarefreeFamily_card (S T : Finset ℕ) (j : ℕ)
    (h : ∀ e ∈ S, Squarefree e ∧ e.primeFactors ⊆ T ∧ e.primeFactors.card = j) :
    S.card ≤ Nat.choose T.card j := by
  rw [← card_powersetCard j T]
  apply card_le_card_of_injOn Nat.primeFactors
  · intro e he
    exact mem_powersetCard.mpr (h e he).2
  · intro e he d hd eq
    calc
      e = ∏ p ∈ e.primeFactors, p := (Nat.prod_primeFactors_of_squarefree (h e he).1).symm
      _ = ∏ p ∈ d.primeFactors, p := by rw [eq]
      _ = d := Nat.prod_primeFactors_of_squarefree (h d hd).1
theorem charge_subset {α : Type*} [DecidableEq α] (S U : Finset α) (c : α → ℤ)
    (t : ℤ) (k : ℕ) (sub : S ⊆ U) (hk : S.card ≤ k) (ht : 0 ≤ t) :
    -(∑ e ∈ S, c e) ≤ k*t + ∑ e ∈ U, max 0 (-(c e)-t) := by
  have hp : ∑ e ∈ S, -(c e) ≤ ∑ e ∈ S, (t + max 0 (-(c e)-t)) := by
    apply sum_le_sum
    intro e he
    have := le_max_right 0 (-(c e)-t)
    omega
  have hsub : ∑ e ∈ S, max 0 (-(c e)-t) ≤ ∑ e ∈ U, max 0 (-(c e)-t) :=
    sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => le_max_left _ _)
  have hm := mul_le_mul_of_nonneg_right (show (S.card:ℤ) ≤ k by exact_mod_cast hk) ht
  rw [sum_neg_distrib, sum_add_distrib] at hp
  simp only [sum_const, nsmul_eq_mul] at hp
  omega
theorem groupedCharges (S U T : Finset ℕ) (c : ℕ → ℤ) (t : ℕ → ℤ) (k : ℕ)
    (sub : S ⊆ U) (hT : T.card ≤ k) (ht : ∀ j ≤ k, 0 ≤ t j)
    (hS : ∀ e ∈ S, Squarefree e ∧ e.primeFactors ⊆ T) :
    -(∑ e ∈ S, c e) ≤
      ∑ j ∈ range (k+1), ((Nat.choose k j : ℤ)*t j +
        ∑ e ∈ U.filter (fun e => e.primeFactors.card = j), max 0 (-(c e)-t j)) := by
  let key := fun e : ℕ => e.primeFactors.card
  have hj : ∀ e ∈ S, key e ∈ range (k+1) := by
    intro e he
    exact mem_range.mpr (Nat.lt_succ_of_le ((card_le_card (hS e he).2).trans hT))
  rw [← sum_fiberwise_of_maps_to hj c, ← sum_neg_distrib]
  apply sum_le_sum
  intro j h
  let V := S.filter (fun e => key e = j)
  have card : V.card ≤ Nat.choose k j := by
    apply le_trans (squarefreeFamily_card V T j ?_) (Nat.choose_le_choose j hT)
    intro e he
    obtain ⟨he,hkey⟩ := mem_filter.mp he
    exact ⟨(hS e he).1,(hS e he).2,hkey⟩
  exact charge_subset V _ c (t j) _ (filter_subset_filter _ sub) card
    (ht j (by have := mem_range.mp h; omega))
end GoldbachLossBudget
namespace GoldbachLossBudget
open Finset GoldbachClasses ArithmeticFunction
def classes (D : ℕ) := (largeClasses D).filter (fun e => moebius e ≠ 0)
def cost (D f k : ℕ) (w : ℕ → ℤ) (t : ℕ → ℤ) : ℤ :=
  ∑ j ∈ range (k+1), ((Nat.choose k j : ℤ)*t j +
    ∑ e ∈ (classes D).filter (fun e => e.primeFactors.card = j),
      max 0 (-classWeight D f w e - t j))
theorem certifyInteger (n D k : ℕ) (w : ℕ → ℤ) (t : ℕ → ℤ) (target : ℤ)
    (hn : n ≠ 0) (hD : 1 ≤ D) (ht : ∀ j ≤ k, 0 ≤ t j)
    (bound : (n.primeFactors.filter (17 ≤ ·)).card ≤ k)
    (row : target + cost D (n.gcd 30030) k w t ≤ classWeight D (n.gcd 30030) w 1) :
    target ≤ ∑ d ∈ (Icc 1 D).filter (fun d => Nat.Coprime d n), w d := by
  let f := n.gcd 30030
  let c := classWeight D f w
  let T := n.primeFactors.filter (17 ≤ ·)
  let U := classes D
  let S := U.filter (fun e => e ∣ n)
  let A := (Icc 1 D).filter (fun e => e ∣ n)
  have hs : S ⊆ A.erase 1 := by
    intro e he
    obtain ⟨he,hdiv⟩ := mem_filter.mp he
    have hI := mem_Icc.mp (mem_filter.mp (mem_filter.mp he).1).1
    exact mem_erase.mpr ⟨by omega, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hI.2⟩,hdiv⟩⟩
  have heq : ∑ e ∈ S, c e = ∑ e ∈ A.erase 1, c e := by
    apply sum_subset hs
    intro e he hout
    obtain ⟨hne,ha⟩ := mem_erase.mp he
    obtain ⟨hi,hd⟩ := mem_filter.mp ha
    by_cases hm : moebius e = 0
    · simp [c,classWeight,hm]
    apply classWeight_zero n D e w hd
    intro hc
    have hI := mem_Icc.mp hi
    apply hout
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by omega,hI.2⟩,hc⟩,hm⟩,hd⟩
  have gs : ∀ e ∈ S, Squarefree e ∧ e.primeFactors ⊆ T := by
    intro e he
    obtain ⟨he,hd⟩ := mem_filter.mp he
    obtain ⟨heU,hm⟩ := mem_filter.mp he
    have hc := (mem_filter.mp heU).2
    refine ⟨moebius_ne_zero_iff_squarefree.mp hm, ?_⟩
    intro p hp
    apply mem_filter.mpr
    refine ⟨Nat.primeFactors_mono hd hn hp, ?_⟩
    obtain ⟨hprime,hpe,_⟩ := Nat.mem_primeFactors.mp hp
    by_contra! h
    have small : ∀ j : Fin 17, (j : ℕ).Prime → (j : ℕ) ∣ 30030 := by decide +kernel
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,hprime,hpe,small ⟨p,h⟩ hprime⟩) hc
  have h := groupedCharges S U T c t k (filter_subset _ _) bound ht gs
  change -(∑ e ∈ S, c e) ≤ cost D f k w t at h
  change target + cost D f k w t ≤ c 1 at row
  have h1 : 1 ∈ A := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide, hD⟩, one_dvd _⟩
  have hadd := sum_erase_add A c h1
  rw [divisorClasses n D f (Nat.gcd_dvd_left ..) w]
  change target ≤ ∑ e ∈ A, c e
  omega
theorem certifyReal (n D k : ℕ) (w : ℕ → ℤ) (t : ℕ → ℤ) (scale : ℕ)
    (hn : n ≠ 0) (hD : 1 ≤ D) (hs : 0 < scale)
    (ht : ∀ j ≤ k, 0 ≤ t j) (bound : (n.primeFactors.filter (17 ≤ ·)).card ≤ k)
    (hw : ∀ d ∈ Icc 1 D, (w d : ℚ) ≤ (scale : ℚ) * GoldbachLogCertificate.coeff d)
    (row : (93 : ℤ)*scale + cost D (n.gcd 30030) k w t ≤ classWeight D (n.gcd 30030) w 1) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 D).filter (fun d => Nat.Coprime d n),
      (moebius d : ℝ) * Real.log d / (Nat.totient d : ℝ)) := by
  apply GoldbachLogCertificate.certified
  let V := (Icc 1 D).filter (fun d => Nat.Coprime d n)
  have a := certifyInteger n D k w t _ hn hD ht bound row
  have a' : (93 : ℚ)*scale ≤ ∑ d ∈ V, (w d : ℚ) := by exact_mod_cast a
  have b : ∑ d ∈ V, (w d : ℚ) ≤ ∑ d ∈ V, (scale : ℚ) * GoldbachLogCertificate.coeff d :=
    sum_le_sum (fun d hd => hw d (mem_filter.mp hd).1)
  rw [← mul_sum] at b
  change (93 : ℚ) ≤ ∑ d ∈ V, GoldbachLogCertificate.coeff d
  have spos : (0 : ℚ) < scale := by exact_mod_cast hs
  nlinarith only [spos, a', b]
noncomputable def logWeight (d : ℕ) : ℝ :=
  (-((moebius d : ℤ) : ℝ) * Real.log (d : ℝ) / (Nat.totient d : ℝ))
theorem certifyNaturalBand (n A B D k : ℕ) (w : ℕ → ℤ) (t : ℕ → ℤ) (scale : ℕ)
    (hn : n ≠ 0) (hB : 1 ≤ B) (hAD : A ≤ D) (hDB : D ≤ B) (hs : 0 < scale)
    (ht : ∀ j ≤ k, 0 ≤ t j) (bound : (n.primeFactors.filter (17 ≤ ·)).card ≤ k)
    (hw : ∀ d ∈ Icc 1 B, (w d : ℝ) ≤
      (scale : ℝ) * (if d ≤ A then logWeight d else min 0 (logWeight d)))
    (row : (scale : ℤ) + 1 + cost B (n.gcd 30030) k w t ≤ classWeight B (n.gcd 30030) w 1) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 D).filter (fun d => Nat.Coprime d n),
      (moebius d : ℝ) * Real.log d / (Nat.totient d : ℝ)) := by
  let V := (Icc 1 B).filter (fun d => Nat.Coprime d n)
  have a := certifyInteger n B k w t _ hn hB ht bound row
  have a' : (scale : ℝ) + 1 ≤ ∑ d ∈ V, (w d : ℝ) := by exact_mod_cast a
  have hscale : (0 : ℝ) ≤ scale := by positivity
  have b : ∑ d ∈ V, (w d : ℝ) ≤
      ∑ d ∈ V, (scale : ℝ) * (if d ≤ D then logWeight d else 0) := by
    apply sum_le_sum
    intro d hd
    apply le_trans (hw d (mem_filter.mp hd).1)
    apply mul_le_mul_of_nonneg_left _ hscale
    split_ifs with h h' h'
    · exact le_rfl
    · omega
    · exact min_le_right _ _
    · exact min_le_left _ _
  rw [← mul_sum, ← sum_filter] at b
  have filt : V.filter (fun d => d ≤ D) = (Icc 1 D).filter (fun d => Nat.Coprime d n) := by
    ext d
    simp only [V,mem_filter,mem_Icc]
    omega
  rw [filt] at b
  have spos : (0 : ℝ) < scale := by exact_mod_cast hs
  have normalized : (1 : ℝ) < ∑ d ∈ (Icc 1 D).filter (fun d => Nat.Coprime d n), logWeight d := by
    by_contra! h
    have c := mul_le_mul_of_nonneg_left h hscale
    linarith
  simpa only [logWeight, neg_mul, neg_div, sum_neg_distrib] using normalized
end GoldbachLossBudget
end

section
namespace GoldbachBitPages
inductive Pages where
  | leaf (word : ℕ)
  | branch (low high : Pages)
  deriving DecidableEq, Lean.ToExpr
def split (leafBits : ℕ) : ℕ → ℕ → Pages
  | 0, bits => .leaf bits
  | d+1, bits =>
    let width := leafBits*2^d
    .branch (split leafBits d (bits &&& ((1 <<< width)-1)))
      (split leafBits d (bits >>> width))
def read (leafBits : ℕ) : ℕ → Pages → ℕ → Bool
  | _, .leaf bits, i => bits.testBit i
  | 0, .branch _ _, _ => false
  | d+1, .branch low high, i =>
    let width := leafBits*2^d
    if i < width then read leafBits d low i else read leafBits d high (i-width)
theorem read_split (leafBits height bits i : ℕ) :
    read leafBits height (split leafBits height bits) i = bits.testBit i := by
  induction height generalizing bits i with
  | zero => rfl
  | succ d ih =>
    by_cases h : i < leafBits*2^d
    · simp [split,read,h,ih,Nat.shiftLeft_eq]
    · have eq : leafBits*2^d + (i-leafBits*2^d) = i := by omega
      simp [split,read,h,ih,eq]
def collect (leafBits height : ℕ) (bank : ℕ → Pages) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | b+1 => collect leafBits height bank n b |||
      (if read leafBits height (bank b) n then 2^b else 0)
theorem collect_spec (leafBits height width n : ℕ) (bank : ℕ → Pages) (raw : ℕ → ℕ)
    (h : ∀ b < width, bank b = split leafBits height (raw b)) :
    collect leafBits height bank n width = GoldbachPrimeBitset.collect raw n width := by
  induction width with
  | zero => rfl
  | succ b ih =>
    simp only [collect, GoldbachPrimeBitset.collect, h b (by omega), read_split,
      ih (fun j hj => h j (by omega))]
end GoldbachBitPages
end

section
namespace GoldbachSquareBitset
open GoldbachPrimeBitset
def multiples (N q : ℕ) := (((1 <<< (q*2^((N/q).log2+1)))-1) / ((1 <<< q)-1)) <<< q
theorem multiples_spec {N q n : ℕ} (hn : n ≤ N) (pos : 0<n) (hq : 0<q) :
    (multiples N q).testBit n = true ↔ q ∣ n := by
  rw [multiples,←progression_closed _ _ hq]
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, progression_spec]
  constructor
  · rintro ⟨le,j,_,h⟩
    exact ⟨j+1,by rw [Nat.mul_succ]; omega⟩
  · rintro ⟨j,rfl⟩
    have jp : 0<j := Nat.pos_of_mul_pos_left pos
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero jp.ne'
    have lim : j+1 ≤ N/q := (Nat.le_div_iff_mul_le hq).mpr (by simpa [Nat.mul_comm] using hn)
    have logbound := Nat.lt_log2_self (n := N/q)
    exact ⟨by rw [Nat.mul_succ];omega,j,by omega,by rw [Nat.mul_succ];omega⟩
def marks (N : ℕ) : List ℕ → ℕ
  | [] => 0
  | p::ps => multiples N (p*p) ||| marks N ps
theorem marks_append (N : ℕ) (ps qs : List ℕ) :
    marks N (ps++qs) = marks N ps ||| marks N qs := by
  induction ps with
  | nil => simp [marks]
  | cons p ps ih => simp only [List.cons_append,marks,ih,Nat.or_assoc]
theorem marks_spec {N n : ℕ} (ps : List ℕ) (hn : n≤N) (pos : 0<n)
    (prime : ∀ p ∈ ps, p.Prime) :
    (marks N ps).testBit n = true ↔ ∃ p ∈ ps, p*p ∣ n := by
  induction ps with
  | nil => simp [marks]
  | cons p ps ih =>
    have hp := (prime p (by simp)).pos
    simp only [marks,Nat.testBit_or,Bool.or_eq_true,multiples_spec hn pos (Nat.mul_pos hp hp),
      ih (fun q hq => prime q (by simp [hq])),List.mem_cons]
    aesop
theorem square_free {N K n : ℕ} (ps : List ℕ) (prime : ∀ p ∈ ps, p.Prime)
    (cover : ∀ p ≤ K, p.Prime → p∈ps) (bound : N≤K^2) (hn : n≤N) (pos : 0<n) :
    (marks N ps).testBit n = false ↔ Squarefree n := by
  rw [←Bool.not_eq_true, marks_spec ps hn pos prime, Nat.squarefree_iff_prime_squarefree]
  constructor
  · intro no p pp dv
    have le := Nat.le_of_dvd pos dv
    have small : p≤K := by
      by_contra! h
      nlinarith [Nat.mul_self_le_mul_self (show K+1≤p by omega)]
    exact no ⟨p,cover p small pp,dv⟩
  · rintro h ⟨p,hp,dv⟩
    exact h p (prime p hp) dv
end GoldbachSquareBitset
end

section
namespace GoldbachLossBudget
open ArithmeticFunction GoldbachClasses Finset
def lowerLog (bits d : ℕ) : ℚ := (Nat.log2 (d^bits) : ℚ) * (6931471803/10000000000) / bits
def upperLog (bits d : ℕ) : ℚ := ((Nat.log2 (d^bits) : ℚ)+1) * (6931471808/10000000000) / bits
theorem logEnclosure {b d : ℕ} (hb : 0 < b) (hd : 0 < d) :
    (lowerLog b d : ℝ) ≤ Real.log d ∧ Real.log d ≤ (upperLog b d : ℝ) := by
  let k := Nat.log2 (d^b)
  have hpos : 0 < d^b := pow_pos hd b
  have h0 : (2 : ℝ)^k ≤ (d : ℝ)^b := by exact_mod_cast Nat.log2_self_le hpos.ne'
  have h1 : (d : ℝ)^b ≤ (2 : ℝ)^(k+1) := by exact_mod_cast (Nat.lt_log2_self (n:=d^b)).le
  have a := Real.log_le_log (by positivity) h0
  have z := Real.log_le_log (by positivity) h1
  rw [Real.log_pow,Real.log_pow] at a z
  push_cast at a z
  have bpos : (0:ℝ) < b := by exact_mod_cast hb
  have loglo : (6931471803/10000000000 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have loghi : Real.log 2 ≤ (6931471808/10000000000 : ℝ) := by linarith only [Real.log_two_lt_d9]
  unfold lowerLog upperLog
  push_cast
  change (k:ℝ)* _ / b ≤ _ ∧ _ ≤ ((k:ℝ)+1)*_ / b
  constructor
  · apply (div_le_iff₀ bpos).mpr
    calc _ ≤ k * Real.log 2 := mul_le_mul_of_nonneg_left loglo (by positivity)
         _ ≤ _ := a.trans_eq (mul_comm ..)
  · apply (le_div_iff₀ bpos).mpr
    calc _ = b * Real.log d := mul_comm ..
         _ ≤ _ := z
         _ ≤ _ := mul_le_mul_of_nonneg_left loghi (by positivity)
def lowerWeight (bits d : ℕ) : ℚ :=
  let w := -(moebius d)
  (w : ℚ) * (if 0 ≤ w then lowerLog bits d else upperLog bits d) / Nat.totient d
theorem lowerWeight_le {b d : ℕ} (hb : 0 < b) (hd : 0 < d) :
    (lowerWeight b d : ℝ) ≤ logWeight d := by
  obtain ⟨a,z⟩ := logEnclosure hb hd
  have hp : (0 : ℝ) ≤ Nat.totient d := by positivity
  unfold lowerWeight logWeight
  dsimp only
  split_ifs with h
  · push_cast
    apply div_le_div_of_nonneg_right _ hp
    exact mul_le_mul_of_nonneg_left a (by exact_mod_cast h)
  · push_cast
    apply div_le_div_of_nonneg_right _ hp
    exact mul_le_mul_of_nonpos_left z (by exact_mod_cast le_of_not_ge h)
def integerWeight (bits scale A d : ℕ) : ℤ :=
  ⌊(scale : ℚ)*(if d ≤ A then lowerWeight bits d else min 0 (lowerWeight bits d))⌋
theorem integerWeight_le (bits scale A d : ℕ) (hb : 0 < bits) (hd : 0 < d) :
    (integerWeight bits scale A d : ℝ) ≤
        (scale : ℝ)*(if d ≤ A then logWeight d else min 0 (logWeight d)) := by
  have h := lowerWeight_le hb hd
  let r : ℚ := (scale : ℚ)*(if d ≤ A then lowerWeight bits d else min 0 (lowerWeight bits d))
  have hr : (integerWeight bits scale A d : ℚ) ≤ r := Int.floor_le _
  have hr' : (integerWeight bits scale A d : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  apply hr'.trans
  dsimp [r]
  split_ifs <;> push_cast
  · exact mul_le_mul_of_nonneg_left h (by positivity)
  · exact mul_le_mul_of_nonneg_left (min_le_min_left 0 h) (by positivity)
theorem certifyDyadicBand (n A B D k bits scale : ℕ) (t : ℕ → ℤ)
    (hn : n ≠ 0) (hB : 1 ≤ B) (hAD : A ≤ D) (hDB : D ≤ B) (hs : 0 < scale) (hb : 0 < bits)
    (ht : ∀ j ≤ k, 0 ≤ t j) (bound : (n.primeFactors.filter (17 ≤ ·)).card ≤ k)
    (row : (scale : ℤ) + 1 + cost B (n.gcd 30030) k (integerWeight bits scale A) t ≤
      classWeight B (n.gcd 30030) (integerWeight bits scale A) 1) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 D).filter (fun d => Nat.Coprime d n),
      (moebius d : ℝ) * Real.log d / (Nat.totient d : ℝ)) :=
  certifyNaturalBand n A B D k _ t scale hn hB hAD hDB hs ht bound
    (fun d hd => integerWeight_le _ _ _ d hb (mem_Icc.mp hd).1) row
end GoldbachLossBudget
end

section
namespace GoldbachWeightSieve
open ArithmeticFunction GoldbachMoebiusSieve GoldbachLossBudget
def fromFactor (p q : ℕ) (a : ℤ × ℕ) : ℤ × ℕ :=
  if q%p = 0 then (0,p*a.2) else (-a.1,(p-1)*a.2)
namespace GoldbachBundlePrivate8
private theorem fromFactor_spec {p q : ℕ} (hp : p.Prime) :
    fromFactor p q (moebius q,q.totient) = (moebius (p*q),(p*q).totient) := by
  by_cases dup : p ∣ q
  · have hm : moebius (p*q) = 0 := by
      apply moebius_eq_zero_of_not_squarefree
      intro sf
      exact Nat.squarefree_iff_prime_squarefree.mp sf p hp (mul_dvd_mul_left p dup)
    simp only [fromFactor,if_pos (Nat.dvd_iff_mod_eq_zero.mp dup),hm,
      Nat.totient_mul_of_prime_of_dvd hp dup]
  · have hmod : q % p ≠ 0 := dup ∘ Nat.dvd_iff_mod_eq_zero.mpr
    simp [fromFactor,hmod,
      Nat.totient_mul_of_prime_of_not_dvd hp dup,
      isMultiplicative_moebius.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr dup),moebius_apply_prime hp]
end GoldbachBundlePrivate8
open GoldbachBundlePrivate8
def entry (factors : Array ℕ) (n : ℕ) (prev : Array (ℤ × ℕ)) : ℤ × ℕ :=
  if n ≤ 1 then (n,n) else
    let p := factor factors n
    let q := n/p
    let a := (prev[q]?).getD (0,0)
    fromFactor p q a
def build (factors : Array ℕ) : ℕ → Array (ℤ × ℕ)
  | 0 => #[(0,0)]
  | k+1 =>
    let prev := build factors k
    prev.push (entry factors (k+1) prev)
namespace GoldbachBundlePrivate8
private theorem build_size (factors : Array ℕ) (k : ℕ) : (build factors k).size = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [build,ih]
end GoldbachBundlePrivate8
namespace GoldbachBundlePrivate8
private theorem entry_spec {N n : ℕ} (hn : 0 < n) (hN : n ≤ N) (prev : Array (ℤ × ℕ))
    (hprev : ∀ m < n, prev[m]? = some (moebius m,m.totient)) :
    entry (table N N.sqrt) n prev = (moebius n,n.totient) := by
  by_cases h : n ≤ 1
  · have hn1 : n = 1 := by omega
    simp [hn1,entry]
  let p := factor (table N N.sqrt) n
  let q := n/p
  obtain ⟨hp,hd⟩ := factor_spec N n (by omega) hN
  have pp : p.Prime := hp
  have eqn : p*q = n := Nat.mul_div_cancel' hd
  have qlt : q < n := Nat.div_lt_self hn pp.one_lt
  have hit := hprev q qlt
  change (if n ≤ 1 then _ else fromFactor p q ((prev[q]?).getD (0,0))) = _
  rw [if_neg h,hit,Option.getD_some,fromFactor_spec pp,eqn]
end GoldbachBundlePrivate8
theorem build_spec {N k n : ℕ} (hk : k ≤ N) (hn : n ≤ k) :
    (build (table N N.sqrt) k)[n]? = some (moebius n,n.totient) := by
  induction k generalizing n with
  | zero =>
    have h : n=0 := by omega
    simp [h,build]
  | succ k ih =>
    rw [build,Array.getElem?_push,build_size]
    split_ifs with h
    · subst n
      rw [entry_spec (by omega) hk _ (fun m hm => ih (by omega) (by omega))]
    · exact ih (by omega) (by omega)
def weight (pairs : Array (ℤ × ℕ)) (bits scale A d : ℕ) : ℤ :=
  let a := (pairs[d]?).getD (0,0)
  let s := -a.1
  let w : ℚ := (s:ℚ) * (if 0 ≤ s then lowerLog bits d else upperLog bits d) / a.2
  ⌊(scale : ℚ) * (if d ≤ A then w else min 0 w)⌋
theorem weight_spec {N k d : ℕ} (hk : k ≤ N) (hd : d ≤ k) (bits scale A : ℕ) :
    weight (build (table N N.sqrt) k) bits scale A d = integerWeight bits scale A d := by
  simp only [weight,build_spec hk hd,Option.getD_some,integerWeight,lowerWeight]
def cellOK (f : ℕ → ℕ) (v : ℕ → ℤ × ℕ) (n : ℕ) : Bool :=
  if n ≤ 1 then decide (v n = ((n : ℤ),n)) else
    let p := f n
    let q := n/p
    decide (p.Prime ∧ p*q = n ∧ v n = fromFactor p q (v q))
theorem cells_sound {N : ℕ} (f : ℕ → ℕ) (v : ℕ → ℤ × ℕ)
    (ok : ∀ d ≤ N, cellOK f v d = true) {n : ℕ} (hn : n ≤ N) :
    v n = (moebius n,n.totient) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have good := ok n hn
    by_cases h : n ≤ 1
    · rw [cellOK,if_pos h] at good
      have eq : v n = ((n:ℤ),n) := of_decide_eq_true good
      have hs : n = 0 ∨ n = 1 := by omega
      rcases hs with rfl|rfl <;> simpa using eq
    · rw [cellOK,if_neg h] at good
      obtain ⟨hp,hprod,hv⟩ := of_decide_eq_true good
      have lt : n / f n < n := Nat.div_lt_self (by omega) hp.one_lt
      rw [hv,ih _ lt (lt.le.trans hn),fromFactor_spec hp,hprod]
theorem from_prime (p q : ℕ) (hp : p.Prime) :
    fromFactor p q (moebius q,q.totient) = (moebius (p*q),(p*q).totient) :=
  fromFactor_spec hp
end GoldbachWeightSieve
end

section
namespace GoldbachIntegerWeights
open ArithmeticFunction GoldbachLossBudget GoldbachWeightSieve
def raw (bits scale d : ℕ) (m : ℤ) (phi : ℕ) : ℤ :=
  if m=0 then 0 else
    let s := -m
    let k := Nat.log2 (d^bits)
    let a := if 0 ≤ s then k*6931471803 else (k+1)*6931471808
    ((scale:ℤ)*s*(a:ℤ))/((10000000000*bits*phi:ℕ):ℤ)
def weight (bits scale A d : ℕ) (pair : ℤ × ℕ) : ℤ :=
  if d>A ∧ pair.1≤0 then 0 else raw bits scale d pair.1 pair.2
namespace GoldbachBundlePrivate9
private theorem raw_spec (bits scale d : ℕ) :
    raw bits scale d (moebius d) d.totient = ⌊(scale:ℚ)*lowerWeight bits d⌋ := by
  by_cases zero : moebius d=0
  · simp [raw,lowerWeight,zero]
  unfold raw lowerWeight
  simp only [if_neg zero]
  rw [← Rat.floor_intCast_div_natCast]
  congr 1
  split <;> simp only [lowerLog,upperLog] <;> push_cast <;>
    simp only [div_eq_mul_inv,mul_inv_rev] <;> ring
end GoldbachBundlePrivate9
open GoldbachBundlePrivate9
theorem weight_spec (bits scale A d : ℕ) (pair : ℤ × ℕ) (h : pair = (moebius d,d.totient)) :
    weight bits scale A d pair = integerWeight bits scale A d := by
  subst pair
  have lowerNonneg : 0 ≤ lowerLog bits d := by unfold lowerLog;positivity
  have upperNonneg : 0 ≤ upperLog bits d := by unfold upperLog;positivity
  unfold weight integerWeight
  dsimp only
  by_cases cut : d≤A
  · simp [cut,not_lt_of_ge cut,raw_spec]
  · have lt := lt_of_not_ge cut
    simp only [if_neg cut,lt,true_and]
    by_cases sign : moebius d ≤ 0
    · have pos : 0 ≤ lowerWeight bits d := by
        unfold lowerWeight
        dsimp only
        simp only [neg_nonneg.mpr sign,if_true]
        exact div_nonneg (mul_nonneg (by exact_mod_cast (neg_nonneg.mpr sign)) lowerNonneg) (by positivity)
      simp [sign,min_eq_left pos]
    · have neg : lowerWeight bits d ≤ 0 := by
        unfold lowerWeight
        dsimp only
        rw [if_neg (show ¬0 ≤ -moebius d by omega)]
        push_cast
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by omega : -moebius d ≤ 0)) upperNonneg) (by positivity)
      simp [sign,min_eq_right neg,raw_spec]
theorem optional_weight (bits scale A d : ℕ) :
    integerWeight bits scale A d = if d≤A then integerWeight bits scale d d
      else min 0 (integerWeight bits scale d d) := by
  unfold integerWeight
  simp only [le_refl,if_true]
  by_cases cut : d≤A
  · simp [cut]
  · simp only [if_neg cut]
    by_cases pos : 0≤lowerWeight bits d
    · rw [min_eq_left pos,mul_zero,Int.floor_zero,min_eq_left]
      exact Int.floor_nonneg.mpr (mul_nonneg (by positivity) pos)
    · have neg := le_of_not_ge pos
      have sign : (scale:ℚ)*lowerWeight bits d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) neg
      have h := Int.floor_mono sign
      simp [min_eq_right neg,min_eq_right (by simpa using h : ⌊(scale:ℚ)*lowerWeight bits d⌋ ≤ 0)]
def rawCell (bits scale d k : ℕ) (pair : ℤ×ℕ) (w : ℤ) : Bool :=
  if pair.1=0 then w==0 else
    let z := d^bits
    let lo := 2^k
    let s := -pair.1
    let num := if 0 ≤ s then k*6931471803 else (k+1)*6931471808
    (lo≤z) && (z<2*lo) &&
      (w == ((scale:ℤ)*s*(num:ℤ))/((10000000000*bits*pair.2:ℕ):ℤ))
theorem rawCell_sound {bits scale d k : ℕ} {a : ℤ×ℕ} {w : ℤ}
    (c : rawCell bits scale d k a w=true) : w=weight bits scale d d a := by
  unfold rawCell at c
  unfold weight raw
  simp only [lt_self_iff_false,false_and,if_false]
  by_cases z : a.1=0
  · simpa [z] using c
  · rw [if_neg z] at c ⊢
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at c
    have nz : d^bits≠0 := Nat.ne_of_gt (lt_of_lt_of_le (pow_pos (by decide : 0<2) k) c.1.1)
    have hk : Nat.log2 (d^bits)=k := (Nat.log2_eq_iff nz).mpr
      ⟨c.1.1,by simpa [pow_succ,Nat.mul_comm] using c.1.2⟩
    simp only [hk]
    exact c.2
def noDivisor (n : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => (n%(k+2) != 0) && noDivisor n k
namespace GoldbachBundlePrivate9
private theorem noDivisor_iff (n k : ℕ) : noDivisor n k = true ↔
    ∀ d, 2≤d → d≤k+1 → ¬d ∣ n := by
  induction k with
  | zero => simp only [noDivisor,true_iff]; intro d hd hu;omega
  | succ k ih =>
    rw [noDivisor,Bool.and_eq_true,ih]
    simp only [bne_iff_ne,← Nat.dvd_iff_mod_eq_zero.not]
    constructor
    · rintro ⟨h,prev⟩ d hd hu
      by_cases eq : d=k+2
      · simpa [eq] using h
      · exact prev d hd (by omega)
    · intro h
      exact ⟨h _ (by omega) (by omega),fun d hd hu => h d hd (by omega)⟩
end GoldbachBundlePrivate9
def primeOK (p : ℕ) := (2≤p) && noDivisor p (p.sqrt-1)
theorem primeOK_iff (p : ℕ) : primeOK p=true ↔ p.Prime := by
  simp only [primeOK,Bool.and_eq_true,decide_eq_true_eq,noDivisor_iff]
  constructor
  · rintro ⟨two,test⟩
    by_contra h
    have lo := (Nat.minFac_prime (by omega : p≠1)).two_le
    have hi : p.minFac≤p.sqrt := Nat.le_sqrt.mpr (by
      simpa [pow_two] using (Nat.minFac_sq_le_self (by omega : 0<p) h))
    have pos : 0<p.sqrt := Nat.sqrt_pos.mpr (by omega)
    exact test _ lo (by omega) (Nat.minFac_dvd _)
  · intro h
    refine ⟨h.two_le,?_⟩
    intro d hd hu hv
    have sm := Nat.sqrt_lt_self h.one_lt
    have pos := Nat.sqrt_pos.mpr h.pos
    rcases (Nat.dvd_prime h).mp hv with e|e <;> omega
def quickCell (f : ℕ→ℕ) (v : ℕ→ℤ×ℕ) (n : ℕ) : Bool :=
  if n≤1 then decide (v n=((n:ℤ),n)) else
    let p := f n
    let q := n/p
    primeOK p && decide (p*q=n ∧ v n=fromFactor p q (v q))
theorem quickCell_eq (f : ℕ→ℕ) (v : ℕ→ℤ×ℕ) (n : ℕ) :
    quickCell f v n=true ↔ cellOK f v n=true := by
  unfold quickCell cellOK
  split
  · rfl
  · simp only [Bool.and_eq_true,decide_eq_true_eq,primeOK_iff]
def check (p : ℕ→ℕ) (v : ℕ→ℤ×ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | len+1, n => quickCell p v n && check p v len (n+1)
theorem check_sound (p : ℕ→ℕ) (v : ℕ→ℤ×ℕ) (len n d : ℕ)
    (lo : n≤d) (hi : d<n+len) (h : check p v len n = true) : cellOK p v d=true := by
  induction len generalizing n with
  | zero => omega
  | succ k ih =>
    simp only [check,Bool.and_eq_true] at h
    by_cases e : n=d
    · simpa [e] using (quickCell_eq p v n).mp h.1
    · exact ih (n+1) (by omega) (by omega) h.2
theorem append_checked (p : ℕ→ℕ) (v : ℕ→ℤ×ℕ) (n len : ℕ)
    (h : ∀ d<n, cellOK p v d=true) (c : check p v len n=true) :
    ∀ d<n+len, cellOK p v d=true := by
  intro d hd
  by_cases prev : d<n
  · exact h d prev
  · exact check_sound p v len n d (by omega) hd c
def allRange (test : ℕ→Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | len+1, start => test start && allRange test len (start+1)
theorem allRange_sound (test : ℕ→Bool) (len start d : ℕ) (lo : start≤d) (hi : d<start+len)
    (ok : allRange test len start=true) : test d=true := by
  induction len generalizing start with
  | zero => omega
  | succ k ih =>
    simp only [allRange,Bool.and_eq_true] at ok
    by_cases e : d=start
    · simpa [e] using ok.1
    · exact ih (start+1) (by omega) (by omega) ok.2
theorem append_range (test : ℕ→Bool) (start len : ℕ) (prev : ∀ d<start,test d=true)
    (ok : allRange test len start=true) : ∀ d<start+len,test d=true := by
  intro d h
  by_cases e : d<start
  · exact prev d e
  · exact allRange_sound test len start d (by omega) h ok
end GoldbachIntegerWeights
end

section
namespace GoldbachComposite1048575
open GoldbachPrimeBitset
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
end GoldbachBundlePrivate10
open GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g1 : List ℕ := [59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g2 : List ℕ := [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223]
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g3 : List ℕ := [227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311]
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g4 : List ℕ := [313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409]
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g5 : List ℕ := [419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503]
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g6 : List ℕ := [509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613]
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g7 : List ℕ := [617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719]
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g8 : List ℕ := [727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827]
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g9 : List ℕ := [829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941]
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g10 : List ℕ := [947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021]
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def primes : List ℕ := g0 ++ (g1 ++ (g2 ++ (g3 ++ (g4 ++ (g5 ++ (g6 ++ (g7 ++ (g8 ++ (g9 ++ (g10 ++ ([])))))))))))
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem primeList : primes = (List.range 1025).filter GoldbachIntegerWeights.primeOK := by decide +kernel
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b0 : ℕ := eval% sieve 1048575 g0
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h0 : b0=sieve 1048575 g0 := by decide +kernel
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b1 : ℕ := eval% sieve 1048575 g1
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h1 : b1=sieve 1048575 g1 := by decide +kernel
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b2 : ℕ := eval% sieve 1048575 g2
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h2 : b2=sieve 1048575 g2 := by decide +kernel
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b3 : ℕ := eval% sieve 1048575 g3
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h3 : b3=sieve 1048575 g3 := by decide +kernel
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b4 : ℕ := eval% sieve 1048575 g4
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h4 : b4=sieve 1048575 g4 := by decide +kernel
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b5 : ℕ := eval% sieve 1048575 g5
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h5 : b5=sieve 1048575 g5 := by decide +kernel
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b6 : ℕ := eval% sieve 1048575 g6
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h6 : b6=sieve 1048575 g6 := by decide +kernel
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b7 : ℕ := eval% sieve 1048575 g7
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h7 : b7=sieve 1048575 g7 := by decide +kernel
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b8 : ℕ := eval% sieve 1048575 g8
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h8 : b8=sieve 1048575 g8 := by decide +kernel
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b9 : ℕ := eval% sieve 1048575 g9
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h9 : b9=sieve 1048575 g9 := by decide +kernel
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b10 : ℕ := eval% sieve 1048575 g10
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h10 : b10=sieve 1048575 g10 := by decide +kernel
end GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
def bits : ℕ := eval% (b0 ||| b1 ||| b2 ||| b3 ||| b4 ||| b5 ||| b6 ||| b7 ||| b8 ||| b9 ||| b10)
namespace GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem assembled : bits = (b0 ||| b1 ||| b2 ||| b3 ||| b4 ||| b5 ||| b6 ||| b7 ||| b8 ||| b9 ||| b10) := by decide +kernel
end GoldbachBundlePrivate10
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem calculated : bits = sieve 1048575 primes := by
  rw [assembled]
  simp only [primes, sieve_append, ←h0,←h1,←h2,←h3,←h4,←h5,←h6,←h7,←h8,←h9,←h10, show sieve 1048575 [] = 0 by rfl, Nat.or_zero,Nat.or_assoc]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem correct {n : ℕ} (hn : 2 ≤ n) (upper : n ≤ 1048575) :
    bits.testBit n = true ↔ ¬ n.Prime := by
  rw [calculated]
  apply composite (K:=1024) primes _ _ (by decide) upper hn
  · intro p hp
    rw [primeList] at hp
    exact (GoldbachIntegerWeights.primeOK_iff p).mp (List.mem_filter.mp hp).2
  · intro p hp pp
    rw [primeList]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),(GoldbachIntegerWeights.primeOK_iff p).mpr pp⟩
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
def divisor (code n : ℕ) := if code=0 then n else code
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
def check (code n : ℕ) : Bool :=
  if code=0 then !(bits.testBit n) else GoldbachIntegerWeights.primeOK code && (n%code==0)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem check_spec {code n : ℕ} (hn : 2 ≤ n) (upper : n ≤ 1048575) (ok : check code n = true) :
    (divisor code n).Prime ∧ divisor code n ∣ n := by
  by_cases z : code=0
  · simp only [check, z, if_true, Bool.not_eq_true'] at ok
    simp only [divisor, z, if_true, dvd_refl, and_true]
    by_contra np
    rw [(correct hn upper).mpr np] at ok
    contradiction
  · simp only [check, z, if_false, Bool.and_eq_true, beq_iff_eq] at ok
    simpa only [divisor, if_neg z] using And.intro ((GoldbachIntegerWeights.primeOK_iff code).mp ok.1)
      (Nat.dvd_iff_mod_eq_zero.mpr ok.2)
end GoldbachComposite1048575
end

section
namespace GoldbachFactorDegrees
open ArithmeticFunction GoldbachWeightSieve GoldbachIntegerWeights
def degreeCell (f v : ℕ→ℕ) (n : ℕ) : Bool :=
  if n≤1 then v n=0 else
    let p := f n
    let q := n/p
    primeOK p && decide (p*q=n ∧ v n = v q + if q % p=0 then 0 else 1)
namespace GoldbachBundlePrivate11
private theorem card_step (p q : ℕ) (hp : p.Prime) (hq : 0<q) :
    (p*q).primeFactors.card = q.primeFactors.card + if q%p=0 then 0 else 1 := by
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne',hp.primeFactors,Finset.singleton_union]
  by_cases hd : p ∣ q
  · simp [Nat.dvd_iff_mod_eq_zero.mp hd, Nat.mem_primeFactors.mpr ⟨hp,hd,hq.ne'⟩]
  · simp [show q%p≠0 from hd ∘ Nat.dvd_iff_mod_eq_zero.mpr,
      show p∉q.primeFactors from fun h => hd (Nat.mem_primeFactors.mp h).2.1]
end GoldbachBundlePrivate11
open GoldbachBundlePrivate11
theorem degree_spec {N : ℕ} (f v : ℕ→ℕ)
    (verified : ∀ n≤N, degreeCell f v n=true) {n : ℕ} (hn : n≤N) :
    v n = n.primeFactors.card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have ck := verified n hn
    by_cases h1 : n≤1
    · simp only [degreeCell,if_pos h1,decide_eq_true_eq] at ck
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with rfl|rfl <;> simpa using ck
    · rw [degreeCell,if_neg h1] at ck
      obtain ⟨hp,eq,step⟩ := (by simpa only [Bool.and_eq_true,primeOK_iff,decide_eq_true_eq] using ck :
        (f n).Prime ∧ f n*(n/f n)=n ∧ v n=v (n/f n) + if (n/f n)%(f n)=0 then 0 else 1)
      let p := f n
      let q := n/p
      have qlt : q<n := Nat.div_lt_self (by omega) hp.one_lt
      have qpos : 0<q := by
        apply Nat.pos_of_ne_zero
        intro hz
        change p*q=n at eq
        rw [hz,Nat.mul_zero] at eq
        omega
      change v n = v q + if q%p=0 then 0 else 1 at step
      rw [step,ih q qlt (qlt.le.trans hn),←card_step p q hp qpos]
      rw [show p*q=n from eq]
def kind (pair : ℕ→ℤ×ℕ) (degree : ℕ→ℕ) (e : ℕ) :=
  if 2≤e ∧ e.Coprime 30030 ∧ (pair e).1≠0 then degree e+1 else 0
theorem kind_on_classes {N B : ℕ} (pair : ℕ→ℤ×ℕ) (v : ℕ→ℕ)
    (hp : ∀ d≤N, pair d=(moebius d,d.totient)) (hd : ∀ d≤N, v d=d.primeFactors.card)
    (hB : B≤N) {e : ℕ} (he : e∈GoldbachLossBudget.classes B) :
    kind pair v e=e.primeFactors.card+1 := by
  simp only [GoldbachLossBudget.classes,GoldbachClasses.largeClasses,Finset.mem_filter,Finset.mem_Icc] at he
  obtain ⟨⟨⟨lo,hi⟩,cop⟩,mu⟩ := he
  simp [kind,lo,cop,hp e (hi.trans hB),hd e (hi.trans hB),mu]
theorem kind_mem_iff {N B e j : ℕ} (pair : ℕ→ℤ×ℕ) (v : ℕ→ℕ)
    (hp : ∀ d≤N, pair d=(moebius d,d.totient)) (hd : ∀ d≤N, v d=d.primeFactors.card)
    (hB : B≤N) : e ∈ (GoldbachLossBudget.classes B).filter (fun d => d.primeFactors.card=j) ↔
      e≤B ∧ kind pair v e=j+1 := by
  constructor
  · intro h
    obtain ⟨he,eq⟩ := Finset.mem_filter.mp h
    have hh := he
    simp only [GoldbachLossBudget.classes,GoldbachClasses.largeClasses,Finset.mem_filter,Finset.mem_Icc] at hh
    exact ⟨hh.1.1.2,(kind_on_classes pair v hp hd hB he).trans (by rw [eq])⟩
  · rintro ⟨hi,h⟩
    unfold kind at h
    split at h <;> rename_i test
    · obtain ⟨lo,hc,hm⟩ := test
      rw [hp e (hi.trans hB)] at hm
      rw [hd e (hi.trans hB)] at h
      simp only [GoldbachLossBudget.classes,GoldbachClasses.largeClasses,Finset.mem_filter,Finset.mem_Icc]
      exact ⟨⟨⟨⟨lo,hi⟩,hc⟩,hm⟩,by omega⟩
    · omega
theorem card_mul_prime (p q : ℕ) (hp : p.Prime) (hq : 0<q) :
    (p*q).primeFactors.card = q.primeFactors.card + if q%p=0 then 0 else 1 :=
  card_step p q hp hq
end GoldbachFactorDegrees
end

section
namespace GoldbachSquarefree1048575
open GoldbachSquareBitset
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
end GoldbachBundlePrivate12
open GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g1 : List ℕ := [59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g2 : List ℕ := [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223]
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g3 : List ℕ := [227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311]
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g4 : List ℕ := [313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409]
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g5 : List ℕ := [419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503]
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g6 : List ℕ := [509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613]
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g7 : List ℕ := [617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719]
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g8 : List ℕ := [727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827]
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g9 : List ℕ := [829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941]
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g10 : List ℕ := [947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021]
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def primes : List ℕ := g0 ++ (g1 ++ (g2 ++ (g3 ++ (g4 ++ (g5 ++ (g6 ++ (g7 ++ (g8 ++ (g9 ++ (g10 ++ ([])))))))))))
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem primeList : primes = (List.range 1025).filter GoldbachIntegerWeights.primeOK := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b0 : ℕ := eval% marks 1048575 g0
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h0 : b0=marks 1048575 g0 := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b1 : ℕ := eval% marks 1048575 g1
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h1 : b1=marks 1048575 g1 := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b2 : ℕ := eval% marks 1048575 g2
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h2 : b2=marks 1048575 g2 := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b3 : ℕ := eval% marks 1048575 g3
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h3 : b3=marks 1048575 g3 := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b4 : ℕ := eval% marks 1048575 g4
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h4 : b4=marks 1048575 g4 := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b5 : ℕ := eval% marks 1048575 g5
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h5 : b5=marks 1048575 g5 := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b6 : ℕ := eval% marks 1048575 g6
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h6 : b6=marks 1048575 g6 := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b7 : ℕ := eval% marks 1048575 g7
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h7 : b7=marks 1048575 g7 := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b8 : ℕ := eval% marks 1048575 g8
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h8 : b8=marks 1048575 g8 := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b9 : ℕ := eval% marks 1048575 g9
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h9 : b9=marks 1048575 g9 := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b10 : ℕ := eval% marks 1048575 g10
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h10 : b10=marks 1048575 g10 := by decide +kernel
end GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
def bits : ℕ := eval% (b0 ||| b1 ||| b2 ||| b3 ||| b4 ||| b5 ||| b6 ||| b7 ||| b8 ||| b9 ||| b10)
namespace GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem assembled : bits = (b0 ||| b1 ||| b2 ||| b3 ||| b4 ||| b5 ||| b6 ||| b7 ||| b8 ||| b9 ||| b10) := by decide +kernel
end GoldbachBundlePrivate12
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem calculated : bits = marks 1048575 primes := by
  rw [assembled]
  simp only [primes, marks_append, ←h0,←h1,←h2,←h3,←h4,←h5,←h6,←h7,←h8,←h9,←h10, show marks 1048575 [] = 0 by rfl, Nat.or_zero,Nat.or_assoc]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem correct {n : ℕ} (pos : 0 < n) (hn : n ≤ 1048575) :
    bits.testBit n = false ↔ Squarefree n := by
  rw [calculated]
  apply square_free (K:=1024) primes _ _ (by decide) hn pos
  · intro p hp
    rw [primeList] at hp
    exact (GoldbachIntegerWeights.primeOK_iff p).mp (List.mem_filter.mp hp).2
  · intro p hp pp
    rw [primeList]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),(GoldbachIntegerWeights.primeOK_iff p).mpr pp⟩
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
def keep (n : ℕ) := (0<n) && (n≤1048575) && !(bits.testBit n)
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem keep_iff (n : ℕ) : keep n = true ↔ n ≤ 1048575 ∧ Squarefree n := by
  by_cases pos : 0<n
  · by_cases hi : n≤1048575
    · simp [keep,pos,hi,correct pos hi]
    · simp [keep,hi]
  · have z : n=0 := by omega
    simp [z,keep]
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem closed (d q : ℕ) (h : keep d = true) (dvd : q ∣ d) : keep q = true := by
  have hd := (keep_iff d).mp h
  exact (keep_iff q).mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hd.2.ne_zero) dvd).trans hd.1,
    hd.2.squarefree_of_dvd dvd⟩
end GoldbachSquarefree1048575
end

section
namespace GoldbachFactorTree
open ArithmeticFunction GoldbachIntegerWeights GoldbachWeightSieve GoldbachFactorDegrees
inductive Tree where
  | leaf (p : ℕ)
  | node (product : ℕ) (left right : Tree)
def Tree.product : Tree → ℕ
  | .leaf p => p
  | .node z _ _ => z
def Tree.valid : Tree → Bool
  | .leaf p => primeOK p
  | .node z l r => (z==l.product*r.product) && l.valid && r.valid
def Tree.select (n : ℕ) : Tree → ℕ
  | .leaf p => p
  | .node _ l r => if n.Coprime l.product then r.select n else l.select n
theorem Tree.select_prime {n : ℕ} {t : Tree} (ht : t.valid=true)
    (found : ¬n.Coprime t.product) : (t.select n).Prime ∧ t.select n ∣ n := by
  induction t with
  | leaf p =>
    have hp := (primeOK_iff p).mp ht
    refine ⟨hp,?_⟩
    by_contra nd
    exact found (hp.coprime_iff_not_dvd.mpr nd).symm
  | node z l r il ir =>
    obtain ⟨⟨hprod,hl⟩,hr⟩ : (z=l.product*r.product ∧ l.valid=true) ∧ r.valid=true := by
      simpa only [valid,Bool.and_eq_true,beq_iff_eq] using ht
    change ¬n.Coprime z at found
    rw [hprod] at found
    change (if n.Coprime l.product then r.select n else l.select n).Prime ∧ _ ∣ n
    by_cases left : n.Coprime l.product
    · simp only [select,if_pos left]
      exact ir hr (fun right => found (left.mul_right right))
    · simp only [select,if_neg left]
      exact il hl left
def divisor (t : Tree) (n : ℕ) :=
  if n.Coprime t.product then n else t.select n
theorem divisor_prime {t : Tree} {K n : ℕ} (ht : t.valid=true) (cover : ∀ p≤K, p.Prime → p∣t.product)
    (hn : 1<n) (size : n≤K^2) : (divisor t n).Prime ∧ divisor t n ∣ n := by
  unfold divisor
  split <;> rename_i h
  · refine ⟨?_,dvd_refl _⟩
    by_contra np
    have pr := Nat.minFac_prime (by omega : n≠1)
    have sq := Nat.minFac_sq_le_self (by omega : 0<n) np
    have small : n.minFac ≤ K := by
      by_contra! lt
      nlinarith [Nat.mul_self_le_mul_self (show K+1 ≤ n.minFac by omega)]
    have dv : n.minFac ∣ t.product := cover _ small pr
    have x := Nat.dvd_gcd (Nat.minFac_dvd n) dv
    rw [h.gcd_eq_one] at x
    exact pr.ne_one (Nat.dvd_one.mp x)
  · exact t.select_prime ht h
def arithmetic (factor : ℕ → ℕ) : ℕ → ℕ → (ℤ × ℕ) × ℕ
  | 0, n => ((n,n),0)
  | k+1, n =>
    if n≤1 then ((n,n),0) else
      let p := factor n
      let q := n/p
      let rest := arithmetic factor k q
      (fromFactor p q rest.1, rest.2 + if q%p=0 then 0 else 1)
theorem arithmetic_spec (f : ℕ→ℕ) {N : ℕ} (hf : ∀ n, 1<n → n≤N → (f n).Prime ∧ f n ∣ n)
    {k n : ℕ} (size : n≤N) (fuel : n≤2^k) :
    arithmetic f k n = ((moebius n,n.totient),n.primeFactors.card) := by
  have small (j : ℕ) (hj : j≤1) : (((j:ℤ),j),0) = ((moebius j,j.totient),j.primeFactors.card) := by
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> simp
  induction k generalizing n with
  | zero => exact small n (by simpa using fuel)
  | succ k ih =>
    rw [arithmetic]
    split <;> rename_i test
    · exact small n test
    · let p := f n
      let q := n/p
      obtain ⟨hp,hd⟩ := hf n (by omega) size
      have eqn : p*q=n := Nat.mul_div_cancel' hd
      have pos : 0<q := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos
      have lt : q<n := Nat.div_lt_self (by omega) hp.one_lt
      have two : 2*q ≤ p*q := Nat.mul_le_mul_right _ hp.two_le
      have length : q≤2^k := by rw [pow_succ] at fuel; omega
      change (fromFactor p q (arithmetic f k q).1, (arithmetic f k q).2 + _) = _
      rw [ih (lt.le.trans size) length,from_prime p q hp,←card_mul_prime p q hp pos,eqn]
end GoldbachFactorTree
end

section
namespace GoldbachPackedFacts
open GoldbachBitPages ArithmeticFunction GoldbachWeightSieve
def candidate (d : ℕ) : ℕ :=
  let v := GoldbachFactorTree.arithmetic Nat.minFac 20 d
  let w := GoldbachIntegerWeights.raw 256 1000000000 d v.1.1 v.1.2
  let code := if d.minFac = d then 0 else d.minFac
  (code <<< 70) + ((d^256).log2 <<< 57) + (v.1.1 + 1).toNat + 4*(v.1.2 + 1048576*(v.2 + 8*(w + 2147483648).toNat))
def fill (first : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => fill first n ||| (candidate (first+n) <<< (80*n))
def generate (size : ℕ) : ℕ → ℕ → Pages
  | 0, start => .leaf (fill start size)
  | h+1, start => .branch (generate size h start) (generate size h (start+size*2^h))
def leaf : ℕ → Pages → ℕ → ℕ
  | _, .leaf x, _ => x
  | 0, .branch _ _, _ => 0
  | h+1, .branch a b, i => if i < 2^h then leaf h a i else leaf h b (i-2^h)
def slot (size h : ℕ) (bank : Pages) (d : ℕ) :=
  (leaf h bank (d/size) >>> (80*(d%size))) % 1208925819614629174706176
def pair (z : ℕ) : ℤ × ℕ := (((z%4 : ℕ) : ℤ)-1,(z >>> 2) % 1048576)
def degree (z : ℕ) := (z >>> 22) % 8
def weight (z : ℕ) : ℤ := (((z >>> 25) % 4294967296 : ℕ) : ℤ) - 2147483648
def good (data factor : ℕ → ℕ) (d : ℕ) : Bool :=
  let v := data d
  let a := pair v
  let arithmetic := if d ≤ 1 then a == ((d:ℤ),d) && degree v == 0 else
    let p := factor d
    let q := d/p
    let prev := data q
    a == fromFactor p q (pair prev) && degree v == degree prev + (if q%p=0 then 0 else 1)
  arithmetic && GoldbachIntegerWeights.rawCell 256 1000000000 d ((v >>> 57) % 8192) a (weight v)
theorem good_spec_on {N : ℕ} (data f : ℕ → ℕ) (active : ℕ → Prop)
    (down : ∀ d q, active d → q ∣ d → active q)
    (factor : ∀ d, 1 < d → d ≤ N → active d → (f d).Prime ∧ f d ∣ d)
    (checked : ∀ d ≤ N, active d → good data f d = true) {d : ℕ} (hd : d ≤ N) (ha : active d) :
    pair (data d) = (moebius d, d.totient) ∧ degree (data d) = d.primeFactors.card ∧
      weight (data d) = GoldbachIntegerWeights.raw 256 1000000000 d (moebius d) d.totient := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have h := checked d hd ha
    simp only [good, Bool.and_eq_true] at h
    obtain ⟨h,cert⟩ := h
    have w := GoldbachIntegerWeights.rawCell_sound cert
    simp only [GoldbachIntegerWeights.weight,lt_self_iff_false,false_and,if_false] at w
    by_cases lo : d ≤ 1
    · rw [if_pos lo, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
      rcases (show d=0 ∨ d=1 by omega) with rfl|rfl <;> simpa [h.1,h.2] using w
    · rw [if_neg lo, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
      obtain ⟨pr,dv⟩ := factor d (by omega) hd ha
      have lt := Nat.div_lt_self (show 0<d by omega) pr.one_lt
      obtain ⟨prev,deg,_⟩ := ih (d/f d) lt (lt.le.trans hd) (down d _ ha (Nat.div_dvd_of_dvd dv))
      have prod := Nat.mul_div_cancel' dv
      have pa : pair (data d) = (moebius d,d.totient) := by
        rw [h.1, prev, from_prime _ _ pr, prod]
      refine ⟨pa,?_,by simpa [pa] using w⟩
      have eq := GoldbachFactorDegrees.card_mul_prime (f d) (d/f d) pr (Nat.div_pos (Nat.le_of_dvd (by omega) dv) pr.pos)
      simpa [h.2,deg,prod] using eq.symm
theorem good_spec {N : ℕ} (data f : ℕ → ℕ)
    (factor : ∀ d, 1 < d → d ≤ N → (f d).Prime ∧ f d ∣ d)
    (checked : ∀ d ≤ N, good data f d = true) {d : ℕ} (hd : d ≤ N) :
    pair (data d) = (moebius d, d.totient) ∧ degree (data d) = d.primeFactors.card ∧
      weight (data d) = GoldbachIntegerWeights.raw 256 1000000000 d (moebius d) d.totient :=
  good_spec_on data f (fun _ => True) (by simp) (fun d hp hd _ => factor d hp hd)
    (fun d hd _ => checked d hd) hd trivial
end GoldbachPackedFacts
end

section
namespace GoldbachPackedCheck
open GoldbachPackedFacts GoldbachComposite1048575 GoldbachWeightSieve
def withNat {α : Type} (n : ℕ) (use : ℕ → α) : α :=
  match n with
  | 0 => use 0
  | x+1 => use (x+1)
theorem withNat_eq {α : Type} (n : ℕ) (use : ℕ → α) : withNat n use = use n := by
  cases n <;> rfl
def factor (data : ℕ → ℕ) (d : ℕ) := divisor (data d >>> 70) d
def record (data : ℕ → ℕ) (d z : ℕ) : Bool :=
  let code := z >>> 70
  let p := divisor code d
  let v := pair z
  let raw := GoldbachIntegerWeights.rawCell 256 1000000000 d ((z >>> 57) % 8192) v (weight z)
  if d ≤ 1 then (v == ((d:ℤ),d) && degree z == 0) && raw else
    check code d && withNat (d/p) fun q => withNat (data q) fun prev =>
      (v == fromFactor p q (pair prev) && degree z == degree prev + (if q%p=0 then 0 else 1)) && raw
def verify (data : ℕ → ℕ) (d : ℕ) := withNat (data d) (record data d)
theorem verify_iff (data : ℕ → ℕ) (d : ℕ) :
    verify data d = true ↔
      (1<d → check (data d >>> 70) d = true) ∧ good data (factor data) d = true := by
  simp only [verify, record, withNat_eq, good, factor]
  by_cases h : d ≤ 1
  · simp [h,show ¬ 1 < d by omega]
  · simp [h,show 1 < d by omega]
    tauto
theorem arithmetic {N : ℕ} (limit : N ≤ 1048575) (data : ℕ → ℕ)
    (checked : ∀ d ≤ N, verify data d = true) {n : ℕ} (hn : n ≤ N) :
    pair (data n) = (ArithmeticFunction.moebius n, n.totient) ∧
    degree (data n) = n.primeFactors.card ∧
    weight (data n) = GoldbachIntegerWeights.raw 256 1000000000 n (ArithmeticFunction.moebius n) n.totient :=
  good_spec data (factor data)
    (fun d hp hd => check_spec hp (hd.trans limit) (((verify_iff data d).mp (checked d hd)).1 hp))
    (fun d hd => ((verify_iff data d).mp (checked d hd)).2) hn
theorem slot_in_leaf (size height page i : ℕ) (bank : GoldbachBitPages.Pages) (hi : i < size) :
    slot size height bank (page*size+i) =
      (leaf height bank page >>> (80*i)) % 1208925819614629174706176 := by
  have hs : 0 < size := by omega
  simp only [slot, Nat.add_comm (page*size) i, Nat.add_mul_div_right _ _ hs,
    Nat.div_eq_of_lt hi, Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
def leafTest (size height page : ℕ) (bank : GoldbachBitPages.Pages) :=
  withNat (leaf height bank page) fun word =>
    GoldbachIntegerWeights.allRange (fun i =>
      record (slot size height bank) (page*size+i)
        ((word >>> (80*i)) % 1208925819614629174706176)) size 0
theorem leafTest_sound (size height page i : ℕ) (bank : GoldbachBitPages.Pages)
    (hi : i < size) (h : leafTest size height page bank = true) :
    verify (slot size height bank) (page*size+i) = true := by
  rw [leafTest,withNat_eq] at h
  rw [verify,withNat_eq,slot_in_leaf _ _ _ _ _ hi]
  exact GoldbachIntegerWeights.allRange_sound _ _ _ i (by omega) (by omega) h
theorem predecessor_page (size page i p : ℕ) (hi : i < size) :
    ((page*size+i)/p)/size = page/p := by
  have hs : 0 < size := by omega
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm p size, ←Nat.div_div_eq_div_mul,
    Nat.add_comm (page*size) i, Nat.add_mul_div_right i page hs, Nat.div_eq_of_lt hi,
    Nat.zero_add]
def fromWord (word size q : ℕ) := (word >>> (80*(q%size))) % 1208925819614629174706176
def cachedLeaf (size height page : ℕ) (bank : GoldbachBitPages.Pages) :=
  let fetch (p : ℕ) := leaf height bank (page/p)
  withNat (leaf height bank page) fun word =>
  withNat (fetch 2) fun w2 =>
  withNat (fetch 3) fun w3 =>
  withNat (fetch 5) fun w5 =>
  withNat (fetch 7) fun w7 =>
  GoldbachIntegerWeights.allRange (fun i =>
    let d := page*size+i
    withNat ((word >>> (80*i)) % 1208925819614629174706176) fun z =>
    let p := divisor (z >>> 70) d
    let prev := if p=2 then w2 else if p=3 then w3 else if p=5 then w5
      else if p=7 then w7 else fetch p
    record (fromWord prev size) d z) size 0
theorem cachedLeaf_sound (size height page i : ℕ) (bank : GoldbachBitPages.Pages)
    (hi : i < size) (h : cachedLeaf size height page bank = true) :
    verify (slot size height bank) (page*size+i) = true := by
  simp only [cachedLeaf,withNat_eq] at h
  have cell := GoldbachIntegerWeights.allRange_sound _ _ _ i (by omega) (by omega) h
  let d := page*size+i
  let z := slot size height bank d
  let p := divisor (z >>> 70) d
  let chosen := if p=2 then leaf height bank (page/2) else
    if p=3 then leaf height bank (page/3) else if p=5 then leaf height bank (page/5) else
    if p=7 then leaf height bank (page/7) else leaf height bank (page/p)
  have same : chosen = leaf height bank (page/p) := by
    dsimp only [chosen]
    split_ifs with h₂ h₃ h₅ h₇ <;> simp_all only
  have prev : fromWord chosen size (d/p) = slot size height bank (d/p) := by
    rw [same]
    simp only [d,slot,fromWord,predecessor_page size page i p hi]
  rw [←slot_in_leaf size height page i bank hi] at cell
  change record (fromWord chosen size) d z = true at cell
  change verify (slot size height bank) d = true
  rw [verify,withNat_eq]
  change record (slot size height bank) d z = true
  unfold record at cell ⊢
  simp only [withNat_eq] at cell ⊢
  change _ at prev
  simpa only [p,prev] using cell
def Covered (test : ℕ → Bool) (start len : ℕ) : Prop :=
  ∀ i, start ≤ i → i < start+len → test i = true
theorem join {test : ℕ → Bool} {start : ℕ} (n : ℕ)
    (left : Covered test start n) (right : Covered test (start+n) n) :
    Covered test start (n+n) := by
  intro i lo hi
  by_cases h : i < start+n
  · exact left i lo h
  · exact right i (by omega) (by omega)
theorem four {test : ℕ → Bool} {start : ℕ}
    (h : GoldbachIntegerWeights.allRange test 4 start = true) : Covered test start 4 :=
  fun i lo hi => GoldbachIntegerWeights.allRange_sound _ _ _ _ lo hi h
theorem data64 {pages height : ℕ} (bank : GoldbachBitPages.Pages)
    (bound : pages*64 ≤ 1048576)
    (check : Covered (fun p => cachedLeaf 64 height p bank) 0 pages) {d : ℕ}
    (hd : d < pages*64) :
    pair (slot 64 height bank d) = (ArithmeticFunction.moebius d, d.totient) ∧
      degree (slot 64 height bank d) = d.primeFactors.card ∧
      weight (slot 64 height bank d) =
        GoldbachIntegerWeights.raw 256 1000000000 d (ArithmeticFunction.moebius d) d.totient := by
  have global : ∀ n ≤ pages*64-1, verify (slot 64 height bank) n = true := by
    intro n hn
    have hc := check (n/64) (by omega) (by omega)
    have localProof := cachedLeaf_sound 64 height (n/64) (n%64) bank (by omega) hc
    rwa [show n/64*64+n%64=n by omega] at localProof
  exact arithmetic (N:=pages*64-1) (by omega) _ global (by omega)
end GoldbachPackedCheck
end

section
namespace GoldbachOddPackedCheck
open GoldbachPackedCheck GoldbachPackedFacts GoldbachComposite1048575
def oddLeaf (keep : ℕ → Bool) (height page : ℕ) (bank : GoldbachBitPages.Pages)
    (inactive : ℕ → ℕ → Bool := fun _ _ => true) :=
  let fetch (p : ℕ) := leaf height bank (page/p)
  withNat (leaf height bank page) fun word =>
  withNat (fetch 3) fun w3 =>
  withNat (fetch 5) fun w5 =>
  withNat (fetch 7) fun w7 =>
  withNat (fetch 11) fun w11 =>
  GoldbachIntegerWeights.allRange (fun j =>
    let i := 2*j+1
    let d := page*64+i
    if keep d then
      withNat ((word >>> (80*i)) % 1208925819614629174706176) fun z =>
        let p := divisor (z >>> 70) d
        let prev := if p=3 then w3 else if p=5 then w5 else if p=7 then w7
          else if p=11 then w11 else fetch p
        record (fromWord prev 64) d z
    else inactive d ((word >>> (80*i)) % 1208925819614629174706176)) 32 0
theorem oddLeaf_sound (keep : ℕ → Bool) (height page j : ℕ) (bank : GoldbachBitPages.Pages)
    {inactive : ℕ → ℕ → Bool} (hj : j < 32) (used : keep (page*64+(2*j+1)) = true) (h : oddLeaf keep height page bank inactive = true) :
    verify (slot 64 height bank) (page*64+(2*j+1)) = true := by
  simp only [oddLeaf,withNat_eq] at h
  have cell := GoldbachIntegerWeights.allRange_sound _ _ _ j (by omega) (by omega) h
  simp only [used,if_true] at cell
  let i := 2*j+1
  let d := page*64+i
  let z := slot 64 height bank d
  let p := divisor (z >>> 70) d
  let chosen := if p=3 then leaf height bank (page/3) else
    if p=5 then leaf height bank (page/5) else if p=7 then leaf height bank (page/7) else
    if p=11 then leaf height bank (page/11) else leaf height bank (page/p)
  have hi : i < 64 := by dsimp [i]; omega
  have same : chosen = leaf height bank (page/p) := by
    dsimp only [chosen]
    split_ifs with h₃ h₅ h₇ h₁₁ <;> simp_all only
  have prev : fromWord chosen 64 (d/p) = slot 64 height bank (d/p) := by
    rw [same]
    simp only [d,slot,fromWord,predecessor_page 64 page i p hi]
  rw [←slot_in_leaf 64 height page i bank hi] at cell
  change record (fromWord chosen 64) d z = true at cell
  change verify (slot 64 height bank) d = true
  rw [verify,withNat_eq]
  change record (slot 64 height bank) d z = true
  unfold record at cell ⊢
  simp only [withNat_eq] at cell ⊢
  simpa only [p,prev] using cell
theorem inactive_sound (keep : ℕ → Bool) (height page j : ℕ) (bank : GoldbachBitPages.Pages)
    (inactive : ℕ → ℕ → Bool) (hj : j < 32) (skipped : keep (page*64+(2*j+1)) = false)
    (h : oddLeaf keep height page bank inactive = true) :
    inactive (page*64+(2*j+1)) (slot 64 height bank (page*64+(2*j+1))) = true := by
  simp only [oddLeaf,withNat_eq] at h
  have cell := GoldbachIntegerWeights.allRange_sound _ _ _ j (by omega) (by omega) h
  simpa only [skipped,Bool.false_eq_true,if_false,slot_in_leaf 64 height page (2*j+1) bank (by omega)] using cell
theorem arithmetic_on (keep : ℕ → Bool) (closed : ∀ d q, keep d = true → q ∣ d → keep q = true)
    {N : ℕ} (bound : N≤1048575) (data : ℕ → ℕ)
    (every : ∀ n ≤ N, Odd n → keep n = true → verify data n = true)
    {d : ℕ} (hd : d≤N) (odd : Odd d) (used : keep d = true) :
    pair (data d) = (ArithmeticFunction.moebius d,d.totient) ∧
    degree (data d) = d.primeFactors.card ∧
    weight (data d) = GoldbachIntegerWeights.raw 256 1000000000 d (ArithmeticFunction.moebius d) d.totient := by
  apply good_spec_on (N:=N) data (GoldbachPackedCheck.factor data) (fun n => Odd n ∧ keep n=true)
      (fun n q h dv => ⟨h.1.of_dvd_nat dv,closed n q h.2 dv⟩) _ _ hd ⟨odd,used⟩
  · intro n hp hn active
    have checked := (verify_iff data n).mp (every n hn active.1 active.2)
    exact check_spec hp (by omega) (checked.1 hp)
  · intro n hn active
    exact ((verify_iff data n).mp (every n hn active.1 active.2)).2
theorem data64 (keep : ℕ → Bool) (closed : ∀ d q, keep d = true → q ∣ d → keep q = true)
    {pages height : ℕ} (bank : GoldbachBitPages.Pages) (bound : pages*64 ≤ 1048576)
    (check : Covered (fun p => oddLeaf keep height p bank) 0 pages) {d : ℕ} (hd : d < pages*64)
    (odd : Odd d) (used : keep d = true) :
    pair (slot 64 height bank d) = (ArithmeticFunction.moebius d, d.totient) ∧
    degree (slot 64 height bank d) = d.primeFactors.card ∧
    weight (slot 64 height bank d) =
      GoldbachIntegerWeights.raw 256 1000000000 d (ArithmeticFunction.moebius d) d.totient := by
  have every {n : ℕ} (hn : n ≤ pages*64-1) (hnOdd : Odd n) (active : keep n = true) :
      verify (slot 64 height bank) n = true := by
    have par := Nat.odd_iff.mp hnOdd
    have h := check (n/64) (by omega) (by omega)
    have eq : n/64*64 + (2*((n%64)/2)+1) = n := by omega
    have v := oddLeaf_sound keep height (n/64) ((n%64)/2) bank (by omega) (eq.symm ▸ active) h
    rwa [eq] at v
  exact arithmetic_on keep closed (N:=pages*64-1) (by omega) _ (fun _ => every) (by omega) odd used
end GoldbachOddPackedCheck
end

section
namespace GoldbachSquarefreePacked
open GoldbachPackedCheck GoldbachPackedFacts GoldbachOddPackedCheck
def inactive (_ z : ℕ) := (weight z == 0) && ((pair z).1 == 0)
def flagWord (page : ℕ) := (GoldbachSquarefree1048575.bits >>> (page*64)) % 2^64
def pageTest (height page : ℕ) (bank : GoldbachBitPages.Pages) :=
  withNat (flagWord page) fun bits => oddLeaf (fun n => !(bits.testBit (n%64))) height page bank inactive
namespace GoldbachBundlePrivate17
private theorem flag_bit (n : ℕ) :
    (flagWord (n/64)).testBit (n%64) = GoldbachSquarefree1048575.bits.testBit n := by
  rw [flagWord, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [show n%64<64 by omega, show n/64*64+n%64=n by omega]
end GoldbachBundlePrivate17
open GoldbachBundlePrivate17
theorem data {pages height n : ℕ} (bank : GoldbachBitPages.Pages) (bound : pages*64≤1048576)
    (checked : Covered (fun p => pageTest height p bank) 0 pages) (hn : n<pages*64) (odd : Odd n) :
    let z := slot 64 height bank n
    (pair z).1 = ArithmeticFunction.moebius n ∧
    weight z = GoldbachIntegerWeights.raw 256 1000000000 n (ArithmeticFunction.moebius n) n.totient ∧
    (Squarefree n → (pair z).2 = n.totient ∧ degree z = n.primeFactors.card) := by
  dsimp only
  have active {d : ℕ} (hd : d≤pages*64-1) (ho : Odd d) (sq : Squarefree d) :
      verify (slot 64 height bank) d = true := by
    have par := Nat.odd_iff.mp ho
    have eq : d/64*64+(2*((d%64)/2)+1)=d := by omega
    have bit := (GoldbachSquarefree1048575.correct (Nat.pos_of_ne_zero sq.ne_zero) (by omega)).mpr sq
    have test : pageTest height (d/64) bank = true := checked (d/64) (by omega) (by omega)
    rw [pageTest,withNat_eq] at test
    have h := oddLeaf_sound (fun i => !((flagWord (d/64)).testBit (i%64))) height (d/64)
      ((d%64)/2) bank (by omega) (by rw [eq]; simp [flag_bit,bit]) test
    rwa [eq] at h
  by_cases sq : Squarefree n
  · have good := arithmetic_on GoldbachSquarefree1048575.keep GoldbachSquarefree1048575.closed
      (N:=pages*64-1) (by omega) (slot 64 height bank)
      (fun d hd ho used => active hd ho ((GoldbachSquarefree1048575.keep_iff d).mp used).2)
      (d:=n) (by omega) odd ((GoldbachSquarefree1048575.keep_iff n).mpr ⟨by omega,sq⟩)
    exact ⟨congrArg Prod.fst good.1,good.2.2,fun _ => ⟨congrArg Prod.snd good.1,good.2.1⟩⟩
  · have par := Nat.odd_iff.mp odd
    have hnpos : 0<n := by omega
    have bit : GoldbachSquarefree1048575.bits.testBit n = true := by
      cases h : GoldbachSquarefree1048575.bits.testBit n with
      | true => rfl
      | false => exact False.elim (sq ((GoldbachSquarefree1048575.correct hnpos (by omega)).mp h))
    have eq : n/64*64+(2*((n%64)/2)+1)=n := by omega
    have test : pageTest height (n/64) bank = true := checked (n/64) (by omega) (by omega)
    rw [pageTest,withNat_eq] at test
    have h := inactive_sound (fun i => !((flagWord (n/64)).testBit (i%64))) height (n/64)
      ((n%64)/2) bank inactive (by omega) (by rw [eq];simp [flag_bit,bit]) test
    rw [eq] at h
    simp only [inactive,Bool.and_eq_true,beq_iff_eq] at h
    have mu : ArithmeticFunction.moebius n=0 := by
      by_contra nz
      exact sq (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp nz)
    simp [mu,h,GoldbachIntegerWeights.raw,sq]
end GoldbachSquarefreePacked
end

section
namespace GoldbachSelectedOracle
open ArithmeticFunction GoldbachPackedFacts GoldbachIntegerWeights GoldbachLossBudget
def fallback := GoldbachFactorTree.arithmetic Nat.minFac 20
theorem fallback_spec {d : ℕ} (hd : d ≤ 1048575) :
    fallback d = ((moebius d,d.totient),d.primeFactors.card) :=
  GoldbachFactorTree.arithmetic_spec _ (fun n hp _ => ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd n⟩)
    hd (hd.trans (by decide))
def pairAt (data : ℕ → ℕ) (d : ℕ) : ℤ × ℕ :=
  if d%2=1 then
    ((pair (data d)).1, if GoldbachSquarefree1048575.keep d then (pair (data d)).2 else (fallback d).1.2)
  else (fallback d).1
def degreeAt (data : ℕ → ℕ) (d : ℕ) :=
  if d%2=1 ∧ GoldbachSquarefree1048575.keep d=true then degree (data d) else (fallback d).2
def base (data : ℕ → ℕ) (d : ℕ) :=
  if d%2=1 then GoldbachPackedFacts.weight (data d) else raw 256 1000000000 d (fallback d).1.1 (fallback d).1.2
def optional (data : ℕ → ℕ) (a d : ℕ) := if d≤a then base data d else min 0 (base data d)
def Correct (N : ℕ) (data : ℕ → ℕ) : Prop :=
  ∀ d ≤ N, Odd d → (pair (data d)).1 = moebius d ∧
    GoldbachPackedFacts.weight (data d) = raw 256 1000000000 d (moebius d) d.totient ∧
    (Squarefree d → (pair (data d)).2 = d.totient ∧ degree (data d) = d.primeFactors.card)
theorem fields {N : ℕ} (bound : N ≤ 1048575) (data : ℕ → ℕ) (spec : Correct N data)
    {d : ℕ} (hd : d ≤ N) :
    pairAt data d = (moebius d,d.totient) ∧ degreeAt data d = d.primeFactors.card ∧
    base data d = integerWeight 256 1000000000 d d := by
  have hi := hd.trans bound
  have slow := fallback_spec hi
  have rawEq : raw 256 1000000000 d (moebius d) d.totient = integerWeight 256 1000000000 d d := by
    simpa [GoldbachIntegerWeights.weight] using weight_spec 256 1000000000 d d _ (rfl : (moebius d,d.totient)=_)
  by_cases odd : d%2=1
  · have facts := spec d hd (Nat.odd_iff.mpr odd)
    by_cases keep : GoldbachSquarefree1048575.keep d=true
    · have active := facts.2.2 ((GoldbachSquarefree1048575.keep_iff d).mp keep).2
      simp [pairAt,degreeAt,base,odd,keep,facts.1,facts.2.1,active.1,active.2,rawEq]
    · simp [pairAt,degreeAt,base,odd,keep,slow,facts.1,facts.2.1,rawEq]
  · simp [pairAt,degreeAt,base,odd,slow,rawEq]
theorem optional_spec {N : ℕ} (bound : N ≤ 1048575) (data : ℕ → ℕ) (spec : Correct N data)
    {a d : ℕ} (hd : d ≤ N) :
    optional data a d = integerWeight 256 1000000000 a d := by
  rw [optional_weight,optional,(fields bound data spec hd).2.2]
end GoldbachSelectedOracle
end

section
namespace GoldbachSharedArithmetic1048575
open ArithmeticFunction GoldbachPackedFacts
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def snapshot : Array (Array ℕ) := eval% (Array.range 128).map (fun b =>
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
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def word (page : ℕ) := (snapshot[page/128]?.getD #[])[page%128]?.getD 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def decoded (d : ℕ) := ((snapshot[d/8192]?.getD #[])[d/64%128]?.getD 0 >>> (80*(d%64))) % 2^80
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def Spec : Prop := let z := decoded; ∀ d≤1048575, Odd d →
    let m := moebius d
    let k := (d^256).log2
    let w := -m*((if 0≤ -m then k*6931471803 else (k+1)*6931471808:ℕ):ℤ)/(2560*d.totient:ℕ)
    ((z d%4:ℕ):ℤ)-1=m ∧ (((z d >>>25)%2^32:ℕ):ℤ)-2147483648=w ∧
    (Squarefree d → (z d >>>2)%2^20=d.totient ∧ (z d >>>22)%8=d.primeFactors.card)
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def bank : GoldbachBitPages.Pages := eval% generate 64 14 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def data := slot 64 14 bank
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def pageOK (j : ℕ) := word j == leaf 14 bank j
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem start : ∀ j<0, pageOK j=true := by omega
end GoldbachBundlePrivate19
open GoldbachBundlePrivate19
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem bound512 : ∀ j<512, pageOK j=true := GoldbachIntegerWeights.append_range pageOK 0 512 start (by decide +kernel)
end GoldbachBundlePrivate19
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem bound1024 : ∀ j<1024, pageOK j=true := GoldbachIntegerWeights.append_range pageOK 512 512 bound512 (by decide +kernel)
end GoldbachBundlePrivate19
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem bound1536 : ∀ j<1536, pageOK j=true := GoldbachIntegerWeights.append_range pageOK 1024 512 bound1024 (by decide +kernel)
end GoldbachBundlePrivate19
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem bound2048 : ∀ j<2048, pageOK j=true := GoldbachIntegerWeights.append_range pageOK 1536 512 bound1536 (by decide +kernel)
end GoldbachBundlePrivate19
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem bound2560 : ∀ j<2560, pageOK j=true := GoldbachIntegerWeights.append_range pageOK 2048 512 bound2048 (by decide +kernel)
end GoldbachBundlePrivate19
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem bound3072 : ∀ j<3072, pageOK j=true := GoldbachIntegerWeights.append_range pageOK 2560 512 bound2560 (by decide +kernel)
end GoldbachBundlePrivate19
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem bound3584 : ∀ j<3584, pageOK j=true := GoldbachIntegerWeights.append_range pageOK 3072 512 bound3072 (by decide +kernel)
end GoldbachBundlePrivate19
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem bound4096 : ∀ j<4096, pageOK j=true := GoldbachIntegerWeights.append_range pageOK 3584 512 bound3584 (by decide +kernel)
end GoldbachBundlePrivate19
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem bound4608 : ∀ j<4608, pageOK j=true := GoldbachIntegerWeights.append_range pageOK 4096 512 bound4096 (by decide +kernel)
end GoldbachBundlePrivate19
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem bound5120 : ∀ j<5120, pageOK j=true := GoldbachIntegerWeights.append_range pageOK 4608 512 bound4608 (by decide +kernel)
end GoldbachBundlePrivate19
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem bound5632 : ∀ j<5632, pageOK j=true := GoldbachIntegerWeights.append_range pageOK 5120 512 bound5120 (by decide +kernel)
end GoldbachBundlePrivate19
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem bound6144 : ∀ j<6144, pageOK j=true := GoldbachIntegerWeights.append_range pageOK 5632 512 bound5632 (by decide +kernel)
end GoldbachBundlePrivate19
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem bound6656 : ∀ j<6656, pageOK j=true := GoldbachIntegerWeights.append_range pageOK 6144 512 bound6144 (by decide +kernel)
end GoldbachBundlePrivate19
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem bound7168 : ∀ j<7168, pageOK j=true := GoldbachIntegerWeights.append_range pageOK 6656 512 bound6656 (by decide +kernel)
end GoldbachBundlePrivate19
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem bound7680 : ∀ j<7680, pageOK j=true := GoldbachIntegerWeights.append_range pageOK 7168 512 bound7168 (by decide +kernel)
end GoldbachBundlePrivate19
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem bound8192 : ∀ j<8192, pageOK j=true := GoldbachIntegerWeights.append_range pageOK 7680 512 bound7680 (by decide +kernel)
end GoldbachBundlePrivate19
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem bound8704 : ∀ j<8704, pageOK j=true := GoldbachIntegerWeights.append_range pageOK 8192 512 bound8192 (by decide +kernel)
end GoldbachBundlePrivate19
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem bound9216 : ∀ j<9216, pageOK j=true := GoldbachIntegerWeights.append_range pageOK 8704 512 bound8704 (by decide +kernel)
end GoldbachBundlePrivate19
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem bound9728 : ∀ j<9728, pageOK j=true := GoldbachIntegerWeights.append_range pageOK 9216 512 bound9216 (by decide +kernel)
end GoldbachBundlePrivate19
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem bound10240 : ∀ j<10240, pageOK j=true := GoldbachIntegerWeights.append_range pageOK 9728 512 bound9728 (by decide +kernel)
end GoldbachBundlePrivate19
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem bound10752 : ∀ j<10752, pageOK j=true := GoldbachIntegerWeights.append_range pageOK 10240 512 bound10240 (by decide +kernel)
end GoldbachBundlePrivate19
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem bound11264 : ∀ j<11264, pageOK j=true := GoldbachIntegerWeights.append_range pageOK 10752 512 bound10752 (by decide +kernel)
end GoldbachBundlePrivate19
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem bound11776 : ∀ j<11776, pageOK j=true := GoldbachIntegerWeights.append_range pageOK 11264 512 bound11264 (by decide +kernel)
end GoldbachBundlePrivate19
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem bound12288 : ∀ j<12288, pageOK j=true := GoldbachIntegerWeights.append_range pageOK 11776 512 bound11776 (by decide +kernel)
end GoldbachBundlePrivate19
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem bound12800 : ∀ j<12800, pageOK j=true := GoldbachIntegerWeights.append_range pageOK 12288 512 bound12288 (by decide +kernel)
end GoldbachBundlePrivate19
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem bound13312 : ∀ j<13312, pageOK j=true := GoldbachIntegerWeights.append_range pageOK 12800 512 bound12800 (by decide +kernel)
end GoldbachBundlePrivate19
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem bound13824 : ∀ j<13824, pageOK j=true := GoldbachIntegerWeights.append_range pageOK 13312 512 bound13312 (by decide +kernel)
end GoldbachBundlePrivate19
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem bound14336 : ∀ j<14336, pageOK j=true := GoldbachIntegerWeights.append_range pageOK 13824 512 bound13824 (by decide +kernel)
end GoldbachBundlePrivate19
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem bound14848 : ∀ j<14848, pageOK j=true := GoldbachIntegerWeights.append_range pageOK 14336 512 bound14336 (by decide +kernel)
end GoldbachBundlePrivate19
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem bound15360 : ∀ j<15360, pageOK j=true := GoldbachIntegerWeights.append_range pageOK 14848 512 bound14848 (by decide +kernel)
end GoldbachBundlePrivate19
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem bound15872 : ∀ j<15872, pageOK j=true := GoldbachIntegerWeights.append_range pageOK 15360 512 bound15360 (by decide +kernel)
end GoldbachBundlePrivate19
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem bound16384 : ∀ j<16384, pageOK j=true := GoldbachIntegerWeights.append_range pageOK 15872 512 bound15872 (by decide +kernel)
end GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem decoded_eq {d : ℕ} (hd : d≤1048575) : decoded d=data d := by
  have eq := beq_iff_eq.mp (bound16384 (d/64) (by omega))
  change word (d/64) = leaf 14 bank (d/64) at eq
  change ((snapshot[d/8192]?.getD #[])[d/64%128]?.getD 0 >>> (80*(d%64))) % 2^80 = _
  have page : d/8192=d/64/128 := by omega
  rw [page]
  change (word (d/64) >>> (80*(d%64))) % 2^80 = _
  rw [eq]
  rfl
namespace GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem raw_eq (d : ℕ) (m : ℤ) (phi : ℕ) :
    GoldbachIntegerWeights.raw 256 1000000000 d m phi =
      -m*((if 0≤ -m then (d^256).log2*6931471803 else ((d^256).log2+1)*6931471808:ℕ):ℤ)/(2560*phi:ℕ) := by
  by_cases zero : m=0
  · simp [zero,GoldbachIntegerWeights.raw]
  simp only [GoldbachIntegerWeights.raw,if_neg zero]
  set a := (if 0 ≤ -m then (d^256).log2 * 6931471803 else ((d^256).log2 + 1) * 6931471808 : ℕ)
  have den : ((10000000000 * 256 * phi:ℕ):ℤ) = ((2560*phi:ℕ):ℤ)*1000000000 := by push_cast;ring
  rw [den,show ((1000000000:ℕ):ℤ) * -m * a = (-m*a)*1000000000 by push_cast;ring]
  exact Int.mul_ediv_mul_of_pos_left _ _ (by decide)
end GoldbachBundlePrivate19
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem correct_iff : Spec ↔ GoldbachSelectedOracle.Correct 1048575 data := by
  constructor <;> intro facts d hd odd
  · have g := facts d hd odd
    rw [decoded_eq hd] at g
    rw [raw_eq]
    exact g
  · have g := facts d hd odd
    rw [raw_eq] at g
    change (((decoded d%4:ℕ):ℤ)-1 = _) ∧ _
    rw [decoded_eq hd]
    exact g
end GoldbachSharedArithmetic1048575
end

section
namespace GoldbachSelectedArithmetic1048575
open GoldbachPackedFacts GoldbachPackedCheck
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
def bank : GoldbachBitPages.Pages := eval% generate 64 14 0
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
def data := slot 64 14 bank
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def page (j : ℕ) := GoldbachSquarefreePacked.pageTest 14 j bank
end GoldbachBundlePrivate20
open GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block0 : Covered page 0 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block128 : Covered page 128 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block256 : Covered page 256 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block384 : Covered page 384 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block512 : Covered page 512 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block640 : Covered page 640 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block768 : Covered page 768 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block896 : Covered page 896 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block1024 : Covered page 1024 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block1152 : Covered page 1152 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block1280 : Covered page 1280 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block1408 : Covered page 1408 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block1536 : Covered page 1536 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block1664 : Covered page 1664 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block1792 : Covered page 1792 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block1920 : Covered page 1920 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block2048 : Covered page 2048 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block2176 : Covered page 2176 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block2304 : Covered page 2304 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block2432 : Covered page 2432 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block2560 : Covered page 2560 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block2688 : Covered page 2688 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block2816 : Covered page 2816 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block2944 : Covered page 2944 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block3072 : Covered page 3072 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block3200 : Covered page 3200 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block3328 : Covered page 3328 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block3456 : Covered page 3456 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block3584 : Covered page 3584 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block3712 : Covered page 3712 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block3840 : Covered page 3840 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block3968 : Covered page 3968 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block4096 : Covered page 4096 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block4224 : Covered page 4224 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block4352 : Covered page 4352 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block4480 : Covered page 4480 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block4608 : Covered page 4608 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block4736 : Covered page 4736 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block4864 : Covered page 4864 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block4992 : Covered page 4992 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block5120 : Covered page 5120 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block5248 : Covered page 5248 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block5376 : Covered page 5376 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block5504 : Covered page 5504 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block5632 : Covered page 5632 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block5760 : Covered page 5760 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block5888 : Covered page 5888 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block6016 : Covered page 6016 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block6144 : Covered page 6144 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block6272 : Covered page 6272 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block6400 : Covered page 6400 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block6528 : Covered page 6528 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block6656 : Covered page 6656 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block6784 : Covered page 6784 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block6912 : Covered page 6912 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block7040 : Covered page 7040 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block7168 : Covered page 7168 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block7296 : Covered page 7296 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block7424 : Covered page 7424 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block7552 : Covered page 7552 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block7680 : Covered page 7680 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block7808 : Covered page 7808 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block7936 : Covered page 7936 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block8064 : Covered page 8064 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block8192 : Covered page 8192 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block8320 : Covered page 8320 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block8448 : Covered page 8448 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block8576 : Covered page 8576 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block8704 : Covered page 8704 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block8832 : Covered page 8832 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block8960 : Covered page 8960 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block9088 : Covered page 9088 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block9216 : Covered page 9216 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block9344 : Covered page 9344 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block9472 : Covered page 9472 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block9600 : Covered page 9600 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block9728 : Covered page 9728 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block9856 : Covered page 9856 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block9984 : Covered page 9984 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block10112 : Covered page 10112 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block10240 : Covered page 10240 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block10368 : Covered page 10368 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block10496 : Covered page 10496 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block10624 : Covered page 10624 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block10752 : Covered page 10752 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block10880 : Covered page 10880 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block11008 : Covered page 11008 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block11136 : Covered page 11136 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block11264 : Covered page 11264 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block11392 : Covered page 11392 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block11520 : Covered page 11520 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block11648 : Covered page 11648 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block11776 : Covered page 11776 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block11904 : Covered page 11904 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block12032 : Covered page 12032 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block12160 : Covered page 12160 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block12288 : Covered page 12288 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block12416 : Covered page 12416 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block12544 : Covered page 12544 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block12672 : Covered page 12672 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block12800 : Covered page 12800 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block12928 : Covered page 12928 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block13056 : Covered page 13056 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block13184 : Covered page 13184 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block13312 : Covered page 13312 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block13440 : Covered page 13440 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block13568 : Covered page 13568 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block13696 : Covered page 13696 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block13824 : Covered page 13824 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block13952 : Covered page 13952 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block14080 : Covered page 14080 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block14208 : Covered page 14208 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block14336 : Covered page 14336 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block14464 : Covered page 14464 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block14592 : Covered page 14592 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block14720 : Covered page 14720 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block14848 : Covered page 14848 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block14976 : Covered page 14976 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block15104 : Covered page 15104 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block15232 : Covered page 15232 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block15360 : Covered page 15360 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block15488 : Covered page 15488 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block15616 : Covered page 15616 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block15744 : Covered page 15744 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block15872 : Covered page 15872 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block16000 : Covered page 16000 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block16128 : Covered page 16128 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem block16256 : Covered page 16256 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply join 4
  all_goals apply four
  all_goals decide +kernel
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b0len256 : Covered page 0 256 := join 128 block0 block128
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b256len256 : Covered page 256 256 := join 128 block256 block384
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b512len256 : Covered page 512 256 := join 128 block512 block640
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b768len256 : Covered page 768 256 := join 128 block768 block896
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b1024len256 : Covered page 1024 256 := join 128 block1024 block1152
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b1280len256 : Covered page 1280 256 := join 128 block1280 block1408
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b1536len256 : Covered page 1536 256 := join 128 block1536 block1664
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b1792len256 : Covered page 1792 256 := join 128 block1792 block1920
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b2048len256 : Covered page 2048 256 := join 128 block2048 block2176
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b2304len256 : Covered page 2304 256 := join 128 block2304 block2432
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b2560len256 : Covered page 2560 256 := join 128 block2560 block2688
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b2816len256 : Covered page 2816 256 := join 128 block2816 block2944
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b3072len256 : Covered page 3072 256 := join 128 block3072 block3200
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b3328len256 : Covered page 3328 256 := join 128 block3328 block3456
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b3584len256 : Covered page 3584 256 := join 128 block3584 block3712
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b3840len256 : Covered page 3840 256 := join 128 block3840 block3968
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b4096len256 : Covered page 4096 256 := join 128 block4096 block4224
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b4352len256 : Covered page 4352 256 := join 128 block4352 block4480
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b4608len256 : Covered page 4608 256 := join 128 block4608 block4736
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b4864len256 : Covered page 4864 256 := join 128 block4864 block4992
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b5120len256 : Covered page 5120 256 := join 128 block5120 block5248
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b5376len256 : Covered page 5376 256 := join 128 block5376 block5504
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b5632len256 : Covered page 5632 256 := join 128 block5632 block5760
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b5888len256 : Covered page 5888 256 := join 128 block5888 block6016
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b6144len256 : Covered page 6144 256 := join 128 block6144 block6272
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b6400len256 : Covered page 6400 256 := join 128 block6400 block6528
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b6656len256 : Covered page 6656 256 := join 128 block6656 block6784
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b6912len256 : Covered page 6912 256 := join 128 block6912 block7040
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b7168len256 : Covered page 7168 256 := join 128 block7168 block7296
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b7424len256 : Covered page 7424 256 := join 128 block7424 block7552
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b7680len256 : Covered page 7680 256 := join 128 block7680 block7808
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b7936len256 : Covered page 7936 256 := join 128 block7936 block8064
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b8192len256 : Covered page 8192 256 := join 128 block8192 block8320
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b8448len256 : Covered page 8448 256 := join 128 block8448 block8576
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b8704len256 : Covered page 8704 256 := join 128 block8704 block8832
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b8960len256 : Covered page 8960 256 := join 128 block8960 block9088
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b9216len256 : Covered page 9216 256 := join 128 block9216 block9344
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b9472len256 : Covered page 9472 256 := join 128 block9472 block9600
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b9728len256 : Covered page 9728 256 := join 128 block9728 block9856
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b9984len256 : Covered page 9984 256 := join 128 block9984 block10112
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b10240len256 : Covered page 10240 256 := join 128 block10240 block10368
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b10496len256 : Covered page 10496 256 := join 128 block10496 block10624
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b10752len256 : Covered page 10752 256 := join 128 block10752 block10880
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b11008len256 : Covered page 11008 256 := join 128 block11008 block11136
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b11264len256 : Covered page 11264 256 := join 128 block11264 block11392
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b11520len256 : Covered page 11520 256 := join 128 block11520 block11648
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b11776len256 : Covered page 11776 256 := join 128 block11776 block11904
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b12032len256 : Covered page 12032 256 := join 128 block12032 block12160
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b12288len256 : Covered page 12288 256 := join 128 block12288 block12416
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b12544len256 : Covered page 12544 256 := join 128 block12544 block12672
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b12800len256 : Covered page 12800 256 := join 128 block12800 block12928
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b13056len256 : Covered page 13056 256 := join 128 block13056 block13184
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b13312len256 : Covered page 13312 256 := join 128 block13312 block13440
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b13568len256 : Covered page 13568 256 := join 128 block13568 block13696
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b13824len256 : Covered page 13824 256 := join 128 block13824 block13952
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b14080len256 : Covered page 14080 256 := join 128 block14080 block14208
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b14336len256 : Covered page 14336 256 := join 128 block14336 block14464
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b14592len256 : Covered page 14592 256 := join 128 block14592 block14720
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b14848len256 : Covered page 14848 256 := join 128 block14848 block14976
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b15104len256 : Covered page 15104 256 := join 128 block15104 block15232
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b15360len256 : Covered page 15360 256 := join 128 block15360 block15488
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b15616len256 : Covered page 15616 256 := join 128 block15616 block15744
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b15872len256 : Covered page 15872 256 := join 128 block15872 block16000
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b16128len256 : Covered page 16128 256 := join 128 block16128 block16256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b0len512 : Covered page 0 512 := join 256 b0len256 b256len256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b512len512 : Covered page 512 512 := join 256 b512len256 b768len256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b1024len512 : Covered page 1024 512 := join 256 b1024len256 b1280len256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b1536len512 : Covered page 1536 512 := join 256 b1536len256 b1792len256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b2048len512 : Covered page 2048 512 := join 256 b2048len256 b2304len256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b2560len512 : Covered page 2560 512 := join 256 b2560len256 b2816len256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b3072len512 : Covered page 3072 512 := join 256 b3072len256 b3328len256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b3584len512 : Covered page 3584 512 := join 256 b3584len256 b3840len256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b4096len512 : Covered page 4096 512 := join 256 b4096len256 b4352len256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b4608len512 : Covered page 4608 512 := join 256 b4608len256 b4864len256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b5120len512 : Covered page 5120 512 := join 256 b5120len256 b5376len256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b5632len512 : Covered page 5632 512 := join 256 b5632len256 b5888len256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b6144len512 : Covered page 6144 512 := join 256 b6144len256 b6400len256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b6656len512 : Covered page 6656 512 := join 256 b6656len256 b6912len256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b7168len512 : Covered page 7168 512 := join 256 b7168len256 b7424len256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b7680len512 : Covered page 7680 512 := join 256 b7680len256 b7936len256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b8192len512 : Covered page 8192 512 := join 256 b8192len256 b8448len256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b8704len512 : Covered page 8704 512 := join 256 b8704len256 b8960len256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b9216len512 : Covered page 9216 512 := join 256 b9216len256 b9472len256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b9728len512 : Covered page 9728 512 := join 256 b9728len256 b9984len256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b10240len512 : Covered page 10240 512 := join 256 b10240len256 b10496len256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b10752len512 : Covered page 10752 512 := join 256 b10752len256 b11008len256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b11264len512 : Covered page 11264 512 := join 256 b11264len256 b11520len256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b11776len512 : Covered page 11776 512 := join 256 b11776len256 b12032len256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b12288len512 : Covered page 12288 512 := join 256 b12288len256 b12544len256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b12800len512 : Covered page 12800 512 := join 256 b12800len256 b13056len256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b13312len512 : Covered page 13312 512 := join 256 b13312len256 b13568len256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b13824len512 : Covered page 13824 512 := join 256 b13824len256 b14080len256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b14336len512 : Covered page 14336 512 := join 256 b14336len256 b14592len256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b14848len512 : Covered page 14848 512 := join 256 b14848len256 b15104len256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b15360len512 : Covered page 15360 512 := join 256 b15360len256 b15616len256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b15872len512 : Covered page 15872 512 := join 256 b15872len256 b16128len256
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b0len1024 : Covered page 0 1024 := join 512 b0len512 b512len512
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b1024len1024 : Covered page 1024 1024 := join 512 b1024len512 b1536len512
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b2048len1024 : Covered page 2048 1024 := join 512 b2048len512 b2560len512
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b3072len1024 : Covered page 3072 1024 := join 512 b3072len512 b3584len512
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b4096len1024 : Covered page 4096 1024 := join 512 b4096len512 b4608len512
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b5120len1024 : Covered page 5120 1024 := join 512 b5120len512 b5632len512
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b6144len1024 : Covered page 6144 1024 := join 512 b6144len512 b6656len512
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b7168len1024 : Covered page 7168 1024 := join 512 b7168len512 b7680len512
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b8192len1024 : Covered page 8192 1024 := join 512 b8192len512 b8704len512
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b9216len1024 : Covered page 9216 1024 := join 512 b9216len512 b9728len512
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b10240len1024 : Covered page 10240 1024 := join 512 b10240len512 b10752len512
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b11264len1024 : Covered page 11264 1024 := join 512 b11264len512 b11776len512
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b12288len1024 : Covered page 12288 1024 := join 512 b12288len512 b12800len512
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b13312len1024 : Covered page 13312 1024 := join 512 b13312len512 b13824len512
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b14336len1024 : Covered page 14336 1024 := join 512 b14336len512 b14848len512
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b15360len1024 : Covered page 15360 1024 := join 512 b15360len512 b15872len512
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b0len2048 : Covered page 0 2048 := join 1024 b0len1024 b1024len1024
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b2048len2048 : Covered page 2048 2048 := join 1024 b2048len1024 b3072len1024
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b4096len2048 : Covered page 4096 2048 := join 1024 b4096len1024 b5120len1024
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b6144len2048 : Covered page 6144 2048 := join 1024 b6144len1024 b7168len1024
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b8192len2048 : Covered page 8192 2048 := join 1024 b8192len1024 b9216len1024
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b10240len2048 : Covered page 10240 2048 := join 1024 b10240len1024 b11264len1024
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b12288len2048 : Covered page 12288 2048 := join 1024 b12288len1024 b13312len1024
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b14336len2048 : Covered page 14336 2048 := join 1024 b14336len1024 b15360len1024
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b0len4096 : Covered page 0 4096 := join 2048 b0len2048 b2048len2048
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b4096len4096 : Covered page 4096 4096 := join 2048 b4096len2048 b6144len2048
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b8192len4096 : Covered page 8192 4096 := join 2048 b8192len2048 b10240len2048
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b12288len4096 : Covered page 12288 4096 := join 2048 b12288len2048 b14336len2048
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b0len8192 : Covered page 0 8192 := join 4096 b0len4096 b4096len4096
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b8192len8192 : Covered page 8192 8192 := join 4096 b8192len4096 b12288len4096
end GoldbachBundlePrivate20
namespace GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b0len16384 : Covered page 0 16384 := join 8192 b0len8192 b8192len8192
end GoldbachBundlePrivate20
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem facts {d : ℕ} (hd : d ≤ 1048575) (odd : Odd d) :
    (pair (data d)).1 = ArithmeticFunction.moebius d ∧
    weight (data d) = GoldbachIntegerWeights.raw 256 1000000000 d (ArithmeticFunction.moebius d) d.totient ∧
    (Squarefree d → (pair (data d)).2 = d.totient ∧ degree (data d) = d.primeFactors.card) :=
  GoldbachSquarefreePacked.data (pages:=16384) (height:=14) bank (by decide) b0len16384 (by omega) odd
end GoldbachSelectedArithmetic1048575
end

section
theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H1_R1_H3_R1_H4_R1.H1 :=
  GoldbachSharedArithmetic1048575.correct_iff.mpr
    (fun _ hd odd => GoldbachSelectedArithmetic1048575.facts hd odd)
end
