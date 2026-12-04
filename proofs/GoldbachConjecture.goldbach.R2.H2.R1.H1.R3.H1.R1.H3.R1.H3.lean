import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H1_R1_H3_R1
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
namespace GoldbachCutoff
def cutoff (n : ℕ) := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
theorem cube_lt (n : ℕ) (hn : 0 < n) : n ^ 3 < (cutoff n + 1) ^ 8 := by
  let q := Nat.sqrt (Nat.sqrt n)
  have hq : 0 < q := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr hn)
  have qfour : q ^ 4 ≤ n := calc
    q ^ 4 = (q ^ 2) ^ 2 := by ring
    _ ≤ (Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left (Nat.sqrt_le' _) _
    _ ≤ n := Nat.sqrt_le' _
  have bound : n < (cutoff n + 1)^2 * q := by
    apply (Nat.div_lt_iff_lt_mul hq).mp
    exact Nat.lt_succ_sqrt' _
  have h : n^3 * n < (cutoff n + 1)^8 * n := calc
    n^3 * n = n^4 := by ring
    _ < ((cutoff n + 1)^2 * q)^4 := Nat.pow_lt_pow_left bound (by decide)
    _ = (cutoff n + 1)^8 * q^4 := by ring
    _ ≤ (cutoff n + 1)^8 * n := Nat.mul_le_mul_left _ qfour
  exact Nat.lt_of_mul_lt_mul_right h
theorem min_cutoff {n : ℕ} (hn : 50000 < n) : 57 ≤ cutoff n := by
  by_contra! h
  have h1 := cube_lt n (by omega)
  have h2 := Nat.pow_le_pow_left (show cutoff n + 1 ≤ 57 by omega) 8
  have h3 := Nat.pow_le_pow_left (show 50001 ≤ n by omega) 3
  omega
theorem middle_cutoff {n : ℕ} (hn : n ≤ 10^25) : cutoff n < 10^12 := by
  unfold cutoff
  apply Nat.sqrt_lt'.mpr
  by_cases hs : n < 10^24
  · exact lt_of_le_of_lt (Nat.div_le_self _ _) (by norm_num at hs ⊢; omega)
  · have lo : 10^24 ≤ n := by omega
    have hq := Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt lo)
    have hcalc : Nat.sqrt (Nat.sqrt (10^24)) = 10^6 := by decide +kernel
    rw [hcalc] at hq
    apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
    have hh := Nat.mul_le_mul_left ((10^12)^2) hq
    omega
end GoldbachCutoff
end

section
namespace GoldbachMoebiusSieve
open ArithmeticFunction
def stamp (p : ℕ) : ℕ → Array ℕ → Array ℕ
  | 0, a => a
  | k+1, a => stamp p k (a.setIfInBounds (p*(k+1)) p)
namespace GoldbachBundlePrivate3
private theorem stamp_size (p k : ℕ) (a : Array ℕ) : (stamp p k a).size = a.size := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp [stamp, ih]
end GoldbachBundlePrivate3
open GoldbachBundlePrivate3
namespace GoldbachBundlePrivate3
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
end GoldbachBundlePrivate3
namespace GoldbachBundlePrivate3
private theorem stamp_miss (p k n : ℕ) (a : Array ℕ) (hd : ¬p ∣ n) :
    (stamp p k a)[n]? = a[n]? := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [stamp, ih]
    apply Array.getElem?_setIfInBounds_ne
    intro h
    exact hd ⟨k+1,h.symm⟩
end GoldbachBundlePrivate3
def table (N : ℕ) : ℕ → Array ℕ
  | 0 => Array.replicate (N+1) 0
  | k+1 =>
    let a := table N k
    if (k+1).Prime then stamp (k+1) (N/(k+1)) a else a
namespace GoldbachBundlePrivate3
private theorem table_size (N k : ℕ) : (table N k).size = N+1 := by
  induction k with
  | zero => simp [table]
  | succ k ih => simp only [table]; split <;> simp [stamp_size, ih]
end GoldbachBundlePrivate3
namespace GoldbachBundlePrivate3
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
end GoldbachBundlePrivate3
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
namespace GoldbachThirdBandParameters524287
structure Entry where
  A : ℕ
  B : ℕ
  k : ℕ
  L : ℕ
  keys : List ℕ
  fieldBits : ℕ
  indexBits : ℕ
  indices : ℕ
  rows : Array ℕ
def Entry.threshold (p : Entry) (i j : ℕ) : ℤ :=
  let n := (p.indices >>> (i*p.indexBits)) % 2^p.indexBits
  let z := p.rows[n]?.getD 0
  (((z >>> (j*p.fieldBits)) % 2^p.fieldBits % 2147483648 : ℕ) : ℤ)
def band0 : Entry := ⟨252199,271113,9,53,[1,1717,1751,1819,1843,1853,1919,1921,1957,2033,2071,2329,2363,2369,2489,2507,2533,2567,2603,2641,2669,2771,2839,2869,2941,3043,3077,3097,3247,3281,3349,3587,3629,3781,3791,3859,3893,3961,4267,4313,4351,4369,4427,4471,4777,4811,7429],21,5,0xffbbcdeb38bdab49ca307b9ac5a928398a418820,#[0x2e4ed15cac0a414c4d36e00000,0x811423cbe31c95bcd73a400000,0x4720c2178d8fc0647699a00000,0x5708f28f52934630911fa00000,0x468a12131f0f9f08759e600000,0x424de1f33b8eaeec6e8e800000,0xc0e6e5ac702ab80141a5c00000,0xace96515eca64ab92050c00000,0x9c6a9499b922a39104cf800000,0x72f6036197197560bfb0200000,0x982e5479d5a1b374fdbfc00000,0x627732e56315ce38a42ee00000,0x5e3af2c57f94de1c9d1f000000,0x725f535d28995404beb4e00000,0x6e23233d451863e8b7a5000000,0xecbc26f679b46cfd8abc200000,0x5da442c11114bcc09c23c00000,0xdc3d467a4630c5d56f3b000000,0xd801165a62afd5b9682b200000,0xc83fd5e3c2ac588d4de6000000,0xc40395c3df2b687146d6200000,0x8e4c742f6c9f8334ed45400000,0xb384c547aba7c1492b54e00000,0x8a10340f891e9318e635800000,0x79916393559aebf0cab4400000,0x8979840b1a9e71bce53a400000,0x1081297c44fba7ad1b851600000,0x103d657a46c398ab5b141a00000,0xf357872838b5e38d95c0600000,0xdf5a0691b5317645746b600000,0xa566a4dd5f24a0ed13cac00000,0x11f2cc872424a7699ded6c00000]⟩
def band1 : Entry := ⟨271113,291446,9,53,[1,1853,2033,2071,2147,2159,2227,2567,2641,2669,2771,2831,2839,2869,2941,3043,3077,3097,3281,3349,3439,3859,3893,4063,4097],21,5,0xffbbcdeb38bdab49ca307b9ac5a928398a418820,#[0x5047025c7111c71885db200000,0x93a5d457b3a0b274f630a00000,0x6e8163400a9878c8b842400000,0x65dfe2ff0e168f7ca9de000000,0x6e8423401f187964b846c00000,0x69d4331cd4976facb076000000,0xda2e466ac5b0511d6bcc200000,0xc41d65c4a12b6e294701400000,0xb1e2e53b61a764c1289c400000,0x841a43e2a79d412cdc45000000,0xad33051816a65b0520cb800000,0x8cbe8423b89f2b14eaadc00000,0x880e94006e1e215ce2dd000000,0x841cf3e2bc1d41c4dc49a00000,0x7f6d13bf719c380cd478e00000,0x10aa5d7d7b3bb0cd1bc9cc00000,0x88115400829e21f4e2e1a00000,0xf86b674e73b703699e37c00000,0xf3bb772b2935f9ad9667000000,0xe25a86a84f322075796cc00000,0xddaa968504b116b9719c000000,0xa25754c655a3f3750eb0a00000,0xcb7015fbc4ad0d515337200000,0x9da774a30b22e9bd06dfe00000,0xa64bb4e41ba4d3a51548a00000,0x9daa24a31fa2ea5906e4800000,0x128e2f8bb61c1bf1def08600000,0x1243308981740b561e737a00000,0x111f8880ed73cabf9c8d2a00000,0xfbe7b768b2b7c905a407a00000,0xbbe48586b8a99c05394b800000,0x14270297bc4c767ae19a3200000]⟩
def band2 : Entry := ⟨291446,313304,9,53,[1,1957,2147,2159,2227,2323,2329,2363,2771,2831,2839,2869,2941,2983,3013,3043,3077,3097,3173,3247,3281,3287,3349,3383,3587,3791,4351,4369,7429],21,5,0xffbbcdeb38bdab49ca307b9ac5a928398a418820,#[0x4ad602337890929c7cc8600000,0x89fe840f041e8f30e618000000,0x672e3308e396d984ac0b800000,0x5f10d2cbca150d7c9e83a00000,0x6721d3088696d6c8abf6e00000,0x62bfe2e78715de54a4a8200000,0xcc0a76004f2d2f815438800000,0xb75be56496289b0131bc400000,0xa64a64e41224d35d1546800000,0x7b6903a1351b5460cdc6a00000,0xa1e874c312a3dae50df7c00000,0x837a03ddf19d1db0db3a000000,0x7f1813bcf19c253cd3eb200000,0x7b5cb3a0d81b51a8cdb2200000,0x76fab37fd81a5930c663600000,0xf967d755e0b73b519fdcc00000,0x7f0bc3bc951c2280d3d6a00000,0xe85656d55d3373ad8367000000,0xe3f466b45d327b397c18400000,0xd3a7c639a42edf2d60eac00000,0xcf45c618a42de6b5599c000000,0x97b4e47643219890fcf5200000,0xbe34559820aa1f153d26400000,0x9352e4554320a018f5a6600000,0x9b63f491ffa269690319a00000,0x93469454e6209d5cf591e00000,0x115b3b82aeebd7f7dcf0b400000,0x11151b809ef3c8709c7bc800000,0x1004047896b38bf65ab46c00000,0xeb91a6edb2342ae588ca800000,0xaf9ec52a5126e44524d4e00000,0x12d9d98defd42cb35f6eb000000]⟩
def band3 : Entry := ⟨313304,336801,9,53,[1,2147,2159,2227,2329,2363,2413,2489,2507,2533,2567,2941,3043,3077,3097,3173,3247,3281,3287,3349,3383,3401,3439,3587,3629,3781,3791,3859,3893,4009,4063,4097,4427,4471,4709,4777,5321,7429],21,5,0xffbbcdeb38bdab49ca307b9ac5a928398a418820,#[0x45ca820d7c8f749c745f000000,0x810433cb6b1c9234d71fc00000,0x605c62d58a9556e8a0ac800000,0x58bea29c3213a72093f9800000,0x604692d4e6155214a088200000,0x5c2bf2b5ff94696899b0400000,0xbedc659d122a444d3e3e800000,0xab7c850b31a5f9ed1df0600000,0x9b803492d4a26fa90348c00000,0x735083644019896cc047000000,0x97659473ee218700fc71000000,0x7ad8639cf41b345cccd5a00000,0x76bdd37e0d9a4bb4c5fdc00000,0x733ab3639c198498c022a00000,0x6f201344b5989becb94ac00000,0xe954b6dcd8b3ac05850f200000,0x76a7f37d691a46dcc5d9600000,0xd95866647bb021c16a67800000,0xd53dc645952f3919638fc00000,0xc5f895d29b2bd7614a19800000,0xc1ddf5b3b4aaeeb94341a00000,0x8dcc842ba99f66e0ec70000000,0xb1e1a53b57a76475289a200000,0x89b1f40cc31e7e38e598400000,0x9139d44577202928f226e00000,0x899c140c1f1e7960e573e00000,0x103d0c7a442398979b138400000,0xffb627855bb8a0d1aa60600000,0xefb9d70cfeb5168d8fb8e00000,0xdc59f67b1e30cc2d6f6ac00000,0xa42df4d42d245bad11c1600000,0x11a32284cc53eb5e5d689800000]⟩
def band4 : Entry := ⟨336801,362061,9,53,[1,2159,2329,2363,2489,2533,2567,2669,2771,2839,3173,3247,3281,3287,3349,3383,3401,3439,3473,3587,3629,3667,3791,3859,3893,3961,4063,4097,4267,4313,4351,4369,4471,4769,4777,4811,5729,7429],21,5,0xffbbcdeb38bdab49ca307b9ac5a928398a418820,#[0x411b41ea370e6b086c8f600000,0x78a4338c5c1ab768c928c00000,0x59ff72a5a193ee2c9610600000,0x52dd326feb1259bc8a2b400000,0x59e512a4db13e85495e4800000,0x560c1287e3130e348f7a200000,0xb28945404627899529b1a00000,0xa066b4b7ba23857d0b74a00000,0x916e0447002034b8f27de00000,0x6bc1632b5617dce0b3ac400000,0x8d95042a081f5a98ec13800000,0x72c9436046196b78bf65800000,0x6ef053434d989158b8fb200000,0x6ba7032a8f17d708b380600000,0x67ce030d9716fce8ad16000000,0xda4bc66ba43057a96bfd600000,0x6ed5f34287188b80b8cf200000,0xcb5315faea2d06e55306c00000,0xc77a15ddf1ac2cc54c9c600000,0xb93085725ea902c934c9a00000,0xb5579555662828a92e5f400000,0x848b33e5fa1d5a30dd01600000,0xa65ee4e4ac24d7e51568a00000,0x80b243c9021c8010d697000000,0x87ba23fdf21e0ea8e250400000,0x8097d3c83b1c7a38d66b000000,0xf315972648b5d4f59552800000,0xef3ca7095034fad58ee8200000,0xe043f6989631aa1175f1600000,0xce2166100aada5f557b4600000,0x997c1483a621fd5cffec200000,0x1080677c3f4baa855b83d400000]⟩
def band5 : Entry := ⟨362061,389215,9,53,[1,2227,2329,2489,2669,2771,2839,2869,2941,3043,3349,3383,3401,3439,3587,3611,3629,3667,3743,3749,3781,3791,3859,3893,3961,4063,4097,4267,4369,4427,4471,4607,4709,4777,4981,5111,5219,7429],20,5,0xffbbcdeb38bdab49ca307b9ac5a928398a418820,#[0x3cb0f391f135c2e3299500000,0x70be66a1ca63dec5dfed00000,0x5406f4f1594a6eb460de00000,0x4d52648c60447e34076c00000,0x53e264ef344a4e645ef700000,0x504984b908471ea42efb00000,0xa6f2b9d20b93e298b2f900000,0x95f418d22084d4b7d04700000,0x87efe7ff0d786a37154f00000,0x64a855ebc95929f53eb400000,0x845707c8e2753a76e55300000,0x6b38664e9d5efa35963f00000,0x679f8618715bca75664300000,0x6483d5e9a35909a53cce00000,0x60eaf5b37855d9f50cd200000,0xcc286c0261b4d88aa35300000,0x677b06164b5baa25645c00000,0xbe243b2f4ea86e09e85b00000,0xba8b5af923a53e59b85f00000,0xad259a2f6399603905a800000,0xa98ca9f937963078d5ac00000,0x7bd9d7490c6db576741600000,0x9b8879262589c5f81ab400000,0x7840f712e16a85b6441a00000,0x7ed0f775b47055f69ba500000,0x781c7710bb6a6566423300000,0xe359ed5fa4c9640bd8b500000,0xdfc10d2978c6344ba8b900000,0xd1bccc5666b9c9caedc000000,0xc0be2b567aaabbfa0b0e00000,0x8f726870247f1137797b00000,0xf6f27e86bbddaa2cde1a00000]⟩
def band6 : Entry := ⟨389215,418405,9,53,[1,2533,2641,2669,2941,2983,3043,3077,3097,3173,3247,3281,3587,3667,3781,3791,3859,3893,3961,4009,4063,4097,4237,4267,4369,4427,4471,4573,4607,4709,4777,4811,4981,5389,5627,5899,5933,7429,9367],20,5,0xffbbcdeb38bdab49ca307b9ac5a928398a418820,#[0x3899835453322312f30100000,0x6966e6333b5d5dd57dfe00000,0x4e78849dae4582b416c000000,0x482dd43eee3feff3c2d200000,0x4e4e349b31455d44148c00000,0x4af0046879426183e79e00000,0x9c26e92f778a525822f600000,0x8c3bd83fc27c38974ea000000,0x7f1ba77a197098169f8900000,0x5e0cd58849534f94e69100000,0x7bbd6747616d9c56729b00000,0x642d45e48c58bcf5384b00000,0x60cf05b1d455c1350b5d00000,0x5de28585cc532a24e45d00000,0x5a84555314502e64b76f00000,0xbefbdb3bfda92d09f39700000,0x60a4b5af56559bb5092900000,0xb1db9a76549d8c89448000000,0xae7d6a439c9a90c9179300000,0xa1f099869f8f72d8702a00000,0x9e926953e78c7718433d00000,0x73c196cf276689d6081b00000,0x9172288e3e80d687942600000,0x7063569c6f638e15db2e00000,0x7683c6f8b168fb662ce800000,0x70390699f2636895d8fa00000,0xd4b09c82dbbc674b152200000,0xd1525c5023b96b8ae83500000,0xc4322b8a7aadcafa391e00000,0xb4471a9ac59fb14964c800000,0x861817e34c76c846fcb900000,0xe7071d9701d0ca0c09bf00000]⟩
def band7 : Entry := ⟨418405,449785,9,53,[1,2567,2839,3043,3077,3247,3281,3349,3383,3401,3859,3893,3961,4063,4097,4163,4237,4267,4313,4351,4369,4427,4471,4541,4573,4579,4607,4709,4769,4777,4811,5219,5321,5389,5899,5933,6001,7429,9367,10013],20,5,0xffbbcdeb38bdab49ca307b9ac5a928398a418820,#[0x34c8f31ae12ec202c01e00000,0x628905cbd45748b5226500000,0x4948044f8840e9f3d18700000,0x4360c3f6a23baf4382c800000,0x4918f44cc340c033cf1200000,0x45f0c41d393df453a4f600000,0x920bf8974b815ec79c2a00000,0x832377b6cb742a16d54c00000,0x76d906fdb56946f6315900000,0x57dfe52b4a4dd734943000000,0x73b0d6ce2b667b06073d00000,0x5d9805816a52e824e07b00000,0x5a6fd551e0501c44b65e00000,0x57b0c528844dad7491bc00000,0x548894f8fa4ae194679f00000,0xb2a66a82429e40294f1100000,0x5a40b54f1a4ff284b3ea00000,0xa65bf9c92d935d08ab1e00000,0xa333c999a2909118810200000,0x977378e8ac862847e44000000,0x944b48b922835c67ba2400000,0x6c2fe65d2b5fd565a32400000,0x8800d8000d787947163100000,0x6907b62da15d0985790700000,0x6ebfd683c1621a75c55200000,0x68d8962adb5cdfc5769300000,0xc6f66bb424b03e5a5e0500000,0xc3ce3b8499ad727a33e900000,0xb783cacb84a28f598ff600000,0xa89b49eb04955a98c91800000,0x7d57b75f836f07b687fc00000,0xd81e3cb67bc5b16b42dd00000]⟩
def band8 : Entry := ⟨449785,483518,9,53,[1],20,5,0xffbbcdeb38bdab49ca307b9ac5a928398a418820,#[0x424c63e6613aba73746100000,0x75bd56ed05684ba6229100000,0x5939453f9b4f0924a62f00000,0x52a974dccb4939244ea800000,0x59a00545a64f6424ab8a00000,0x5601e50f2b4c2fc47b4800000,0xac411a21f29895d8f9c100000,0x9b29a9209289720815c400000,0x8d10f84c4b7cf56759ba00000,0x69965636055d87d5807600000,0x8972d815d079c0f7297800000,0x708ce69ee063b2e5dd5900000,0x6ceec66866607e75ad1600000,0x69fd163c105de2e585d100000,0x665ef605965aae85558f00000,0xd1ad6c557eb9bc2aecf300000,0x6d55866e7160d985b27100000,0xc394bb8138ad3f8a30ea00000,0xbff68b4abdaa0b2a00a800000,0xb27d4a7fd79e1bc94ced00000,0xaedf2a495c9ae7591cab00000,0x80e9f7954b723196b79f00000,0xa0c67975168e6ab860a100000,0x7d4bd75ed06efd36875d00000,0x844267c7ab752836e44000000,0x7db29764db6f58368cb800000,0xe9010db4c4ce65ec241d00000,0xe562ed7e49cb318bf3da00000,0xd74a2caa02beb4eb37d100000,0xc632cba8a2af911a53d400000,0x949f78be1583a6f7be8600000,0xfcb68edd8fdfdb4d2b0400000]⟩
def band9 : Entry := ⟨483518,524287,9,53,[1,3247,3281,3349,3587,3743,3791,3859,3893,3961,4063,4097,4471,4541,4573,4579,4607,4709,4769,4777,4811,4883,4981,4997,5111,5149,5219,5263,5287,5321,5389,5407,5413,5417,5419,5431,5437,5441,5443,5449,5627,5899,5933,6001,6239,6341,6749,6817,6821,6953,6973,7123,7157,7277,7327,7361,7391,7429,7463,7531,7633,7769,7939,7961,7999,8143,8227,8279,8341,8347,8417,8483,8531,8551,8653,9197,9299,9367,10013,11339,11951,12121,12673,13243,13547,13889,14467,15181,15283],20,5,0xffbbcdeb38bdab49ca307b9ac5a928398a418820,#[0x196ca17edc168571532500000,0x45daf41bf13de103a3d300000,0x25eda23b282198f1f9f100000,0x2e7a02bbe3292b726bf800000,0x256c8233902126a1f33700000,0x2319c210931f17c1d43800000,0x68d1b62a745cd9a5763700000,0x5dd42584f3531d64e39c00000,0x54c6a4fca04b18846ada00000,0x3de6c3a42a36d55339ba00000,0x5273d4d9a34909a44bdc00000,0x34d9431bd72ed072c0f800000,0x328682f8da2cc192a1fa00000,0x3d65b39c923662f3330000000,0x3b12e37995345413140100000,0x80cad79376721606b60000000,0x320562f1422c4f329b4000000,0x77bd570b236a11263d3e00000,0x756a86e8266802461e4000000,0x6cbfc665a26054d5aaa300000,0x6a6cf642a55e45f58ba500000,0x4cd26484d9440cd400c100000,0x615f75ba5256411512e300000,0x4a7fa461dc41fde3e1c300000,0x417223d98939f913690100000,0x49fe845a44418b93db0900000,0x8fb67874258679277d0700000,0x8d63a851287fdde75e0900000,0x845627c8d57539c6e54700000,0x79589723546b7d7652ac00000,0x596b45428b4f3564a8ca00000,0x9c4f5931d7af9c88479600000]⟩
def bands : Array Entry := #[band0,band1,band2,band3,band4,band5,band6,band7,band8,band9]
example : bands.size = 10 := by decide +kernel
end GoldbachThirdBandParameters524287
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
namespace GoldbachPackedMasks
open Finset ArithmeticFunction GoldbachClasses
def pack (b : ℤ) : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n+1, v => v 0 + b*pack b n (fun i => v (i+1))
theorem pack_add (b : ℤ) (n : ℕ) (v w : ℕ → ℤ) :
    pack b n (fun i => v i + w i) = pack b n v + pack b n w := by
  induction n generalizing v w with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => v (i+1)) (fun i => w (i+1))]
    ring
theorem pack_mul (b c : ℤ) (n : ℕ) (v : ℕ → ℤ) :
    pack b n (fun i => c*v i) = c * pack b n v := by
  induction n generalizing v with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => v (i+1))]
    ring
theorem pack_sum {α : Type*} (b : ℤ) (n : ℕ) (s : Finset α) (f : α → ℕ → ℤ) :
    pack b n (fun i => ∑ a ∈ s, f a i) = ∑ a ∈ s, pack b n (f a) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun a i => f a (i+1)),mul_sum,sum_add_distrib]
theorem digit (b : ℤ) (hb : 0 < b) (n i : ℕ) (hi : i<n) (v : ℕ → ℤ)
    (bounds : ∀ j < n, 0 ≤ v j ∧ v j < b) :
    (pack b n v / b^i) % b = v i := by
  induction i generalizing n v with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [pack,pow_zero,Int.ediv_one,Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (bounds 0 (by omega)).1 (bounds 0 (by omega)).2
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have next : (pack b (n+1) v)/b = pack b n (fun j => v (j+1)) := by
        rw [pack,Int.add_mul_ediv_left _ _ hb.ne',Int.ediv_eq_zero_of_lt (bounds 0 (by omega)).1 (bounds 0 (by omega)).2,zero_add]
      rw [pow_succ',← Int.ediv_ediv_of_nonneg hb.le,next]
      exact ih n (by omega) (fun j => v (j+1)) (fun j hj => bounds (j+1) (by omega))
def code (b : ℤ) (n : ℕ) (f : ℕ → ℕ) (d : ℕ) :=
  pack b n (fun i => if d.Coprime (f i) then 1 else 0)
def packedRow (D e : ℕ) (w lookup : ℕ → ℤ) : ℤ :=
  ∑ m ∈ Icc 1 (D/e), w (m*e) * lookup (m*e)
def rawRow (D e : ℕ) (w : ℕ → ℤ) (f : ℕ) : ℤ :=
  ∑ m ∈ Icc 1 (D/e), if (m*e).Coprime f then w (m*e) else 0
theorem packedRow_eq (b : ℤ) (n D e : ℕ) (w : ℕ → ℤ) (f : ℕ → ℕ) (lookup : ℕ → ℤ)
    (h : ∀ m ∈ Icc 1 (D/e), lookup (m*e) = code b n f (m*e)) :
    packedRow D e w lookup = pack b n (fun i => rawRow D e w (f i)) := by
  unfold packedRow rawRow
  rw [pack_sum]
  apply sum_congr rfl
  intro m hm
  rw [h m hm,code,←pack_mul]
  congr 1
  funext i
  split_ifs <;> simp
def scan (term : ℕ → ℤ) : ℕ → ℕ → ℤ → ℤ
  | 0, _, z => z
  | len+1, first, z => scan term len (first+1) (z+term (first+1))
theorem scan_add (term : ℕ → ℤ) (a b first : ℕ) (z : ℤ) :
    scan term (a+b) first z = scan term b (first+a) (scan term a first z) := by
  induction a generalizing first z with
  | zero => simp [scan]
  | succ a ih =>
    rw [Nat.succ_add,scan,scan,ih]
    congr 1 <;> omega
theorem append_scan (term : ℕ → ℤ) (a b : ℕ) (z z' : ℤ)
    (h : scan term a 0 0 = z) (h' : scan term b a z = z') : scan term (a+b) 0 0 = z' := by
  simpa only [scan_add term a b, Nat.zero_add, h] using h'
theorem scan_eq (term : ℕ → ℤ) (len first : ℕ) (z : ℤ) :
    scan term len first z = z + ∑ i ∈ Icc (first+1) (first+len), term i := by
  induction len generalizing first z with
  | zero => simp [scan]
  | succ len ih =>
    rw [scan,ih,show first+(len+1) = (first+1)+len by omega,
      ←insert_Icc_add_one_left_eq_Icc (show first+1 ≤ first+1+len by omega),
      sum_insert (by simp)]
    ring
theorem packedRow_scan (D e : ℕ) (w lookup : ℕ → ℤ) :
    packedRow D e w lookup = scan (fun m => w (m*e)*lookup (m*e)) (D/e) 0 0 := by
  simp [scan_eq, packedRow]
theorem mass_le (D e : ℕ) (he : 0<e) (w : ℕ → ℤ) {C : ℤ} (hc : 0 ≤ C)
    (hw : ∀ d ≤ D, |w d| ≤ C) : ∑ m ∈ Icc 1 (D/e), |w (m*e)| ≤ D*C := by
  calc
    _ ≤ ∑ _m ∈ Icc 1 (D/e), C := sum_le_sum fun m hm =>
      hw (m*e) ((Nat.le_div_iff_mul_le he).mp (mem_Icc.mp hm).2)
    _ = (D/e:ℕ)*C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_le_self D e) hc
theorem classWeight_digit (b K : ℤ) (n D e : ℕ) (w : ℕ → ℤ) (f : ℕ → ℕ) (lookup : ℕ → ℤ)
    (he : 0<e) (hb : 2*K < b) (hmass : ∑ m ∈ Icc 1 (D/e), |w (m*e)| ≤ K)
    (h : ∀ m ∈ Icc 1 (D/e), lookup (m*e) = code b n f (m*e)) (i : ℕ) (hi : i<n) :
    classWeight D (f i) w e = moebius e *
      (((pack b n (fun _ => K) + packedRow D e w lookup) / b^i) % b - K) := by
  have zero : 0 ≤ K := (sum_nonneg (fun _ _ => abs_nonneg _)).trans hmass
  have bound (j : ℕ) : |rawRow D e w (f j)| ≤ K := by
    unfold rawRow
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans _ hmass
    apply sum_le_sum
    intro m _
    split_ifs <;> simp
  have bd (j : ℕ) (_hj : j<n) : 0 ≤ K+rawRow D e w (f j) ∧ K+rawRow D e w (f j)<b := by
    have := abs_le.mp (bound j)
    omega
  rw [packedRow_eq b n D e w f lookup h,←pack_add,digit b (by omega) n i hi _ bd]
  simp only [add_sub_cancel_left]
  rw [classWeight_multiples _ _ _ _ he, sum_filter,rawRow]
theorem code_gcd (b : ℤ) (n L : ℕ) (f : ℕ → ℕ) (d : ℕ) (h : ∀ i, f i ∣ L) :
    code b n f (d.gcd L) = code b n f d := by
  unfold code
  congr 1
  funext i
  have hg : (d.gcd L).gcd (f i) = d.gcd (f i) := by
    rw [Nat.gcd_assoc,Nat.gcd_eq_right (h i)]
  simp only [Nat.Coprime, hg]
end GoldbachPackedMasks
end

section
namespace GoldbachMiddle
open Finset ArithmeticFunction GoldbachCutoff
noncomputable def mainTerm (n : ℕ) : ℝ :=
  -(∑ d ∈ (Icc 1 (cutoff n)).filter (fun d => d.Coprime n),
    (moebius d : ℝ)*Real.log d/(Nat.totient d : ℝ))
end GoldbachMiddle
namespace GoldbachCardReduction
open GoldbachCutoff GoldbachMiddle
def FiniteCutoffs : Prop :=
  ∀ n : ℕ, 50000 < n → Even n → cutoff n < 10^7 → 1 < mainTerm n
end GoldbachCardReduction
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
namespace GoldbachIncrementalPacked
open Finset GoldbachPackedMasks
def optional (A : ℕ) (w : ℕ → ℤ) (d : ℕ) : ℤ :=
  if d ≤ A then w d else min 0 (w d)
def term (w lookup : ℕ → ℤ) (e m : ℕ) : ℤ := w (m*e) * lookup (m*e)
def full (w lookup : ℕ → ℤ) (A e : ℕ) : ℤ := scan (term w lookup e) (A/e) 0 0
theorem scan_congr_on (f g : ℕ → ℤ) (len first : ℕ) (z : ℤ)
    (h : ∀ m ∈ Icc (first+1) (first+len), f m = g m) :
    scan f len first z = scan g len first z := by
  rw [scan_eq,scan_eq]
  exact congrArg (z+·) (sum_congr rfl h)
theorem advance_full (w lookup : ℕ → ℤ) {A B : ℕ} (e : ℕ) (h : A ≤ B) :
    full w lookup B e = scan (term w lookup e) (B/e-A/e) (A/e) (full w lookup A e) := by
  have hdiv : A/e ≤ B/e := Nat.div_le_div_right h
  unfold full
  conv_lhs => rw [show B/e = A/e+(B/e-A/e) by omega,scan_add]
  simp
theorem advance_band (w lookup : ℕ → ℤ) {A B e : ℕ} (h : A ≤ B) (he : 0 < e) :
    full (optional A w) lookup B e = scan (term (fun d => min 0 (w d)) lookup e)
      (B/e-A/e) (A/e) (full w lookup A e) := by
  rw [advance_full _ _ e h]
  have prior : full (optional A w) lookup A e = full w lookup A e := by
    apply scan_congr_on
    intro m hm
    have hd : m*e ≤ A := (Nat.le_div_iff_mul_le he).mp (by simpa using (mem_Icc.mp hm).2)
    simp [term,optional,hd]
  rw [prior]
  apply scan_congr_on
  intro m hm
  have hm' := (mem_Icc.mp hm).1
  have hd : ¬ m*e ≤ A := fun hme => by have := (Nat.le_div_iff_mul_le he).mpr hme; omega
  simp [term,optional,hd]
theorem full_of_lt (w lookup : ℕ → ℤ) {A e : ℕ} (h : A < e) : full w lookup A e = 0 := by
  simp [full,Nat.div_eq_of_lt h,scan]
theorem prior_of_table (w lookup old : ℕ → ℤ) {A e : ℕ}
    (hold : e ≤ A → full w lookup A e = old e) :
    full w lookup A e = if e ≤ A then old e else 0 := by
  split_ifs with h
  · exact hold h
  · exact full_of_lt _ _ (by omega)
def advance (w lookup : ℕ → ℤ) (e : ℕ) : ℕ → ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, _, z => z
  | len+1, first, z =>
    let d := (first+1)*e
    let weight := w d
    let mask := lookup d
    advance w lookup e len (first+1) (z.1+weight*mask, z.2+min 0 weight*mask)
theorem advance_eq (w lookup : ℕ → ℤ) (e len first : ℕ) (z : ℤ × ℤ) :
    advance w lookup e len first z =
      (scan (term w lookup e) len first z.1,
       scan (term (fun d => min 0 (w d)) lookup e) len first z.2) := by
  induction len generalizing first z with
  | zero => simp [advance,scan]
  | succ len ih => rw [advance,ih,scan,scan]; rfl
theorem advance_spec (w lookup : ℕ → ℤ) {A B e : ℕ} (h : A ≤ B) (he : 0 < e)
    {old : ℤ} (prior : full w lookup A e = old) :
    advance w lookup e (B/e-A/e) (A/e) (old,old) =
      (full w lookup B e, full (optional A w) lookup B e) := by
  rw [advance_eq, advance_band _ _ h he, advance_full _ _ e h,prior]
end GoldbachIncrementalPacked
end

section
namespace GoldbachMaskCodes
open Finset ArithmeticFunction GoldbachClasses GoldbachPackedMasks
def radix : ℤ := 2^64
def offset : ℤ := 2^63-1
def mask (i : ℕ) : ℕ := (#[2, 6, 10, 14, 22, 26, 30, 42, 66, 70, 78, 110, 130, 154, 182, 210, 286, 330, 390, 462, 546, 770, 858, 910, 1430, 2002, 2310, 2730, 4290, 6006, 10010, 30030] : Array ℕ)[i]?.getD 2
theorem covers {f : ℕ} (hf : f ∈ smallMasks) : ∃ i : Fin 32, mask i = f := by
  have table : ∀ f ∈ smallMasks, ∃ i : Fin 32, mask i = f := by decide +kernel
  exact table f hf
namespace GoldbachBundlePrivate13
private theorem mask_divides (i : ℕ) : mask i ∣ 30030 := by
  by_cases h : i<32
  · have test : ∀ j : Fin 32, mask j ∣ 30030 := by decide +kernel
    exact test ⟨i,h⟩
  · have eq : mask i = 2 := by unfold mask; rw [Array.getElem?_eq_none (by simpa using Nat.le_of_not_gt h)]; rfl
    rw [eq]; decide
end GoldbachBundlePrivate13
open GoldbachBundlePrivate13
def admission (g : ℕ) : ℤ := match g with
  | 1 => 0x10000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001
  | 3 => 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000010000000000000001000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000100000000000000000000000000000001
  | 5 => 0x100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000010000000000000000000000000000000100000000000000010000000000000001000000000000000000000000000000010000000000000001
  | 7 => 0x10000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000000000000000000000100000000000000010000000000000001
  | 11 => 0x1000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000001000000000000000000000000000000010000000000000001000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000001
  | 13 => 0x100000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000100000000000000010000000000000001000000000000000000000000000000010000000000000001000000000000000100000000000000010000000000000001
  | 15 => 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001000000000000000000000000000000000000000000000001
  | 21 => 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000100000000000000000000000000000001
  | 33 => 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000100000000000000000000000000000001
  | 35 => 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000010000000000000001
  | 39 => 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000100000000000000000000000000000001
  | 55 => 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000001
  | 65 => 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000010000000000000001
  | 77 => 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000000000000000000000100000000000000010000000000000001
  | 91 => 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000010000000000000001
  | 105 => 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000001
  | 143 => 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000001000000000000000000000000000000000000000000000001000000000000000100000000000000010000000000000001
  | 165 => 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000001000000000000000000000000000000000000000000000001
  | 195 => 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000000000000000000001
  | 231 => 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000100000000000000000000000000000001
  | 273 => 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000000000000000000001
  | 385 => 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000001
  | 429 => 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000100000000000000000000000000000001
  | 455 => 0x100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000010000000000000001
  | 715 => 0x10000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000010000000000000001
  | 1001 => 0x1000000000000000000000000000000000000000000000000000000000000000100000000000000010000000000000001
  | 1155 => 0x100000000000000000000000000000000000000000000000000000000000000000000000000000001
  | 1365 => 0x10000000000000000000000000000000000000000000000000000000000000001
  | 2145 => 0x1000000000000000000000000000000000000000000000001
  | 3003 => 0x100000000000000000000000000000001
  | 5005 => 0x10000000000000001
  | 15015 => 0x1
  | _ => 0
def lookup (d : ℕ) := admission (d.gcd 30030)
theorem lookup_spec (d : ℕ) : lookup d = code radix 32 mask d := by
  have table : ∀ g ∈ (30030:ℕ).divisors, admission g = code radix 32 mask g := by decide +kernel
  exact (table _ (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,by decide⟩)).trans
    (code_gcd radix 32 30030 mask d mask_divides)
def decode (z : ℤ) (i : ℕ) := ((pack radix 32 (fun _ => offset) + z) / radix^i) % radix - offset
theorem decode_spec {D e : ℕ} (w : ℕ → ℤ) (he : 0<e)
    (hmass : ∑ m ∈ Icc 1 (D/e), |w (m*e)| ≤ offset)
    {z : ℤ} (hz : scan (fun m => w (m*e)*lookup (m*e)) (D/e) 0 0 = z) (i : Fin 32) :
    classWeight D (mask i) w e = moebius e * decode z i := by
  rw [←hz,←packedRow_scan]
  exact classWeight_digit radix offset 32 D e w mask lookup he (by decide) hmass
    (fun m _ => lookup_spec (m*e)) i i.isLt
end GoldbachMaskCodes
end

section
namespace GoldbachFiniteRows
open Finset GoldbachLossBudget GoldbachClasses GoldbachCutoff GoldbachCardReduction
def nBound (B : ℕ) : ℕ :=
  Nat.nthRoot 3 ((B+1)^2 - 1) * (B+1)^2
theorem lt_nBound {n B : ℕ} (hn : 0 < n) (h : cutoff n ≤ B) : n < nBound B := by
  let q := Nat.sqrt (Nat.sqrt n)
  have hq : 0 < q := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr hn)
  have qfour : q^4 ≤ n := calc
    q^4 = (q^2)^2 := by ring
    _ ≤ (Nat.sqrt n)^2 := Nat.pow_le_pow_left (Nat.sqrt_le' _) _
    _ ≤ n := Nat.sqrt_le' _
  have bound : n < (B+1)^2 * q := by
    apply (Nat.div_lt_iff_lt_mul hq).mp
    exact (Nat.lt_succ_sqrt' _).trans_le
      (Nat.pow_le_pow_left (show cutoff n + 1 ≤ B+1 by omega) 2)
  have hcube : q^3 < (B+1)^2 := by
    have h : q^3 * q < (B+1)^2 * q := by
      rw [← pow_succ]
      exact qfour.trans_lt bound
    exact Nat.lt_of_mul_lt_mul_right h
  have root : q ≤ Nat.nthRoot 3 ((B+1)^2 - 1) :=
    (Nat.le_nthRoot_iff (by decide)).mpr (by omega)
  exact bound.trans_le (by simpa [nBound,mul_comm] using Nat.mul_le_mul_left ((B+1)^2) root)
def firstPrimes (L : ℕ) : Finset ℕ := (Icc 17 L).filter Nat.Prime
namespace GoldbachBundlePrivate14
private theorem product_le {T : Finset ℕ} {L : ℕ} (hL : 1 ≤ L)
    (hT : ∀ p ∈ T, 17 ≤ p ∧ p.Prime) (hcard : (firstPrimes L).card ≤ T.card) :
    (firstPrimes L).prod id ≤ T.prod id := by
  let P := firstPrimes L
  have Pcard : (P \ T).card ≤ (T \ P).card := card_sdiff_le_card_sdiff_iff.mpr hcard
  have lo : (P \ T).prod id ≤ L^(P \ T).card := by
    simpa using (Finset.prod_le_prod' (s := P \ T) (f := id) (g := fun _ => L)
      (fun p hp => (mem_Icc.mp (mem_filter.mp (mem_sdiff.mp hp).1).1).2))
  have hi : L^(T \ P).card ≤ (T \ P).prod id := by
    apply le_trans (le_of_eq (Finset.prod_const (s := T \ P) (b := L)).symm)
    apply Finset.prod_le_prod'
    intro p hp
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hp
    by_contra! h
    exact hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨(hT p ht).1,h.le⟩, (hT p ht).2⟩)
  have cmp := (lo.trans (Nat.pow_le_pow_right hL Pcard)).trans hi
  have pdec : (P \ T).prod id * (P ∩ T).prod id = P.prod id := by
    have eq : P \ (P ∩ T) = P \ T := by ext p; simp
    simpa only [eq] using
      (Finset.prod_sdiff (f := id) (inter_subset_left : P ∩ T ⊆ P))
  have tdec : (T \ P).prod id * (P ∩ T).prod id = T.prod id := by
    have eq : T \ (P ∩ T) = T \ P := by ext p; simp
    simpa only [eq] using
      (Finset.prod_sdiff (f := id) (inter_subset_right : P ∩ T ⊆ T))
  exact pdec.symm.le.trans ((Nat.mul_le_mul_right _ cmp).trans tdec.le)
end GoldbachBundlePrivate14
open GoldbachBundlePrivate14
namespace GoldbachBundlePrivate14
private theorem primeMask_product_dvd {n : ℕ} :
    (n.gcd 30030) * (n.primeFactors.filter (17 ≤ ·)).prod id ∣ n := by
  apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (Nat.gcd_dvd_left ..)
    (dvd_trans (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)) (Nat.prod_primeFactors_dvd n))
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  obtain ⟨hf,hl⟩ := mem_filter.mp hp
  have pp := (Nat.mem_primeFactors.mp hf).1
  apply Nat.Coprime.symm
  apply pp.coprime_iff_not_dvd.mpr
  intro hd
  have hm : p ∈ (30030:ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pp, dvd_trans hd (Nat.gcd_dvd_right ..),by decide⟩
  have hs : ∀ p ∈ (30030:ℕ).primeFactors, p < 17 := by decide +kernel
  exact (not_lt_of_ge hl) (hs p hm)
end GoldbachBundlePrivate14
theorem cardinalBudget {n B L : ℕ} (hn : 0 < n) (h : cutoff n ≤ B) (hL : 1 ≤ L)
    (bound : nBound B ≤ (n.gcd 30030) * (firstPrimes L).prod id) :
    (n.primeFactors.filter (17 ≤ ·)).card ≤ (firstPrimes L).card - 1 := by
  by_contra! hmany
  have pc : (firstPrimes L).card ≤ (n.primeFactors.filter (17 ≤ ·)).card := by omega
  have cmp := product_le hL (T := n.primeFactors.filter (17 ≤ ·)) (fun p hp =>
    ⟨(mem_filter.mp hp).2,(Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1⟩) pc
  have := Nat.mul_le_mul_left (n.gcd 30030) cmp
  have := Nat.le_of_dvd hn (primeMask_product_dvd (n := n))
  exact (not_lt_of_ge (by omega)) (lt_nBound hn h)
structure Row where
  lo : ℕ
  hi : ℕ
  mask : ℕ
  primeLimit : ℕ
  bits : ℕ
  scale : ℕ
  thresholds : List ℕ
deriving DecidableEq
def Row.budget (r : Row) : ℕ := (firstPrimes r.primeLimit).card - 1
def Row.threshold (r : Row) (j : ℕ) : ℤ := (r.thresholds[j]?.getD 0 : ℕ)
def Row.test (r : Row) : Bool :=
  let w := integerWeight r.bits r.scale r.lo
  decide (0 < r.bits ∧ 0 < r.scale ∧ 1 ≤ r.primeLimit ∧
    nBound r.hi ≤ r.mask * (firstPrimes r.primeLimit).prod id ∧
    (r.scale : ℤ) + 1 + cost r.hi r.mask r.budget w r.threshold ≤ classWeight r.hi r.mask w 1)
theorem Row.sound (r : Row) (ok : r.test = true) {n : ℕ} (hn : 50000 < n)
    (hf : n.gcd 30030 = r.mask) (hl : r.lo ≤ cutoff n) (hh : cutoff n ≤ r.hi) :
    1 < GoldbachMiddle.mainTerm n := by
  obtain ⟨bits,scale,limit,bound,row⟩ := of_decide_eq_true (show decide _ = true from ok)
  have hn0 : 0 < n := by omega
  have hpos := min_cutoff hn
  apply certifyDyadicBand n r.lo r.hi _ r.budget r.bits r.scale r.threshold hn0.ne'
    (by omega) hl hh scale bits (fun _ _ => by simp [Row.threshold])
  · apply cardinalBudget hn0 hh limit
    rwa [hf]
  · rwa [hf]
theorem finiteCutoffs_of_rows (rows : List Row) (verified : rows.all Row.test = true)
    (cover : ∀ D ∈ Ico 57 (10^7), ∀ f ∈ smallMasks,
      ∃ r ∈ rows, f = r.mask ∧ r.lo ≤ D ∧ D ≤ r.hi) : FiniteCutoffs := by
  intro n hn he hD
  obtain ⟨r,hr,hf,ha,hb⟩ := cover (cutoff n) (mem_Ico.mpr ⟨min_cutoff hn,hD⟩) _ (mask_mem n he)
  exact r.sound (List.all_eq_true.mp verified r hr) hn hf ha hb
def nextCutoff (f : ℕ) : List Row → ℕ → ℕ
  | [], start => start
  | r :: rows, start =>
    nextCutoff f rows (if f = r.mask ∧ r.lo ≤ start then max start (r.hi+1) else start)
theorem nextCutoff_covers (f : ℕ) (rows : List Row) {start D : ℕ}
    (hs : start ≤ D) (he : D < nextCutoff f rows start) :
    ∃ r ∈ rows, f = r.mask ∧ r.lo ≤ D ∧ D ≤ r.hi := by
  induction rows generalizing start with
  | nil => simp [nextCutoff,not_lt_of_ge hs] at he
  | cons r rows ih =>
    simp only [nextCutoff] at he
    split_ifs at he with h
    · by_cases hd : D ≤ r.hi
      · exact ⟨r,List.mem_cons_self,h.1,h.2.trans hs,hd⟩
      · obtain ⟨r',hr',hf,ha,hb⟩ := ih (start := max start (r.hi+1)) (by omega) he
        exact ⟨r',List.mem_cons_of_mem _ hr',hf,ha,hb⟩
    · obtain ⟨r',hr',hf,ha,hb⟩ := ih hs he
      exact ⟨r',List.mem_cons_of_mem _ hr',hf,ha,hb⟩
def coverTest (rows : List Row) : Bool :=
  decide (∀ f ∈ smallMasks, 10^7 ≤ nextCutoff f rows 57)
theorem finiteCutoffs_of_tests (rows : List Row) (verified : rows.all Row.test = true)
    (covered : coverTest rows = true) : FiniteCutoffs := by
  apply finiteCutoffs_of_rows rows verified
  intro D hD f hf
  have reach : ∀ f ∈ smallMasks, 10^7 ≤ nextCutoff f rows 57 := of_decide_eq_true covered
  exact nextCutoff_covers f rows (mem_Ico.mp hD).1 ((mem_Ico.mp hD).2.trans_le (reach f hf))
theorem first_row : (Row.mk 57 57 2 29 256 1000000 [0,100256]).test = true := by
  set_option maxRecDepth 20000 in
  set_option maxHeartbeats 10000000 in
  decide +kernel
end GoldbachFiniteRows
end

section
namespace GoldbachWeightSieve
open ArithmeticFunction GoldbachMoebiusSieve GoldbachLossBudget
def fromFactor (p q : ℕ) (a : ℤ × ℕ) : ℤ × ℕ :=
  if q%p = 0 then (0,p*a.2) else (-a.1,(p-1)*a.2)
namespace GoldbachBundlePrivate15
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
end GoldbachBundlePrivate15
open GoldbachBundlePrivate15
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
namespace GoldbachBundlePrivate15
private theorem build_size (factors : Array ℕ) (k : ℕ) : (build factors k).size = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [build,ih]
end GoldbachBundlePrivate15
namespace GoldbachBundlePrivate15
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
end GoldbachBundlePrivate15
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
namespace GoldbachLaneGuard
open GoldbachPackedMasks GoldbachMaskCodes
def markers : ℕ := 0x80000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000
def midpoint : ℤ := 2^63
def full (z : ℤ) := (z.toNat &&& markers) == markers
namespace GoldbachBundlePrivate16
private theorem marker : ∀ i : Fin 32, markers.testBit (63+64*(i:ℕ)) = true := by decide +kernel
end GoldbachBundlePrivate16
open GoldbachBundlePrivate16
namespace GoldbachBundlePrivate16
private theorem high_digit (x : ℕ) (h : x &&& markers = markers) (i : Fin 32) :
    2^63 ≤ x / 2^(64*(i:ℕ)) % 2^64 := by
  have hit := congrArg (fun u : ℕ => u.testBit (63+64*(i:ℕ))) h
  change (x &&& markers).testBit _ = markers.testBit _ at hit
  rw [Nat.testBit_and,marker,Bool.and_true] at hit
  have b : (x / 2^(64*(i:ℕ)) % 2^64).testBit 63 = true := by
    rw [Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,hit]
    rfl
  by_contra! bad
  rw [Nat.testBit_lt_two_pow bad] at b
  contradiction
end GoldbachBundlePrivate16
namespace GoldbachBundlePrivate16
private theorem pack_nonnegative (v : ℕ → ℤ) (n : ℕ) (h : ∀ j<n, 0 ≤ v j) :
    0 ≤ pack radix n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [pack]
    exact add_nonneg (h 0 (by omega)) (mul_nonneg (by decide) (ih _ (fun j hj => h _ (by omega))))
end GoldbachBundlePrivate16
theorem nonnegative (v : ℕ → ℤ)
    (small : ∀ j<32, -midpoint ≤ v j ∧ v j < midpoint)
    (checked : full (pack radix 32 (fun j => midpoint+v j)) = true) (i : Fin 32) : 0 ≤ v i := by
  let z := pack radix 32 (fun j => midpoint+v j)
  have bounds (j : ℕ) (h : j<32) : 0 ≤ midpoint+v j ∧ midpoint+v j < radix := by
    have hv := small j h
    have eq : radix=2*midpoint := by decide
    omega
  have nz : 0 ≤ z := pack_nonnegative _ _ (fun j hj => (bounds j hj).1)
  have chk : z.toNat &&& markers = markers := eq_of_beq (by exact checked)
  have d := high_digit z.toNat chk i
  have d' : (2:ℤ)^63 ≤ (z / (2:ℤ)^(64*(i:ℕ))) % (2:ℤ)^64 := by
    have e := Int.ofNat_le.mpr d
    simpa only [Int.natCast_emod,Int.natCast_ediv,Nat.cast_pow,Nat.cast_ofNat,Int.toNat_of_nonneg nz] using e
  change midpoint ≤ (z / (2:ℤ)^(64*(i:ℕ))) % radix at d'
  rw [pow_mul] at d'
  change midpoint ≤ (z / radix^(i:ℕ)) % radix at d'
  rw [show (z / radix^(i:ℕ)) % radix = midpoint+v i from
    digit radix (by decide) 32 i i.isLt _ bounds] at d'
  omega
theorem no_charge (v t : ℕ → ℤ) (s z T : ℤ) (sign : |s| ≤ 1)
    (hv : ∀ j<32, |v j| ≤ 2^61) (ht : ∀ j<32, 0 ≤ t j ∧ t j ≤ 2^61)
    (hz : z = pack radix 32 v) (hT : T = pack radix 32 t)
    (h : full (pack radix 32 (fun _ => midpoint) + s*z + T) = true) (i : Fin 32) :
    -(s*v i) ≤ t i := by
  have scaled (j : ℕ) (hj : j<32) : |s*v j| ≤ 2^61 := by
    rw [abs_mul]
    simpa using mul_le_mul sign (hv j hj) (abs_nonneg _) (by decide : (0:ℤ)≤1)
  have bounded (j : ℕ) (hj : j<32) :
      -midpoint ≤ s*v j+t j ∧ s*v j+t j < midpoint := by
    have a := abs_le.mp (scaled j hj)
    have b := ht j hj
    unfold midpoint
    omega
  have checked : full (pack radix 32 (fun j => midpoint+(s*v j+t j))) = true := by
    rw [pack_add radix 32 (fun _ => midpoint) (fun j => s*v j+t j),pack_add,pack_mul]
    simpa only [hz,hT,add_assoc] using h
  have v0 := nonnegative _ bounded checked i
  omega
open Finset ArithmeticFunction GoldbachClasses
theorem row_no_charge {D e : ℕ} (he : 0<e) (w : ℕ→ℤ) (z T : ℤ) (t : ℕ→ℤ)
    (hm : ∑ m ∈ Icc 1 (D/e), |w (m*e)| ≤ 2^61)
    (hz : scan (fun m => w (m*e)*lookup (m*e)) (D/e) 0 0 = z)
    (ht : ∀ j<32, 0≤t j ∧ t j≤2^61) (hT : T = pack radix 32 t)
    (check : full (pack radix 32 (fun _ => midpoint)+moebius e*z+T)=true) (i : Fin 32) :
    -classWeight D (mask i) w e ≤ t i := by
  let v := fun j => rawRow D e w (mask j)
  have eq : z = pack radix 32 v :=
    hz.symm.trans ((packedRow_scan D e w lookup).symm.trans
      (packedRow_eq _ _ D e w mask lookup (fun m _ => lookup_spec (m*e))))
  have bound (j : ℕ) (_hj : j<32) : |v j| ≤ 2^61 := by
    unfold v rawRow
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans _ hm
    apply sum_le_sum
    intro m _
    split_ifs <;> simp
  have valid := no_charge v t (moebius e) z T abs_moebius_le_one bound ht eq hT check i
  rw [classWeight_multiples _ _ _ _ he,sum_filter]
  exact valid
end GoldbachLaneGuard
end

section
namespace GoldbachOddRows
open GoldbachPackedMasks GoldbachMaskCodes GoldbachIncrementalPacked
theorem lookup_mul {e : ℕ} (he : e.Coprime 30030) (m : ℕ) :
    lookup (m*e)=lookup m :=
  congrArg admission (Nat.Coprime.gcd_mul_right_cancel m he)
theorem lookup_even (m : ℕ) : lookup (2*m)=0 := by
  have hd : 2 ∣ (2*m).gcd 30030 := Nat.dvd_gcd (dvd_mul_right 2 m) (by decide)
  unfold lookup admission
  split <;> omega
namespace GoldbachBundlePrivate17
private theorem scan_last (f : ℕ→ℤ) (n : ℕ) :
    scan f (n+1) 0 0 = scan f n 0 0 + f (n+1) := by
  rw [scan_add f n 1]; simp [scan]
end GoldbachBundlePrivate17
open GoldbachBundlePrivate17
namespace GoldbachBundlePrivate17
private theorem even_scan (f : ℕ→ℤ) (h : ∀k, f (2*k)=0) (k : ℕ) :
    scan f (2*k) 0 0 = scan (fun j => f (2*j-1)) k 0 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,scan_last,scan_last,ih,
      show 2*k+1+1=2*(k+1) by omega,h,add_zero,scan_last]
    congr 2
end GoldbachBundlePrivate17
theorem odd_multiples (w : ℕ→ℤ) {e : ℕ} (he : e.Coprime 30030) (n : ℕ) :
    scan (fun m => w (m*e)*lookup (m*e)) n 0 0 =
    scan (fun j => let m:=2*j-1; w (m*e)*lookup m) ((n+1)/2) 0 0 := by
  simp only [lookup_mul he]
  let f := fun m => w (m*e)*lookup m
  have hz (k : ℕ) : f (2*k)=0 := by simp [f,lookup_even]
  change scan f n 0 0 = scan (fun j => f (2*j-1)) ((n+1)/2) 0 0
  let k := (n+1)/2
  rcases (show n=2*k ∨ n+1=2*k by dsimp [k];omega) with hv|hv
  · change scan f n 0 0 = scan (fun j => f (2*j-1)) k 0 0
    rw [hv,even_scan f hz]
  · have eq := even_scan f hz k
    rw [←hv,scan_last,hv,hz,add_zero] at eq
    exact eq
namespace GoldbachBundlePrivate17
private theorem scan_interval (f : ℕ→ℤ) (len start : ℕ) (z : ℤ) :
    scan f len start z = z + scan f (start+len) 0 0 - scan f start 0 0 := by
  have eq := scan_add f start len 0 0
  simp only [Nat.zero_add] at eq
  rw [scan_eq f len start] at eq
  rw [scan_eq f len start z]
  omega
end GoldbachBundlePrivate17
theorem odd_interval (w : ℕ→ℤ) {e : ℕ} (he : e.Coprime 30030) (start len : ℕ) (z : ℤ) :
    scan (fun m => w (m*e)*lookup (m*e)) len start z =
    scan (fun j => let m:=2*j-1; w (m*e)*lookup m)
      ((start+len+1)/2-(start+1)/2) ((start+1)/2) z := by
  rw [scan_interval,odd_multiples _ he,odd_multiples _ he]
  conv_rhs => rw [scan_interval]
  rw [show (start+1)/2+((start+len+1)/2-(start+1)/2)=(start+len+1)/2 by omega]
theorem large_row (w : ℕ→ℤ) {B e : ℕ} (ep : 0<e) (he : e.Coprime 30030)
    (hlo : e≤B) (hhi : B<3*e) :
    scan (fun m => w (m*e)*lookup (m*e)) (B/e) 0 0 = w e*lookup 1 := by
  have lo : 1≤B/e := Nat.div_pos hlo ep
  have hi : B/e<3 := (Nat.div_lt_iff_lt_mul ep).mpr hhi
  rw [odd_multiples _ he,show (B/e+1)/2=1 by omega]
  simp [scan]
end GoldbachOddRows
end

section
namespace GoldbachMaskBand
open Finset ArithmeticFunction GoldbachPackedMasks GoldbachMaskCodes
open GoldbachLossBudget GoldbachClasses GoldbachFiniteRows GoldbachCutoff
theorem band_even {A B k L bits scale : ℕ} (w : ℕ → ℤ) (z : ℕ → ℤ)
    (degree : ℕ → Finset ℕ) (t : Fin 32 → ℕ → ℤ)
    (hB : 1 ≤ B) (hL : 1 ≤ L) (hs : 0 < scale) (hb : 0 < bits)
    (budget : nBound B ≤ 2*(firstPrimes L).prod id) (card : (firstPrimes L).card-1 = k)
    (hw : ∀ d ≤ B, w d = integerWeight bits scale A d)
    (hmass : ∀ e, 0<e → ∑ m ∈ Icc 1 (B/e), |w (m*e)| ≤ offset)
    (group : ∀ j ≤ k, degree j = (classes B).filter (fun e => e.primeFactors.card = j))
    (htt : ∀ i j, 0 ≤ t i j)
    (checked : ∀ e, e=1 ∨ e∈classes B →
      scan (fun m => w (m*e)*lookup (m*e)) (B/e) 0 0 = z e)
    (numerics : ∀ i : Fin 32, (scale:ℤ)+1+
      ∑ j ∈ range (k+1), ((Nat.choose k j:ℤ)*t i j +
        ∑ e ∈ degree j, max 0 (-moebius e * decode (z e) i - t i j)) ≤ decode (z 1) i)
    (n : ℕ) (hn : 50000 < n) (he : Even n) (hl : A ≤ cutoff n) (hh : cutoff n ≤ B) :
    1 < GoldbachMiddle.mainTerm n := by
  obtain ⟨i, hi⟩ := covers (mask_mem n he)
  have divisor : 2≤n.gcd 30030 := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right n (by decide))
    (Nat.dvd_gcd he.two_dvd (by decide))
  have hc := cardinalBudget (n := n) (by omega) hh hL
    (budget.trans (Nat.mul_le_mul_right _ divisor))
  rw [card] at hc
  apply certifyNaturalBand n A B _ k w (t i) scale (by omega) hB hl hh hs
    (fun j _ => htt i j) hc
  · intro d hd
    rw [hw d (mem_Icc.mp hd).2]
    exact integerWeight_le _ _ _ _ hb (mem_Icc.mp hd).1
  · have eq (e : ℕ) (hpos : 0<e) (hel : e=1 ∨ e∈classes B) :
        classWeight B (mask i) w e = moebius e*decode (z e) i :=
      decode_spec w hpos (hmass e hpos) (checked e hel) i
    rw [←hi, eq 1 (by decide) (Or.inl rfl), moebius_apply_one, one_mul]
    apply le_trans _ (numerics i)
    apply add_le_add_right
    unfold cost
    apply sum_le_sum
    intro j hj
    rw [←group j (by have := mem_range.mp hj; omega)]
    apply add_le_add_right
    apply sum_le_sum
    intro e hE
    have hj' : j ≤ k := by have := mem_range.mp hj; omega
    have hel := (mem_filter.mp ((group j hj') ▸ hE)).1
    have pos := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hel).1).1).1
    rw [eq e (by omega) (Or.inr hel), neg_mul]
theorem band {A B k L bits scale : ℕ} (w : ℕ → ℤ) (z : ℕ → ℤ)
    (degree : ℕ → Finset ℕ) (t : Fin 32 → ℕ → ℤ)
    (hB : 1 ≤ B) (hL : 1 ≤ L) (hs : 0 < scale) (hb : 0 < bits)
    (budget : nBound B ≤ (firstPrimes L).prod id) (card : (firstPrimes L).card-1 = k)
    (hw : ∀ d ≤ B, w d = integerWeight bits scale A d)
    (hmass : ∀ e, 0<e → ∑ m ∈ Icc 1 (B/e), |w (m*e)| ≤ offset)
    (group : ∀ j ≤ k, degree j = (classes B).filter (fun e => e.primeFactors.card = j))
    (htt : ∀ i j, 0 ≤ t i j)
    (checked : ∀ e, e=1 ∨ e∈classes B →
      scan (fun m => w (m*e)*lookup (m*e)) (B/e) 0 0 = z e)
    (numerics : ∀ i : Fin 32, (scale:ℤ)+1+
      ∑ j ∈ range (k+1), ((Nat.choose k j:ℤ)*t i j +
        ∑ e ∈ degree j, max 0 (-moebius e * decode (z e) i - t i j)) ≤ decode (z 1) i)
    (n : ℕ) (hn : 50000 < n) (he : Even n) (hl : A ≤ cutoff n) (hh : cutoff n ≤ B) :
    1 < GoldbachMiddle.mainTerm n := by
  exact band_even w z degree t hB hL hs hb (budget.trans (by omega)) card hw hmass group htt
    checked numerics n hn he hl hh
def loss (kind : ℕ → ℕ) (value : ℕ → ℤ) (threshold : ℕ → ℤ) (e : ℕ) :=
  if kind e=0 then 0 else max 0 (-value e-threshold (kind e-1))
theorem loss_total {B k : ℕ} (kind : ℕ → ℕ) (value threshold : ℕ → ℤ)
    (hk : ∀ e ∈ classes B, kind e = e.primeFactors.card+1) :
    (∑ j ∈ range (k+1), ((Nat.choose k j:ℤ)*threshold j +
      ∑ e ∈ (classes B).filter (fun e => e.primeFactors.card = j), max 0 (-value e-threshold j))) ≤
    (∑ j ∈ range (k+1), (Nat.choose k j:ℤ)*threshold j) + scan (loss kind value threshold) B 0 0 := by
  rw [sum_add_distrib,scan_eq]
  simp only [zero_add]
  apply add_le_add_right
  simp only [sum_filter]
  rw [sum_comm]
  have nonneg (e : ℕ) : 0 ≤ loss kind value threshold e := by
    unfold loss; split <;> first | rfl | exact le_max_left _ _
  calc
    _ ≤ ∑ e ∈ classes B, loss kind value threshold e := by
      apply sum_le_sum
      intro e he
      rw [sum_ite_eq]
      split
      · simp [loss,hk e he]
      · exact nonneg e
    _ ≤ ∑ e ∈ Icc 1 B, loss kind value threshold e := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => nonneg e)
      intro e he
      have h := mem_Icc.mp (mem_filter.mp (mem_filter.mp he).1).1
      exact mem_Icc.mpr ⟨by omega,h.2⟩
theorem band_of_scans {A B k L bits scale : ℕ} (w z v : ℕ → ℤ) (kind : ℕ → ℕ)
    (t : Fin 32 → ℕ → ℤ)
    (hB : 1 ≤ B) (hL : 1 ≤ L) (hs : 0 < scale) (hb : 0 < bits)
    (budget : nBound B ≤ (firstPrimes L).prod id) (card : (firstPrimes L).card-1 = k)
    (hw : ∀ d ≤ B, w d = integerWeight bits scale A d)
    (hmass : ∀ e, 0<e → ∑ m ∈ Icc 1 (B/e), |w (m*e)| ≤ offset)
    (hk : ∀ e ∈ classes B, kind e = e.primeFactors.card+1)
    (hv : ∀ e ∈ classes B, v e = moebius e)
    (htt : ∀ i j, 0 ≤ t i j)
    (checked : ∀ e, e=1 ∨ e∈classes B →
      scan (fun m => w (m*e)*lookup (m*e)) (B/e) 0 0 = z e)
    (numerics : ∀ i : Fin 32, (scale:ℤ)+1+
      ((∑ j ∈ range (k+1), (Nat.choose k j:ℤ)*t i j) +
        scan (loss kind (fun e => v e*decode (z e) i) (t i)) B 0 0) ≤ decode (z 1) i)
    (n : ℕ) (hn : 50000 < n) (he : Even n) (hl : A ≤ cutoff n) (hh : cutoff n ≤ B) :
    1 < GoldbachMiddle.mainTerm n := by
  apply band w z (fun j => (classes B).filter (fun e => e.primeFactors.card=j)) t
    hB hL hs hb budget card hw hmass (fun _ _ => rfl) htt checked _ n hn he hl hh
  intro i
  apply le_trans _ (numerics i)
  apply add_le_add_right
  apply le_trans _ (loss_total kind (fun e => v e*decode (z e) i) (t i) hk)
  apply sum_le_sum
  intro j _
  apply add_le_add_right
  apply sum_le_sum
  intro e he'
  rw [hv e (mem_filter.mp he').1,neg_mul]
end GoldbachMaskBand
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
namespace GoldbachBundlePrivate19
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
end GoldbachBundlePrivate19
open GoldbachBundlePrivate19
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
namespace GoldbachBundlePrivate19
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
end GoldbachBundlePrivate19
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
namespace GoldbachOddAdvance
open GoldbachPackedMasks GoldbachMaskCodes GoldbachIncrementalPacked
def count (B e : ℕ) := (B/e+1)/2
def step (w : ℕ → ℤ) (e : ℕ) : ℕ → ℕ → ℤ × ℤ → ℤ × ℤ
  | 0, _, z => z
  | len+1, first, z =>
    let m := 2*(first+1)-1
    let weight := w (m*e)
    let mask := lookup m
    step w e len (first+1) (z.1+weight*mask, z.2+min 0 weight*mask)
theorem step_eq (w : ℕ→ℤ) (e len first : ℕ) (z : ℤ×ℤ) :
    step w e len first z =
      (scan (fun j => let m:=2*j-1; w (m*e)*lookup m) len first z.1,
       scan (fun j => let m:=2*j-1; min 0 (w (m*e))*lookup m) len first z.2) := by
  induction len generalizing first z with
  | zero => simp [step,scan]
  | succ len ih => rw [step,ih,scan,scan]
theorem step_add (w : ℕ→ℤ) (e a b first : ℕ) (z : ℤ×ℤ) :
    step w e (a+b) first z = step w e b (first+a) (step w e a first z) := by
  rw [step_eq,step_eq,step_eq,scan_add,scan_add]
theorem append_scan_at (f : ℕ→ℤ) (origin a b : ℕ) (z result : ℤ)
    (first : scan f a origin 0=z) (next : scan f b (origin+a) z=result) :
    scan f (a+b) origin 0=result := by rw [scan_add,first,next]
theorem append_step (w : ℕ→ℤ) (e first a b : ℕ) (seed z result : ℤ×ℤ)
    (left : step w e a first seed=z) (right : step w e b (first+a) z=result) :
    step w e (a+b) first seed=result := by
  rw [step_add,left,right]
theorem step_spec (w : ℕ→ℤ) {A B e : ℕ} (hAB : A≤B) (ep : 0<e) (cop : e.Coprime 30030)
    {old : ℤ} (prior : full w lookup A e=old) :
    step w e (count B e-count A e) (count A e) (old,old) =
      (full w lookup B e,full (optional A w) lookup B e) := by
  have both := advance_spec w lookup hAB ep prior
  rw [advance_eq] at both
  unfold term at both
  rw [GoldbachOddRows.odd_interval w cop,GoldbachOddRows.odd_interval (fun d => min 0 (w d)) cop] at both
  have div_le : A/e ≤ B/e := Nat.div_le_div_right hAB
  rw [show A/e+(B/e-A/e)=B/e by omega] at both
  rw [step_eq]
  exact both
theorem recover (w : ℕ→ℤ) {A B e : ℕ} (hAB : A≤B) (ep : 0<e) (cop : e.Coprime 30030) :
    full w lookup B e = full (optional A w) lookup B e +
      scan (fun j => let m:=2*j-1; max 0 (w (m*e))*lookup m) (count B e-count A e) (count A e) 0 := by
  rw [advance_full w lookup e hAB,advance_band w lookup hAB ep]
  unfold term
  rw [GoldbachOddRows.odd_interval w cop,GoldbachOddRows.odd_interval (fun d => min 0 (w d)) cop]
  have div_le : A/e ≤ B/e := Nat.div_le_div_right hAB
  rw [show A/e+(B/e-A/e)=B/e by omega]
  unfold count
  rw [scan_eq,scan_eq,scan_eq,zero_add,add_assoc,←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  rw [←add_mul,min_add_max,zero_add]
end GoldbachOddAdvance
end

section
namespace GoldbachSparseMasks
open Finset ArithmeticFunction GoldbachClasses GoldbachMaskCodes GoldbachLossBudget
open GoldbachPackedMasks GoldbachMaskBand GoldbachFiniteRows GoldbachCutoff
theorem support_bound (C S : Finset ℕ) (k : ℕ) (degree : ℕ→ℕ) (charge : ℕ→ℕ→ℤ)
    (hp : ∀ e, 0 ≤ charge e (degree e))
    (off : ∀ e∈C, e∉S → charge e (degree e)=0) :
    (∑ j ∈ range (k+1), ∑ e ∈ C.filter (fun e => degree e=j), charge e j)
      ≤ ∑ e ∈ S, charge e (degree e) := by
  simp only [sum_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ e ∈ C, if e∈S then charge e (degree e) else 0 := by
      apply sum_le_sum
      intro e he
      rw [sum_ite_eq]
      by_cases s : e∈S
      · rw [if_pos s]; split <;> first | rfl | exact hp e
      · rw [if_neg s,off e he s]; simp
    _ = ∑ e ∈ C.filter (·∈S), charge e (degree e) := by rw [sum_filter]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun e h => (mem_filter.mp h).2) (fun e _ _ => hp e)
theorem band_even {A B k L bits scale : ℕ} (w z : ℕ→ℤ) (S : Finset ℕ) (t : Fin 32→ℕ→ℤ)
    (hB : 1 ≤ B) (hL : 1 ≤ L) (hs : 0 < scale) (hb : 0 < bits)
    (budget : nBound B ≤ 2*(firstPrimes L).prod id) (card : (firstPrimes L).card-1=k)
    (hw : ∀ d ≤ B, w d = integerWeight bits scale A d)
    (hmass : ∀ e, 0<e → ∑ m ∈ Icc 1 (B/e), |w (m*e)| ≤ offset)
    (ht : ∀ i j, 0≤t i j)
    (checked : ∀ e, e=1 ∨ e∈classes B →
      scan (fun m => w (m*e)*lookup (m*e)) (B/e) 0 0=z e)
    (off : ∀ e∈classes B, e∉S → ∀ i : Fin 32, -classWeight B (mask i) w e ≤ t i e.primeFactors.card)
    (scores : ∀ i : Fin 32, (scale:ℤ)+1 +
      ((∑ j ∈ range (k+1), (Nat.choose k j:ℤ)*t i j) +
        ∑ e ∈ S, max 0 (-(moebius e*decode (z e) i)-t i e.primeFactors.card)) ≤ decode (z 1) i)
    (n : ℕ) (hn : 50000<n) (he : Even n) (lo : A≤cutoff n) (hi : cutoff n≤B) :
    1 < GoldbachMiddle.mainTerm n := by
  apply GoldbachMaskBand.band_even w z (fun j => (classes B).filter (fun e => e.primeFactors.card=j)) t
    hB hL hs hb budget card hw hmass (fun _ _ => rfl) ht checked _ n hn he lo hi
  intro i
  apply le_trans _ (scores i)
  simp only [sum_add_distrib,neg_mul]
  apply add_le_add_right
  apply add_le_add_right
  apply support_bound (classes B) S k (fun e => e.primeFactors.card)
    (fun e j => max 0 (-(moebius e*decode (z e) i)-t i j)) (fun e => le_max_left _ _)
  intro e hel no
  have pos := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hel).1).1).1
  have h := off e hel no i
  rw [decode_spec w (by omega : 0<e) (hmass e (by omega)) (checked e (Or.inr hel)) i] at h
  exact max_eq_left (by omega)
theorem band {A B k L bits scale : ℕ} (w z : ℕ→ℤ) (S : Finset ℕ) (t : Fin 32→ℕ→ℤ)
    (hB : 1 ≤ B) (hL : 1 ≤ L) (hs : 0 < scale) (hb : 0 < bits)
    (budget : nBound B ≤ (firstPrimes L).prod id) (card : (firstPrimes L).card-1=k)
    (hw : ∀ d ≤ B, w d = integerWeight bits scale A d)
    (hmass : ∀ e, 0<e → ∑ m ∈ Icc 1 (B/e), |w (m*e)| ≤ offset)
    (ht : ∀ i j, 0≤t i j)
    (checked : ∀ e, e=1 ∨ e∈classes B →
      scan (fun m => w (m*e)*lookup (m*e)) (B/e) 0 0=z e)
    (off : ∀ e∈classes B, e∉S → ∀ i : Fin 32, -classWeight B (mask i) w e ≤ t i e.primeFactors.card)
    (scores : ∀ i : Fin 32, (scale:ℤ)+1 +
      ((∑ j ∈ range (k+1), (Nat.choose k j:ℤ)*t i j) +
        ∑ e ∈ S, max 0 (-(moebius e*decode (z e) i)-t i e.primeFactors.card)) ≤ decode (z 1) i)
    (n : ℕ) (hn : 50000<n) (he : Even n) (lo : A≤cutoff n) (hi : cutoff n≤B) :
    1 < GoldbachMiddle.mainTerm n := by
  exact band_even w z S t hB hL hs hb (budget.trans (by omega)) card hw hmass ht checked off scores n hn he lo hi
end GoldbachSparseMasks
end

section
namespace GoldbachChunkedScan
open GoldbachPackedMasks
def endpoint (total k : ℕ) := min total (k*128)
def blocks (total : ℕ) := (total+127)/128
def length (total k : ℕ) := endpoint total (k+1)-endpoint total k
def build (f : ℕ→ℤ) (total : ℕ) : ℕ → Array ℤ
  | 0 => #[0]
  | k+1 =>
    let a := build f total k
    a.push (scan f (length total k) (endpoint total k) (a[k]?.getD 0))
def value (states : Array ℤ) (k : ℕ) := states[k]?.getD 0
def test (f : ℕ→ℤ) (total : ℕ) (states : Array ℤ) (k : ℕ) :=
  scan f (length total k) (endpoint total k) (value states k) == value states (k+1)
theorem sound (f : ℕ→ℤ) (total : ℕ) (states : Array ℤ) (zero : value states 0=0)
    (ok : ∀ k<blocks total, test f total states k=true) :
    scan f total 0 0 = value states (blocks total) := by
  have step (k : ℕ) (hk : k≤blocks total) :
      scan f (endpoint total k) 0 0=value states k := by
    induction k with
    | zero => simpa [endpoint,scan] using zero.symm
    | succ k ih =>
      have inc : endpoint total (k+1)=endpoint total k+length total k := by
        unfold endpoint length endpoint
        omega
      rw [inc,scan_add,ih (by omega)]
      simpa only [test,beq_iff_eq,Nat.zero_add] using ok k (by omega)
  have last : endpoint total (blocks total)=total := by unfold endpoint blocks;omega
  simpa [last] using step _ (le_refl _)
end GoldbachChunkedScan
end

section
namespace GoldbachComposite1048575
open GoldbachPrimeBitset
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
end GoldbachBundlePrivate23
open GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g1 : List ℕ := [59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g2 : List ℕ := [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223]
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g3 : List ℕ := [227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311]
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g4 : List ℕ := [313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409]
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g5 : List ℕ := [419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503]
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g6 : List ℕ := [509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613]
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g7 : List ℕ := [617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719]
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g8 : List ℕ := [727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827]
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g9 : List ℕ := [829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941]
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g10 : List ℕ := [947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021]
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def primes : List ℕ := g0 ++ (g1 ++ (g2 ++ (g3 ++ (g4 ++ (g5 ++ (g6 ++ (g7 ++ (g8 ++ (g9 ++ (g10 ++ ([])))))))))))
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem primeList : primes = (List.range 1025).filter GoldbachIntegerWeights.primeOK := by decide +kernel
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b0 : ℕ := eval% sieve 1048575 g0
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h0 : b0=sieve 1048575 g0 := by decide +kernel
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b1 : ℕ := eval% sieve 1048575 g1
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h1 : b1=sieve 1048575 g1 := by decide +kernel
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b2 : ℕ := eval% sieve 1048575 g2
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h2 : b2=sieve 1048575 g2 := by decide +kernel
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b3 : ℕ := eval% sieve 1048575 g3
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h3 : b3=sieve 1048575 g3 := by decide +kernel
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b4 : ℕ := eval% sieve 1048575 g4
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h4 : b4=sieve 1048575 g4 := by decide +kernel
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b5 : ℕ := eval% sieve 1048575 g5
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h5 : b5=sieve 1048575 g5 := by decide +kernel
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b6 : ℕ := eval% sieve 1048575 g6
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h6 : b6=sieve 1048575 g6 := by decide +kernel
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b7 : ℕ := eval% sieve 1048575 g7
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h7 : b7=sieve 1048575 g7 := by decide +kernel
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b8 : ℕ := eval% sieve 1048575 g8
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h8 : b8=sieve 1048575 g8 := by decide +kernel
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b9 : ℕ := eval% sieve 1048575 g9
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h9 : b9=sieve 1048575 g9 := by decide +kernel
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b10 : ℕ := eval% sieve 1048575 g10
end GoldbachBundlePrivate23
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h10 : b10=sieve 1048575 g10 := by decide +kernel
end GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
def bits : ℕ := eval% (b0 ||| b1 ||| b2 ||| b3 ||| b4 ||| b5 ||| b6 ||| b7 ||| b8 ||| b9 ||| b10)
namespace GoldbachBundlePrivate23
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem assembled : bits = (b0 ||| b1 ||| b2 ||| b3 ||| b4 ||| b5 ||| b6 ||| b7 ||| b8 ||| b9 ||| b10) := by decide +kernel
end GoldbachBundlePrivate23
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
namespace GoldbachBundlePrivate24
private theorem card_step (p q : ℕ) (hp : p.Prime) (hq : 0<q) :
    (p*q).primeFactors.card = q.primeFactors.card + if q%p=0 then 0 else 1 := by
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne',hp.primeFactors,Finset.singleton_union]
  by_cases hd : p ∣ q
  · simp [Nat.dvd_iff_mod_eq_zero.mp hd, Nat.mem_primeFactors.mpr ⟨hp,hd,hq.ne'⟩]
  · simp [show q%p≠0 from hd ∘ Nat.dvd_iff_mod_eq_zero.mpr,
      show p∉q.primeFactors from fun h => hd (Nat.mem_primeFactors.mp h).2.1]
end GoldbachBundlePrivate24
open GoldbachBundlePrivate24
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
namespace GoldbachLargeClasses
open Finset ArithmeticFunction GoldbachLossBudget GoldbachClasses
theorem prime_ge {e p : ℕ} (he : e.Coprime 30030) (hp : p∈e.primeFactors) : 17≤p := by
  by_contra! small
  have table : ∀q : Fin 17, (q:ℕ).Prime → (q:ℕ) ∣ 30030 := by decide +kernel
  obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hp
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,prime,dvd,table ⟨p,small⟩ prime⟩) he
theorem totient_class {e : ℕ} (he : e.Coprime 30030) :
    16^e.primeFactors.card * e ≤ 17^e.primeFactors.card * e.totient := by
  let s := e.primeFactors
  have at_prime (p : ℕ) (hp : p∈s) : 16*p≤17*(p-1) := by have := prime_ge he hp;omega
  have ratios := prod_le_prod' (s:=s) (f:=fun p=>16*p) (g:=fun p=>17*(p-1)) at_prime
  simp only [prod_mul_distrib,prod_const] at ratios
  have lhs := Finset.prod_mul_distrib (s:=s) (f:=fun _ : ℕ => (16:ℕ)) (g:=fun p => p)
  simp only [prod_const] at lhs
  rw [lhs] at ratios
  have pos : 0<∏p∈s,p := prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos
  refine Nat.le_of_mul_le_mul_right ?_ pos
  change 16^s.card*e*(∏p∈s,p) ≤ 17^s.card*e.totient*(∏p∈s,p)
  rw [Nat.mul_assoc (17^s.card),Nat.totient_mul_prod_primeFactors]
  calc
    _ = e*(16^s.card*(∏p∈s,p)) := by ring
    _ ≤ e*(17^s.card*(∏p∈s,(p-1))) := Nat.mul_le_mul_left _ ratios
    _ = _ := by dsimp [s];ring
theorem totient_multiple {e : ℕ} (he : e.Coprime 30030) (m : ℕ) :
    16^e.primeFactors.card * e * m.totient ≤ 17^e.primeFactors.card * (m*e).totient := by
  calc
    _ ≤ 17^e.primeFactors.card*e.totient*m.totient := Nat.mul_le_mul_right _ (totient_class he)
    _ = 17^e.primeFactors.card*(m.totient*e.totient) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.totient_super_multiplicative m e)
theorem logs_le {bits d B : ℕ} (dp : 0<d) (hi : d≤B) :
    lowerLog bits d ≤ upperLog bits B ∧ upperLog bits d ≤ upperLog bits B := by
  have dq : d^bits≠0 := (Nat.pow_pos dp).ne'
  have bq : B^bits≠0 := (Nat.pow_pos (dp.trans_le hi)).ne'
  have exp := (Nat.le_log2 bq).mpr ((Nat.log2_self_le dq).trans (Nat.pow_le_pow_left hi bits))
  have eq : ((d^bits).log2 : ℚ) ≤ ((B^bits).log2 : ℚ) := by exact_mod_cast exp
  unfold lowerLog upperLog
  constructor <;> apply div_le_div_of_nonneg_right _ (by positivity)
  · calc
      _ ≤ (((B^bits).log2:ℚ)+1)*(6931471803/10000000000) := mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  · gcongr
theorem abs_integerWeight {bits scale A d B : ℕ} (dp : 0<d) (hi : d≤B) :
    |(integerWeight bits scale A d : ℚ)| ≤ (scale:ℚ)*upperLog bits B/d.totient+1 := by
  have low0 : 0≤lowerLog bits d := by unfold lowerLog;positivity
  have high0 : 0≤upperLog bits d := by unfold upperLog;positivity
  have B0 : 0≤upperLog bits B := by unfold upperLog;positivity
  have log := logs_le (bits:=bits) dp hi
  have mu : |(-(moebius d):ℚ)|≤1 := by
    rw [abs_neg]
    exact_mod_cast (abs_moebius_le_one (n:=d))
  have weight : |lowerWeight bits d| ≤ upperLog bits B/d.totient := by
    unfold lowerWeight
    simp only [Int.cast_neg,abs_div,abs_mul,Nat.abs_cast]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      _ ≤ 1 * upperLog bits B := by
        apply mul_le_mul mu _ (abs_nonneg _) (by norm_num)
        split <;> first | simpa [abs_of_nonneg low0] using log.1 | simpa [abs_of_nonneg high0] using log.2
      _ = _ := one_mul _
  let v := (scale:ℚ)*(if d≤A then lowerWeight bits d else min 0 (lowerWeight bits d))
  have arg : |v| ≤ (scale:ℚ)*upperLog bits B/d.totient := by
    dsimp [v]
    rw [abs_mul,Nat.abs_cast,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    split_ifs with cut
    · exact weight
    · rcases le_total 0 (lowerWeight bits d) with h|h
      · simp [min_eq_left h,div_nonneg B0 (by positivity : 0≤(d.totient:ℚ))]
      · simpa [min_eq_right h] using weight
  change |(⌊v⌋:ℚ)| ≤ _
  obtain ⟨neg,pos⟩ := abs_le.mp arg
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one v],by linarith [Int.floor_le v]⟩
theorem large_class_eq {B e f : ℕ} (hc : e∈classes B) (hf : f∈smallMasks)
    (hhi : B<3*e) (w : ℕ→ℤ) : classWeight B f w e = moebius e*w e := by
  obtain ⟨hi,_,_⟩ := (show (2≤e ∧ e≤B) ∧ e.Coprime 30030 ∧ moebius e≠0 by
    simpa only [classes,largeClasses,mem_filter,mem_Icc,and_assoc] using hc)
  have co : e.Coprime 30030 := (mem_filter.mp (mem_filter.mp hc).1).2
  obtain ⟨fd,even⟩ := mem_filter.mp hf
  have cp := co.coprime_dvd_right (Nat.mem_divisors.mp fd).1
  have bad : ¬(2*e).Coprime f :=
    Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,dvd_mul_right 2 e,even.two_dvd⟩
  have ep : 0<e := by omega
  have lo : 1≤B/e := Nat.div_pos hi.2 ep
  have lt : B/e<3 := (Nat.div_lt_iff_lt_mul ep).mpr hhi
  rw [classWeight_multiples _ _ _ _ ep,sum_filter]
  rcases (show B/e=1 ∨ B/e=2 by omega) with eq|eq
  · simp [eq,cp]
  · rw [eq,show Icc 1 2=({1,2}:Finset ℕ) by decide]
    simp [cp,bad]
theorem uniform_large_class {bits scale A B E e f : ℕ} (hc : e∈classes B)
    (hf : f∈smallMasks) (hE : 0<E) (lo : E≤e) (cut : B<3*E) :
    (-(classWeight B f (integerWeight bits scale A) e):ℚ) ≤
      (scale:ℚ)*upperLog bits B*17^e.primeFactors.card/(16^e.primeFactors.card*E)+1 := by
  have hi := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hc).1).1).2
  have co := (mem_filter.mp (mem_filter.mp hc).1).2
  have ep := hE.trans_le lo
  rw [large_class_eq hc hf (by omega),Int.cast_mul]
  have mu : |(moebius e:ℚ)|≤1 := by exact_mod_cast (abs_moebius_le_one (n:=e))
  have pos : 0≤(scale:ℚ)*upperLog bits B := by unfold upperLog;positivity
  have phi : (0:ℚ)<e.totient := by exact_mod_cast Nat.totient_pos.mpr ep
  have ratio : (16:ℚ)^e.primeFactors.card*E≤(17:ℚ)^e.primeFactors.card*e.totient := by
    exact_mod_cast (Nat.mul_le_mul_left (16^e.primeFactors.card) lo).trans (totient_class co)
  calc
    _ ≤ |(moebius e:ℚ)*(integerWeight bits scale A e:ℚ)| := neg_le_abs _
    _ ≤ 1*|(integerWeight bits scale A e:ℚ)| := by rw [abs_mul];gcongr
    _ ≤ (scale:ℚ)*upperLog bits B/e.totient+1 := by simpa using abs_integerWeight ep hi
    _ ≤ _ := by
      apply add_le_add_left
      apply (div_le_div_iff₀ phi (show (0:ℚ)<16^e.primeFactors.card*E by positivity)).mpr
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ratio pos
theorem degree_bounds {B e J : ℕ} (hc : e∈classes B) (cap : B<17^(J+1)) :
    1≤e.primeFactors.card ∧ e.primeFactors.card≤J := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp hc).1).1
  have co := (mem_filter.mp (mem_filter.mp hc).1).2
  have small : 17^e.primeFactors.card ≤ e.primeFactors.prod id := by
    simpa using (prod_le_prod' (s:=e.primeFactors) (f:=fun _ => (17:ℕ)) (g:=id)
      (fun _ hp => prime_ge co hp))
  have prod := Nat.le_of_dvd (by omega : 0<e) (Nat.prod_primeFactors_dvd e)
  constructor
  · exact Finset.card_pos.mpr ⟨_,primeKey_mem e lo⟩
  · by_contra! h
    have bad : (17:ℕ)^(J+1)≤17^e.primeFactors.card := Nat.pow_le_pow_right (by decide) (by omega)
    change (∏p∈e.primeFactors,p)≤e at prod
    change 17^e.primeFactors.card≤(∏p∈e.primeFactors,p) at small
    omega
theorem off_from_prefix {bits scale A B E J : ℕ} (w : ℕ→ℤ) (S : Finset ℕ)
    (t : Fin 32→ℕ→ℤ) (hE : 0<E) (cut : B<3*E) (cap : B<17^(J+1))
    (hw : ∀d≤B, w d=integerWeight bits scale A d)
    (small : ∀e<E, e∈classes B → e∉S → ∀i : Fin 32, -classWeight B (GoldbachMaskCodes.mask i) w e≤t i e.primeFactors.card)
    (large : ∀i : Fin 32, ∀j, 1≤j → j≤J →
      (scale:ℚ)*upperLog bits B*17^j/(16^j*E)+1 ≤ (t i j:ℚ)) :
    ∀e∈classes B, e∉S → ∀i : Fin 32, -classWeight B (GoldbachMaskCodes.mask i) w e≤t i e.primeFactors.card := by
  intro e hc outside i
  by_cases lt : e<E
  · exact small e lt hc outside i
  have hf : ∀i : Fin 32, GoldbachMaskCodes.mask i∈smallMasks := by decide +kernel
  obtain ⟨low,high⟩ := degree_bounds hc cap
  have bound := (uniform_large_class (bits:=bits) (scale:=scale) (A:=A) hc (hf i) hE (by omega) cut).trans
    (large i _ low high)
  have eq : classWeight B (GoldbachMaskCodes.mask i) w e =
      classWeight B (GoldbachMaskCodes.mask i) (integerWeight bits scale A) e := by
    unfold classWeight
    congr 1
    apply sum_congr rfl
    intro d hd
    exact hw d (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).2
  rw [eq]
  exact_mod_cast bound
end GoldbachLargeClasses
end

section
namespace GoldbachSquarefree1048575
open GoldbachSquareBitset
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
end GoldbachBundlePrivate26
open GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g1 : List ℕ := [59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g2 : List ℕ := [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223]
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g3 : List ℕ := [227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311]
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g4 : List ℕ := [313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409]
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g5 : List ℕ := [419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503]
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g6 : List ℕ := [509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613]
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g7 : List ℕ := [617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719]
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g8 : List ℕ := [727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827]
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g9 : List ℕ := [829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941]
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def g10 : List ℕ := [947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021]
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def primes : List ℕ := g0 ++ (g1 ++ (g2 ++ (g3 ++ (g4 ++ (g5 ++ (g6 ++ (g7 ++ (g8 ++ (g9 ++ (g10 ++ ([])))))))))))
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem primeList : primes = (List.range 1025).filter GoldbachIntegerWeights.primeOK := by decide +kernel
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b0 : ℕ := eval% marks 1048575 g0
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h0 : b0=marks 1048575 g0 := by decide +kernel
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b1 : ℕ := eval% marks 1048575 g1
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h1 : b1=marks 1048575 g1 := by decide +kernel
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b2 : ℕ := eval% marks 1048575 g2
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h2 : b2=marks 1048575 g2 := by decide +kernel
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b3 : ℕ := eval% marks 1048575 g3
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h3 : b3=marks 1048575 g3 := by decide +kernel
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b4 : ℕ := eval% marks 1048575 g4
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h4 : b4=marks 1048575 g4 := by decide +kernel
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b5 : ℕ := eval% marks 1048575 g5
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h5 : b5=marks 1048575 g5 := by decide +kernel
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b6 : ℕ := eval% marks 1048575 g6
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h6 : b6=marks 1048575 g6 := by decide +kernel
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b7 : ℕ := eval% marks 1048575 g7
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h7 : b7=marks 1048575 g7 := by decide +kernel
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b8 : ℕ := eval% marks 1048575 g8
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h8 : b8=marks 1048575 g8 := by decide +kernel
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b9 : ℕ := eval% marks 1048575 g9
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h9 : b9=marks 1048575 g9 := by decide +kernel
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private def b10 : ℕ := eval% marks 1048575 g10
end GoldbachBundlePrivate26
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem h10 : b10=marks 1048575 g10 := by decide +kernel
end GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
def bits : ℕ := eval% (b0 ||| b1 ||| b2 ||| b3 ||| b4 ||| b5 ||| b6 ||| b7 ||| b8 ||| b9 ||| b10)
namespace GoldbachBundlePrivate26
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem assembled : bits = (b0 ||| b1 ||| b2 ||| b3 ||| b4 ||| b5 ||| b6 ||| b7 ||| b8 ||| b9 ||| b10) := by decide +kernel
end GoldbachBundlePrivate26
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
namespace GoldbachStepBlocks
open GoldbachChunkedScan GoldbachOddAdvance
abbrev Pair := ℤ×ℤ
def state (xs : Array Pair) (j : ℕ) := xs[j]?.getD (0,0)
def build (w : ℕ→ℤ) (e len first : ℕ) (z : Pair) : ℕ→Array Pair
  | 0 => #[z]
  | k+1 =>
    let prev := build w e len first z k
    prev.push (step w e (length len k) (first+endpoint len k) (state prev k))
def test (w : ℕ→ℤ) (e len first : ℕ) (xs : Array Pair) (k : ℕ) :=
  step w e (length len k) (first+endpoint len k) (state xs k) == state xs (k+1)
theorem sound (w : ℕ→ℤ) (e len first : ℕ) (z : Pair) (xs : Array Pair) (zero : state xs 0=z)
    (checked : ∀ k<blocks len, test w e len first xs k=true) :
    step w e len first z=state xs (blocks len) := by
  have atCut (k : ℕ) (hk : k≤blocks len) :
      step w e (endpoint len k) first z=state xs k := by
    induction k with
    | zero => simpa [endpoint,step] using zero.symm
    | succ k ih =>
      have inc : endpoint len (k+1)=endpoint len k+length len k := by unfold endpoint length endpoint;omega
      rw [inc,step_add,ih (by omega)]
      exact eq_of_beq (checked k (by omega))
  have last : endpoint len (blocks len)=len := by unfold endpoint blocks; omega
  simpa [last] using atCut _ (le_refl _)
end GoldbachStepBlocks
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
namespace GoldbachSparseOracle
open Finset ArithmeticFunction GoldbachPackedMasks GoldbachLaneGuard GoldbachMaskCodes
open GoldbachLossBudget GoldbachFiniteRows GoldbachClasses GoldbachCutoff
structure Data where
  weight : ℕ → ℤ
  pair : ℕ → ℤ × ℕ
  degree : ℕ → ℕ
namespace Data
variable (o : Data)
def tag := GoldbachFactorDegrees.kind o.pair o.degree
def multiples (B e : ℕ) := scan (fun m => o.weight (m*e)*lookup (m*e)) (B/e) 0 0
def value (B : ℕ) (flag : ℕ→Bool) (cache : ℕ→ℤ) (e : ℕ) : ℤ :=
  if flag e then cache e else o.multiples B e
def checkCell (B : ℕ) (S : Finset ℕ) (flag : ℕ→Bool) (cache T : ℕ→ℤ) (bias : ℤ) (e : ℕ) : Bool :=
  if e=1 ∨ o.tag e=0 then true else if flag e then
    decide (e∈S ∧ o.multiples B e=cache e)
  else decide (o.degree e<8 ∧ full (bias+(o.pair e).1*o.multiples B e+T (o.degree e))=true)
def score (scale k : ℕ) (S : Finset ℕ) (cache : ℕ→ℤ) (t : ℕ→ℕ→ℤ) (i : Fin 32) : Prop :=
  ((scale:ℤ)+1)+((∑ j ∈ range (k+1), (Nat.choose k j:ℤ)*t i j)+
  ∑ e ∈ S, max 0 (-((o.pair e).1*decode (cache e) i)-t i (o.degree e))) ≤ decode (cache 1) i
instance (scale k : ℕ) (S : Finset ℕ) (cache : ℕ→ℤ) (t : ℕ→ℕ→ℤ) (i : Fin 32) :
    Decidable (o.score scale k S cache t i) := by unfold score; infer_instance
theorem certify_even {A B k L bits scale : ℕ} (S : Finset ℕ) (flag : ℕ→Bool) (cache T : ℕ→ℤ) (t : ℕ→ℕ→ℤ) (bias : ℤ)
    (loB : 1≤B) (hL : 1≤L) (hs : 0<scale) (hb : 0<bits)
    (weightOK : ∀ d≤B, o.weight d=integerWeight bits scale A d)
    (pairOK : ∀ d≤B, o.pair d=(moebius d,d.totient))
    (degreeOK : ∀ d≤B, o.degree d=d.primeFactors.card)
    (mass : ∀ e, 0<e → ∑ m ∈ Icc 1 (B/e), |o.weight (m*e)| ≤ 2^61)
    (budget : nBound B ≤ 2*(firstPrimes L).prod id) (card : (firstPrimes L).card-1=k)
    (ht : ∀ i j, 0≤t i j ∧ t i j≤2^61)
    (thresholds : ∀ j : Fin 8, T j=pack radix 32 (fun i => t i j))
    (hbias : bias=pack radix 32 (fun _=>midpoint))
    (onS : ∀ e ∈ S, flag e=true ∧ e≤B) (baseFlag : flag 1=true) (base : o.multiples B 1=cache 1)
    (cells : ∀ e≤B, o.checkCell B S flag cache T bias e=true)
    (scores : ∀ i : Fin 32, o.score scale k S cache t i)
    (n : ℕ) (hn : 50000<n) (he : Even n) (lo : A≤cutoff n) (hi : cutoff n≤B) :
    1<GoldbachMiddle.mainTerm n := by
  have cell {e : ℕ} (inC : e∈classes B) :
      if flag e=true then e∈S ∧ o.multiples B e=cache e
      else o.degree e<8 ∧ full (bias+(o.pair e).1*o.multiples B e+T (o.degree e))=true := by
    have mem := mem_Icc.mp (mem_filter.mp (mem_filter.mp inC).1).1
    have tag := GoldbachFactorDegrees.kind_on_classes o.pair o.degree pairOK degreeOK (le_refl B) inC
    change o.tag e = e.primeFactors.card+1 at tag
    have c := cells e mem.2
    simp only [checkCell,if_neg (show ¬ (e=1 ∨ o.tag e=0) by omega)] at c
    split <;> rename_i f <;> simpa [f] using c
  apply GoldbachSparseMasks.band_even (bits:=bits) (scale:=scale) o.weight (o.value B flag cache) S (fun i => t i)
    loB hL hs hb budget card weightOK
    (fun e ep => (mass e ep).trans (by decide)) (fun i j => (ht i j).1) _ _ _ n hn he lo hi
  · intro e ec
    change o.multiples B e = o.value B flag cache e
    rcases ec with rfl|inC
    · simpa only [value,baseFlag,if_true] using base
    · have ch := cell inC
      unfold value
      split <;> rename_i f
      · rw [if_pos f] at ch; exact ch.2
      · rfl
  · intro e inC out i
    have c := cell inC
    have f : ¬ flag e=true := by
      intro h
      rw [if_pos h] at c
      exact out c.1
    rw [if_neg f] at c
    have mem := mem_Icc.mp (mem_filter.mp (mem_filter.mp inC).1).1
    have exactPair := pairOK e mem.2
    have exactDeg := degreeOK e mem.2
    rw [exactPair] at c
    rw [←exactDeg]
    apply row_no_charge (by omega) (o.weight) (o.multiples B e) (T (o.degree e)) (fun l => t l (o.degree e))
      (mass e (by omega)) rfl (fun j _ => ht j _) (thresholds ⟨_,c.1⟩) _ i
    simpa only [←hbias] using c.2
  · intro i
    have eq (e : ℕ) (es : e∈S) :
        max 0 (-(moebius e*decode (o.value B flag cache e) i)-t i e.primeFactors.card) =
        max 0 (-((o.pair e).1*decode (cache e) i)-t i (o.degree e)) := by
      have ee := (onS e es).2
      rw [value,if_pos (onS e es).1,pairOK e ee,degreeOK e ee]
    rw [sum_congr rfl eq,show o.value B flag cache 1=cache 1 from if_pos baseFlag]
    exact scores i
theorem certify {A B k L bits scale : ℕ} (S : Finset ℕ) (flag : ℕ→Bool) (cache T : ℕ→ℤ) (t : ℕ→ℕ→ℤ) (bias : ℤ)
    (loB : 1≤B) (hL : 1≤L) (hs : 0<scale) (hb : 0<bits)
    (weightOK : ∀ d≤B, o.weight d=integerWeight bits scale A d)
    (pairOK : ∀ d≤B, o.pair d=(moebius d,d.totient))
    (degreeOK : ∀ d≤B, o.degree d=d.primeFactors.card)
    (mass : ∀ e, 0<e → ∑ m ∈ Icc 1 (B/e), |o.weight (m*e)| ≤ 2^61)
    (budget : nBound B ≤ (firstPrimes L).prod id) (card : (firstPrimes L).card-1=k)
    (ht : ∀ i j, 0≤t i j ∧ t i j≤2^61)
    (thresholds : ∀ j : Fin 8, T j=pack radix 32 (fun i => t i j))
    (hbias : bias=pack radix 32 (fun _=>midpoint))
    (onS : ∀ e ∈ S, flag e=true ∧ e≤B) (baseFlag : flag 1=true) (base : o.multiples B 1=cache 1)
    (cells : ∀ e≤B, o.checkCell B S flag cache T bias e=true)
    (scores : ∀ i : Fin 32, o.score scale k S cache t i)
    (n : ℕ) (hn : 50000<n) (he : Even n) (lo : A≤cutoff n) (hi : cutoff n≤B) :
    1<GoldbachMiddle.mainTerm n :=
  o.certify_even S flag cache T t bias loB hL hs hb weightOK pairOK degreeOK mass
    (budget.trans (by omega)) card ht thresholds hbias onS baseFlag base cells scores n hn he lo hi
end Data
end GoldbachSparseOracle
end

section
namespace GoldbachOddTail
open Finset ArithmeticFunction GoldbachLossBudget GoldbachClasses GoldbachLargeClasses
def allowance (bits scale B E j R : ℕ) : ℚ :=
  ∑ m ∈ (Icc 1 R).filter Odd, ((scale:ℚ)*upperLog bits B*17^j/(16^j*E*m.totient)+1)
theorem at_multiple {bits scale A B E e m : ℕ} (cop : e.Coprime 30030)
    (hE : 0<E) (low : E≤e) (mp : 0 < m) (high : m*e≤B) :
    |(integerWeight bits scale A (m*e):ℚ)| ≤
      (scale:ℚ)*upperLog bits B*17^e.primeFactors.card/(16^e.primeFactors.card*E*m.totient)+1 := by
  have ep := hE.trans_le low
  have pos : 0≤(scale:ℚ)*upperLog bits B := by unfold upperLog;positivity
  have f1 : (0:ℚ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr mp
  have f2 : (0:ℚ)<(m*e).totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.mul_pos mp ep)
  have ratio : (16:ℚ)^e.primeFactors.card*E*m.totient≤(17:ℚ)^e.primeFactors.card*(m*e).totient := by
    exact_mod_cast (Nat.mul_le_mul_right m.totient (Nat.mul_le_mul_left (16^e.primeFactors.card) low)).trans (totient_multiple cop m)
  refine (abs_integerWeight (Nat.mul_pos mp ep) high).trans ?_
  apply add_le_add_left
  apply (div_le_div_iff₀ f2 (show (0:ℚ)<16^e.primeFactors.card*E*m.totient by positivity)).mpr
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ratio pos
theorem uniform {bits scale A B E R e f : ℕ} (hc : e∈classes B) (hf : f∈smallMasks)
    (hE : 0<E) (low : E≤e) (cut : B<(R+1)*E) :
    (-(classWeight B f (integerWeight bits scale A) e):ℚ) ≤
      allowance bits scale B E e.primeFactors.card R := by
  have cop := (mem_filter.mp (mem_filter.mp hc).1).2
  have ep := hE.trans_le low
  have range_lim : B/e < R+1 := (Nat.div_lt_iff_lt_mul ep).mpr
    (cut.trans_le (Nat.mul_le_mul_left _ low))
  have em := (mem_filter.mp hf).2
  let T := (Icc 1 (B/e)).filter (fun m => (m*e).Coprime f)
  have sub : T ⊆ (Icc 1 R).filter Odd := by
    intro m hm
    obtain ⟨h,mc⟩ := mem_filter.mp hm
    have bounds := mem_Icc.mp h
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨bounds.1,by omega⟩,?_⟩
    by_contra! bad
    have ev := Nat.not_odd_iff_even.mp bad
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨2,Nat.prime_two,dvd_mul_of_dvd_left ev.two_dvd e,em.two_dvd⟩) mc
  rw [classWeight_multiples _ _ _ _ ep]
  push_cast
  let w (m : ℕ) : ℚ := integerWeight bits scale A (m*e)
  change -((moebius e:ℚ)*(∑ m∈T,w m))≤_
  have mu : |(moebius e:ℚ)|≤1 := by exact_mod_cast (abs_moebius_le_one (n:=e))
  calc
    _ ≤ |(moebius e:ℚ)*(∑ m∈T,w m)| := neg_le_abs _
    _ ≤ 1*(∑ m∈T,|w m|) := by
      rw [abs_mul]
      exact mul_le_mul mu (abs_sum_le_sum_abs ..) (abs_nonneg _) (by norm_num)
    _ = ∑ m∈T,|w m| := one_mul _
    _ ≤ ∑ m∈T, ((scale:ℚ)*upperLog bits B*17^e.primeFactors.card/(16^e.primeFactors.card*E*m.totient)+1) := by
      apply sum_le_sum
      intro m hm
      have bounds := mem_Icc.mp (mem_filter.mp hm).1
      exact at_multiple cop hE low bounds.1 ((Nat.le_div_iff_mul_le ep).mp bounds.2)
    _ ≤ _ := by
      unfold allowance
      apply sum_le_sum_of_subset_of_nonneg sub
      intro m _ _
      unfold upperLog
      positivity
end GoldbachOddTail
end

section
namespace GoldbachArithmetic1900k
open ArithmeticFunction GoldbachFactorTree GoldbachIntegerWeights GoldbachLossBudget
def tree : Tree := .node 0x3b757366fe03bf1247f99a6d213654c9605be2789bd0743bb93d81a1d99bc5b591f4709ed3e93fb39c66fd5b332aee95d7cb020056f72fc0e63058964ea374348b6762c91669221d868de31d462ccb4e4ab08315cff1759349f8609b8b89ca4727f3b23d4b1a868e62d4c515826e1f3ab6802e5fd0456bb73cfbd3979f1688f098382b45bdac0fcc705b5d27f118766f3c6dc965e22c786d792eb3949e19c4182bbc33b6b3f4575c7594f1cbf7ee3a5adc65f016b0c4ad4d6f85b787c974b23a4f093ed5aa845ee6c7351ead3f4dd91ffdff2992059444812afadf1e9ddf5f8f16245332ed964e349ce4b2f23d6f8e (.node 0x2b733f5ba521940e3df8ebc140b936739221014884e5a408148bdf3a48f2b90c3d0374cc90a17dbaa5651d136f064a0bf4f5c24ba6a8c06b35526f6898ff27bb33773ad05a60af39ff224d1f3a58eeb10590f638e0b51f3dbc3d96b65c54d9225d699b7d793f66 (.node 0x75fcf1f5b7999d69ea7dd3aa4e5c8207f51d3f0dd9ab1d98e902b7359d6c76bdff897e5f5f1eb15f404406 (.node 0x467c2cfc0981c1216b2c9043055a713832 (.node 0x114b6c8e15f2a (.node 0x754e (.node 0x1e (.leaf 2) (.node 0xf (.leaf 3) (.leaf 5))) (.node 0x3e9 (.leaf 7) (.node 0x8f (.leaf 11) (.leaf 13)))) (.node 0x25be31763 (.node 0x1d05 (.leaf 17) (.node 0x1b5 (.leaf 19) (.leaf 23))) (.node 0x14cf47 (.node 0x383 (.leaf 29) (.leaf 31)) (.node 0x5ed (.leaf 37) (.leaf 41))))) (.node 0x413570fea6ef9182d3a975 (.node 0x1aaf84f3eb3 (.node 0x1a269 (.leaf 43) (.node 0x9bb (.leaf 47) (.leaf 53))) (.node 0x1053cbb (.node 0xe0f (.leaf 59) (.leaf 61)) (.node 0x1295 (.leaf 67) (.leaf 71)))) (.node 0x2718f3368b37 (.node 0x74dc5 (.leaf 73) (.node 0x199d (.leaf 79) (.leaf 83))) (.node 0x55a60cb (.node 0x21b9 (.leaf 89) (.leaf 97)) (.node 0x28a3 (.leaf 101) (.leaf 103)))))) (.node 0x1ac879d2602d0a94b3deecf4c6475f4fdbe7d8389653c3c7a727b (.node 0xfb138315baca1afcd59695ecd (.node 0x17bc0559dbb09 (.node 0x141c1f (.leaf 107) (.node 0x301d (.leaf 109) (.leaf 113))) (.node 0x12e243d7 (.node 0x40fd (.leaf 127) (.leaf 131)) (.node 0x4a63 (.leaf 137) (.leaf 139)))) (.node 0xa941c14abc2a5 (.node 0x35e637 (.leaf 149) (.node 0x5c9b (.leaf 151) (.leaf 157))) (.node 0x323e7003 (.node 0x6a55 (.leaf 163) (.leaf 167)) (.node 0x78f7 (.leaf 173) (.leaf 179))))) (.node 0x1b4eefa92e7ce2c80ad81d4e8667 (.node 0x2bb9c2eb194d0d (.node 0x65cf4b (.leaf 181) (.node 0x8fff (.leaf 191) (.leaf 193))) (.node 0x6df2a607 (.node 0x9923 (.leaf 197) (.leaf 199)) (.node 0xb7cd (.leaf 211) (.leaf 223)))) (.node 0x9fe1c3252dcc43 (.node 0xb8d0a7 (.leaf 227) (.node 0xd06d (.leaf 229) (.leaf 233))) (.node 0xdd769f05 (.node 0xe0ff (.leaf 239) (.leaf 241)) (.node 0xfbfb (.leaf 251) (.leaf 257))))))) (.node 0x5e463b56b5cc6bf2ecdaa8d9e06a26e8afa4a6dc35b34e0bf169c91fcf807bc7ccec25995ad6587f137584666167f9b4fbbc536ddc74ca5f51e07491 (.node 0x69bc34eff3bba6e63f68412942fe619bc62f51657b2b44a7695f56bbd (.node 0x6726f150a9f96be391f76cbd885 (.node 0x1801ae492098b (.node 0x1248c55 (.leaf 263) (.node 0x11cc3 (.leaf 269) (.leaf 271))) (.node 0x1501e5f (.leaf 277) (.node 0x136a3 (.leaf 281) (.leaf 283)))) (.node 0x44bfd04cf87482f (.node 0x1aadc69 (.leaf 293) (.node 0x174f5 (.leaf 307) (.leaf 311))) (.node 0x293b14cd7 (.node 0x18395 (.leaf 313) (.leaf 317)) (.node 0x1b3bb (.leaf 331) (.leaf 337))))) (.node 0x106691b48bfce92e2d8f5d25b0647d9 (.node 0xb0cc65755dedf01 (.node 0x28c4daf (.leaf 347) (.node 0x1e13d (.leaf 349) (.leaf 353))) (.node 0x4562afa4f (.node 0x202a9 (.leaf 359) (.leaf 367)) (.node 0x22837 (.leaf 373) (.leaf 379)))) (.node 0x17bf6e2d945b40d9 (.node 0x386863f (.leaf 383) (.node 0x25b41 (.leaf 389) (.leaf 397))) (.node 0x6bc6c62e7 (.node 0x280a9 (.leaf 401) (.leaf 409)) (.node 0x2b10f (.leaf 419) (.leaf 421)))))) (.node 0xe4406d4a2b140b46d547fea62a6e00a6a2ed183a23762f39b4e06a8e20e6f65 (.node 0x100e132b43da22477c9c4e833a4a4b7d (.node 0x2fa51d379842a4af (.node 0x4e21d49 (.leaf 431) (.node 0x2e687 (.leaf 433) (.leaf 439))) (.node 0x9c1bd8a37 (.node 0x308fb (.leaf 443) (.leaf 449)) (.node 0x336f5 (.leaf 457) (.leaf 461)))) (.node 0x5643bccfdd4ab593 (.node 0x62c59c3 (.leaf 463) (.node 0x369cd (.leaf 467) (.leaf 479))) (.node 0xdf954a7f1 (.node 0x3a60d (.leaf 487) (.leaf 491)) (.node 0x3d475 (.leaf 499) (.leaf 503))))) (.node 0xe378537b242cc1d9c0113d0ae6936809 (.node 0xb29e3fefd04f4d07 (.node 0x8444cd7 (.leaf 509) (.node 0x42863 (.leaf 521) (.leaf 523))) (.node 0x159b504b51 (.node 0x483f7 (.leaf 541) (.leaf 547)) (.node 0x4c8f7 (.leaf 557) (.leaf 563)))) (.node 0x146040524c8286e6f (.node 0xb2c83e3 (.leaf 569) (.node 0x506fb (.leaf 571) (.leaf 577))) (.node 0x1d2d33a905 (.node 0x54fbb (.leaf 587) (.leaf 593)) (.node 0x57e3f (.leaf 599) (.leaf 601)))))))) (.node 0x15e51d011bd3fd7d8136f2222c18a60a055857d6ef09b9d950ec8db2beddcf18ef6d5ed9816a22bbd3d78b8f56181334f341649bf83b0ce714d6f5d054980822f47bd72543cd191e4ff55cca5dc9b83d99c685b37a278d9d7a979592e9748fea02e172be688ff078d911e48d12e13f08efc931e99c48c5681008adced5457011c3cc9025a28809d9d (.node 0x1357ec09f14da8541e4a6dadf38d7dd29f91cff45bbfc930097359003b31e3b4ed3d2361b31cd5cb8deb8d05c7b91c0569585545ff1a20c26e6c1a8bd55124a0649ad (.node 0x56f3da549c69bdef735a13eb4efec72275d178e0cb7b8f9dfe87c725b567a09b (.node 0x254dbf4bfdb7e5b01f2224d9ebea9bd (.node 0xcc353a0db70e67 (.node 0xdaf1d73 (.leaf 607) (.node 0x5c56d (.leaf 613) (.leaf 617))) (.node 0xeec4e3d (.leaf 619) (.node 0x62bf7 (.leaf 631) (.leaf 641)))) (.node 0x2ec3cb7d7c8d7e83b (.node 0x10313a91 (.leaf 643) (.node 0x6725b (.leaf 647) (.leaf 653))) (.node 0x2e359e240b (.node 0x6a58f (.leaf 659) (.leaf 661)) (.node 0x6f3c5 (.leaf 673) (.leaf 677))))) (.node 0x254b83e5bc11d03a2db4bf6bf39d9ddd37 (.node 0x4df3dcd4d147baa55 (.node 0x13b8340d (.leaf 683) (.node 0x76427 (.leaf 691) (.leaf 701))) (.node 0x3f3fbe5569 (.node 0x7c74b (.leaf 709) (.leaf 719)) (.node 0x8219b (.leaf 727) (.leaf 733)))) (.node 0x7a7a7e3e8dbfa0d5b (.node 0x189410db (.leaf 739) (.node 0x883a9 (.leaf 743) (.leaf 751))) (.node 0x4fbb1a5d81 (.node 0x8ca4d (.leaf 757) (.leaf 761)) (.node 0x91205 (.leaf 769) (.leaf 773)))))) (.node 0x38f31fd2fb2236c8086fb2225c0b3e759ef1ae4f72e4f8a64130d227294f4417aef57 (.node 0xdf638803c67037362be39c43bb7515672b (.node 0xc77537692d7a3c3a5 (.node 0x1e3edd3f (.leaf 787) (.node 0x9d6a5 (.leaf 797) (.leaf 809))) (.node 0x69838c121b (.node 0xa28e7 (.leaf 811) (.leaf 821)) (.node 0xa62ad (.leaf 823) (.leaf 827)))) (.node 0x11eb6ff203d9ec468f (.node 0x235cdb07 (.leaf 829) (.node 0xaeb93 (.leaf 839) (.leaf 853))) (.node 0x81b9a9ee39 (.node 0xb3ba3 (.leaf 857) (.leaf 859)) (.node 0xb8c73 (.leaf 863) (.leaf 877))))) (.node 0x414371ba365400d0374a28d486f40aa0285 (.node 0x1a632fd333f97801df (.node 0x2920d5a5 (.leaf 881) (.node 0xbf375 (.leaf 883) (.leaf 887))) (.node 0xa43f310a33 (.node 0xc9ba5 (.leaf 907) (.leaf 911)) (.node 0xd06f7 (.leaf 919) (.leaf 929)))) (.node 0x27928a4ae4b458301b (.node 0x31c4e00f (.leaf 937) (.node 0xd98f7 (.leaf 941) (.leaf 947))) (.node 0xcb8d106335 (.node 0xe0fcf (.leaf 953) (.leaf 967)) (.node 0xe79bb (.leaf 971) (.leaf 977))))))) (.node 0x121c4a1c4d459e8ef9f0a2e17b9ffe974021b500b7d275a2a2bddc673985dde5a73a31de217b2e21881e38b1c1a55b336f09127cbac9577de3cd75a3b3be8acae32b4fb1601b1 (.node 0xc2d789f6ef088063d3608c66c123a6e77ae23372a415ddf7318b2340a4a5276fbcbb (.node 0x3edc0df15900be1f624cd6d53f93e01b1 (.node 0xe09d410f1fe4edb (.node 0x39e3cd4d (.leaf 983) (.node 0xf137b (.leaf 991) (.leaf 997))) (.node 0x3e1498c7 (.leaf 1009) (.node 0xfc037 (.leaf 1013) (.leaf 1019)))) (.node 0x47a49fbe1ce3e07963 (.node 0x40d03b43 (.leaf 1021) (.node 0x10403f (.leaf 1031) (.leaf 1033))) (.node 0x11af9cd1761 (.node 0x10a177 (.leaf 1039) (.leaf 1049)) (.node 0x1103e7 (.leaf 1051) (.leaf 1061))))) (.node 0x31981db764ac2df9b4585d1422ffe665b42b (.node 0x609da08b133fd93e6d (.node 0x499fcbe5 (.leaf 1063) (.node 0x11bb13 (.leaf 1069) (.leaf 1087))) (.node 0x14ff1b94fe9 (.node 0x12320f (.leaf 1091) (.leaf 1093)) (.node 0x127687 (.leaf 1097) (.leaf 1103)))) (.node 0x83688b2e274b04bdf7 (.node 0x52eacd03 (.leaf 1109) (.node 0x1323f7 (.leaf 1117) (.leaf 1123))) (.node 0x195b668b6fd (.node 0x13d417 (.leaf 1129) (.leaf 1151)) (.node 0x14760b (.leaf 1153) (.leaf 1163)))))) (.node 0x17cb8da2ebf9d250e6aa23050f09dbeaafd1309ef3a8e495cb30e4748da36a04be7996a83 (.node 0xb7303e4ea0c589d83f411ae38ef239490d4f (.node 0xbc39147ccad242fcd9 (.node 0x61d842d5 (.leaf 1171) (.node 0x1563f7 (.leaf 1181) (.leaf 1187))) (.node 0x1ec76ec6bf5 (.node 0x15dcd9 (.leaf 1193) (.leaf 1201)) (.node 0x16867d (.leaf 1213) (.leaf 1217)))) (.node 0xf927114061ba74a267 (.node 0x6e48f695 (.leaf 1223) (.node 0x1715c3 (.leaf 1229) (.leaf 1231))) (.node 0x24258f9620b (.node 0x179335 (.leaf 1237) (.leaf 1249)) (.node 0x18883f (.leaf 1259) (.leaf 1277))))) (.node 0x2140c03689e9b3eabe3d562327ff5fca80a8d (.node 0x14579bb859ea22a3cf5 (.node 0x7e134ae5 (.leaf 1279) (.node 0x193c1b (.leaf 1283) (.leaf 1289))) (.node 0x294e36838d1 (.node 0x198cbb (.leaf 1291) (.leaf 1297)) (.node 0x19dde3 (.leaf 1301) (.leaf 1303)))) (.node 0x1a27a1bb128df739839 (.node 0x87bd13a5 (.leaf 1307) (.node 0x1a963f (.leaf 1319) (.leaf 1321))) (.node 0x3153d0b7e05 (.node 0x1b8edf (.leaf 1327) (.leaf 1361)) (.node 0x1ca39b (.leaf 1367) (.leaf 1373))))))))
namespace GoldbachBundlePrivate31
set_option maxRecDepth 30000 in
private theorem valid : tree.valid=true := by decide +kernel
end GoldbachBundlePrivate31
open GoldbachBundlePrivate31
namespace GoldbachBundlePrivate31
private def checkPrime (d : ℕ) := if primeOK d then tree.product % d == 0 else true
end GoldbachBundlePrivate31
namespace GoldbachBundlePrivate31
private theorem cover0 : ∀ j<0, checkPrime j=true := by omega
end GoldbachBundlePrivate31
namespace GoldbachBundlePrivate31
private theorem cover64 : ∀ j<64, checkPrime j=true :=
  append_range checkPrime 0 64 cover0 (by decide +kernel)
end GoldbachBundlePrivate31
namespace GoldbachBundlePrivate31
private theorem cover128 : ∀ j<128, checkPrime j=true :=
  append_range checkPrime 64 64 cover64 (by decide +kernel)
end GoldbachBundlePrivate31
namespace GoldbachBundlePrivate31
private theorem cover192 : ∀ j<192, checkPrime j=true :=
  append_range checkPrime 128 64 cover128 (by decide +kernel)
end GoldbachBundlePrivate31
namespace GoldbachBundlePrivate31
private theorem cover256 : ∀ j<256, checkPrime j=true :=
  append_range checkPrime 192 64 cover192 (by decide +kernel)
end GoldbachBundlePrivate31
namespace GoldbachBundlePrivate31
private theorem cover320 : ∀ j<320, checkPrime j=true :=
  append_range checkPrime 256 64 cover256 (by decide +kernel)
end GoldbachBundlePrivate31
namespace GoldbachBundlePrivate31
private theorem cover384 : ∀ j<384, checkPrime j=true :=
  append_range checkPrime 320 64 cover320 (by decide +kernel)
end GoldbachBundlePrivate31
namespace GoldbachBundlePrivate31
private theorem cover448 : ∀ j<448, checkPrime j=true :=
  append_range checkPrime 384 64 cover384 (by decide +kernel)
end GoldbachBundlePrivate31
namespace GoldbachBundlePrivate31
private theorem cover512 : ∀ j<512, checkPrime j=true :=
  append_range checkPrime 448 64 cover448 (by decide +kernel)
end GoldbachBundlePrivate31
namespace GoldbachBundlePrivate31
private theorem cover576 : ∀ j<576, checkPrime j=true :=
  append_range checkPrime 512 64 cover512 (by decide +kernel)
end GoldbachBundlePrivate31
namespace GoldbachBundlePrivate31
private theorem cover640 : ∀ j<640, checkPrime j=true :=
  append_range checkPrime 576 64 cover576 (by decide +kernel)
end GoldbachBundlePrivate31
namespace GoldbachBundlePrivate31
private theorem cover704 : ∀ j<704, checkPrime j=true :=
  append_range checkPrime 640 64 cover640 (by decide +kernel)
end GoldbachBundlePrivate31
namespace GoldbachBundlePrivate31
private theorem cover768 : ∀ j<768, checkPrime j=true :=
  append_range checkPrime 704 64 cover704 (by decide +kernel)
end GoldbachBundlePrivate31
namespace GoldbachBundlePrivate31
private theorem cover832 : ∀ j<832, checkPrime j=true :=
  append_range checkPrime 768 64 cover768 (by decide +kernel)
end GoldbachBundlePrivate31
namespace GoldbachBundlePrivate31
private theorem cover896 : ∀ j<896, checkPrime j=true :=
  append_range checkPrime 832 64 cover832 (by decide +kernel)
end GoldbachBundlePrivate31
namespace GoldbachBundlePrivate31
private theorem cover960 : ∀ j<960, checkPrime j=true :=
  append_range checkPrime 896 64 cover896 (by decide +kernel)
end GoldbachBundlePrivate31
namespace GoldbachBundlePrivate31
private theorem cover1024 : ∀ j<1024, checkPrime j=true :=
  append_range checkPrime 960 64 cover960 (by decide +kernel)
end GoldbachBundlePrivate31
namespace GoldbachBundlePrivate31
private theorem cover1088 : ∀ j<1088, checkPrime j=true :=
  append_range checkPrime 1024 64 cover1024 (by decide +kernel)
end GoldbachBundlePrivate31
namespace GoldbachBundlePrivate31
private theorem cover1152 : ∀ j<1152, checkPrime j=true :=
  append_range checkPrime 1088 64 cover1088 (by decide +kernel)
end GoldbachBundlePrivate31
namespace GoldbachBundlePrivate31
private theorem cover1216 : ∀ j<1216, checkPrime j=true :=
  append_range checkPrime 1152 64 cover1152 (by decide +kernel)
end GoldbachBundlePrivate31
namespace GoldbachBundlePrivate31
private theorem cover1280 : ∀ j<1280, checkPrime j=true :=
  append_range checkPrime 1216 64 cover1216 (by decide +kernel)
end GoldbachBundlePrivate31
namespace GoldbachBundlePrivate31
private theorem cover1344 : ∀ j<1344, checkPrime j=true :=
  append_range checkPrime 1280 64 cover1280 (by decide +kernel)
end GoldbachBundlePrivate31
namespace GoldbachBundlePrivate31
private theorem cover1380 : ∀ j<1380, checkPrime j=true :=
  append_range checkPrime 1344 36 cover1344 (by decide +kernel)
end GoldbachBundlePrivate31
namespace GoldbachBundlePrivate31
private theorem full : ∀ p≤1379, p.Prime → p∣tree.product := by
  intro p hp prime
  have h := cover1380 p (by omega)
  apply Nat.dvd_iff_mod_eq_zero.mpr
  simpa only [checkPrime,(primeOK_iff p).mpr prime,if_true,beq_iff_eq] using h
end GoldbachBundlePrivate31
def factor := divisor tree
def facts := arithmetic factor 21
theorem factor_spec {d : ℕ} (h : 1<d) (bound : d≤1900000) : (factor d).Prime ∧ factor d ∣ d :=
  divisor_prime valid full h (bound.trans (by decide))
theorem facts_spec {d : ℕ} (h : d ≤ 1900000) : facts d = ((moebius d,d.totient),d.primeFactors.card) :=
  arithmetic_spec factor (fun _ h1 hi => factor_spec h1 hi) h (h.trans (by decide))
def base (bits scale d : ℕ) := weight bits scale d d (facts d).1
theorem base_spec (bits scale d : ℕ) (h : d ≤ 1900000) :
    base bits scale d = integerWeight bits scale d d :=
  weight_spec bits scale d d _ (congrArg Prod.fst (facts_spec h))
end GoldbachArithmetic1900k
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
namespace GoldbachReflectedScore
open Finset GoldbachSparseOracle GoldbachMaskCodes GoldbachPackedMasks
structure Row where
  sign : ℤ
  degree : ℕ
  digits : ℤ
  deriving DecidableEq, Lean.ToExpr
def bias : ℤ := eval% pack radix 32 (fun _ => offset)
theorem bias_eq : bias = pack radix 32 (fun _ => offset) := by decide +kernel
def read (o : Data) (cache : ℕ → ℤ) (e : ℕ) : Row :=
  ⟨(o.pair e).1,o.degree e,bias + cache e⟩
def value (r : Row) (divisor : ℤ) :=
  (r.digits / divisor) % 18446744073709551616 - 9223372036854775807
def charge (r : Row) (divisor : ℤ) (t : ℕ → ℤ) :=
  max 0 (-(r.sign * value r divisor) - t r.degree)
theorem charge_read (o : Data) (cache : ℕ → ℤ) (e i : ℕ) (t : ℕ → ℤ) :
    charge (read o cache e) (radix^i) t =
    max 0 (-((o.pair e).1 * decode (cache e) i) - t (o.degree e)) := by
  simp only [charge,read,value,decode,bias_eq]
  rfl
def total (divisor : ℤ) (t : ℕ → ℤ) : List Row → ℤ
  | [] => 0
  | r :: rs => charge r divisor t + total divisor t rs
theorem summed (o : Data) (cache : ℕ → ℤ) (es : List ℕ) (i : ℕ) (t : ℕ → ℤ) :
    (∑ e ∈ es.toFinset, max 0 (-((o.pair e).1 * decode (cache e) i) - t (o.degree e))) ≤
    total (radix^i) t (es.map (read o cache)) := by
  induction es with
  | nil => simp [total]
  | cons e es ih =>
    simp only [List.toFinset_cons,List.map_cons,total,charge_read]
    by_cases h : e ∈ es.toFinset
    · rw [insert_eq_of_mem h]
      exact ih.trans (le_add_of_nonneg_left (le_max_left _ _))
    · rw [sum_insert h]
      exact add_le_add_right ih _
def checked (scale k : ℕ) (rows : List Row) (base : ℤ) (t : ℕ → ℕ → ℤ) (i : Fin 32) : Bool :=
  let divisor := (18446744073709551616:ℤ)^(i:ℕ)
  decide (((scale:ℤ)+1)+
    ((∑ j ∈ range (k+1), (Nat.choose k j:ℤ) * t i j) + total divisor (t i) rows) ≤
    ((bias + base) / divisor) % 18446744073709551616 - 9223372036854775807)
theorem score (o : Data) (scale k : ℕ) (es : List ℕ) (cache : ℕ → ℤ) (t : ℕ → ℕ → ℤ)
    {rows : List Row} (hr : rows=es.map (read o cache)) (i : Fin 32)
    (yes : checked scale k rows (cache 1) t i=true) :
    o.score scale k es.toFinset cache t i := by
  subst rows
  have h := of_decide_eq_true yes
  change ((scale:ℤ)+1)+(_+total (radix^(i:ℕ)) (t i) (es.map (read o cache))) ≤
    ((bias+cache 1)/radix^(i:ℕ))%radix-offset at h
  rw [bias_eq] at h
  exact (add_le_add_right (add_le_add_right (summed o cache es i (t i)) _) _).trans h
end GoldbachReflectedScore
end

section
namespace GoldbachSignedTail
open Finset ArithmeticFunction GoldbachLossBudget GoldbachClasses GoldbachLargeClasses
namespace GoldbachBundlePrivate34
private theorem weight_nonneg {bits scale A d : ℕ} (hm : moebius d ≤ 0) :
    0 ≤ integerWeight bits scale A d := by
  have l : 0 ≤ lowerWeight bits d := by
    unfold lowerWeight
    dsimp only
    rw [if_pos (neg_nonneg.mpr hm)]
    exact div_nonneg (mul_nonneg (by exact_mod_cast neg_nonneg.mpr hm) (by unfold lowerLog;positivity)) (by positivity)
  apply Int.floor_nonneg.mpr
  apply mul_nonneg (by positivity)
  split
  · exact l
  · exact le_min (le_refl _) l
end GoldbachBundlePrivate34
open GoldbachBundlePrivate34
namespace GoldbachBundlePrivate34
private theorem weight_nonpos {bits scale A d : ℕ} (hm : 0 ≤ moebius d) :
    integerWeight bits scale A d ≤ 0 := by
  have l : lowerWeight bits d ≤ 0 := by
    unfold lowerWeight
    dsimp only
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    apply mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast neg_nonpos.mpr hm)
    split <;> first | unfold lowerLog;positivity | unfold upperLog;positivity
  have arg : (scale:ℚ)*(if d ≤ A then lowerWeight bits d else min 0 (lowerWeight bits d)) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    split
    · exact l
    · exact min_le_left _ _
  simpa [integerWeight] using Int.floor_mono arg
end GoldbachBundlePrivate34
theorem term_nonneg {bits scale A e m : ℕ} (hm : moebius m ≤ 0) :
    0 ≤ moebius e*integerWeight bits scale A (m*e) := by
  by_cases cop : m.Coprime e
  · have val := isMultiplicative_moebius.map_mul_of_coprime cop
    rcases le_total 0 (moebius e) with hp|hn
    · apply mul_nonneg hp
      exact weight_nonneg (val.trans_le (mul_nonpos_of_nonpos_of_nonneg hm hp))
    · apply mul_nonneg_of_nonpos_of_nonpos hn
      exact weight_nonpos ((mul_nonneg_of_nonpos_of_nonpos hm hn).trans_eq val.symm)
  · have z := moebius_eq_zero_of_not_squarefree (cop ∘ Nat.coprime_of_squarefree_mul : ¬Squarefree (m*e))
    have eq : integerWeight bits scale A (m*e)=0 := le_antisymm (weight_nonpos z.ge) (weight_nonneg z.le)
    simp [eq]
theorem single_le_class {bits scale A B e f : ℕ} (hc : e∈classes B) (hf : f∈smallMasks) (cut : B < 15*e) :
    moebius e*integerWeight bits scale A e  ≤  classWeight B f (integerWeight bits scale A) e := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp hc).1).1
  have co := (mem_filter.mp (mem_filter.mp hc).1).2
  obtain ⟨fd,even⟩ := mem_filter.mp hf
  have cp := co.coprime_dvd_right (Nat.mem_divisors.mp fd).1
  have ep : 0 < e := by omega
  have bound := (Nat.div_lt_iff_lt_mul ep).mpr cut
  let T := (Icc 1 (B/e)).filter (fun m => (m*e).Coprime f)
  have one : 1∈T := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,Nat.div_pos hi ep⟩,by simpa using cp⟩
  have table : ∀ m : Fin 15, 1 < (m:ℕ) → Odd (m:ℕ) → moebius (m:ℕ) ≤ 0 := by decide +kernel
  have rest : 0  ≤  ∑m∈T.erase 1, moebius e*integerWeight bits scale A (m*e) := by
    apply sum_nonneg
    intro m hm
    obtain ⟨ne,mem⟩ := mem_erase.mp hm
    obtain ⟨mb,mc⟩ := mem_filter.mp mem
    obtain ⟨ml,mh⟩ := mem_Icc.mp mb
    have odd : Odd m := by
      by_contra! bad
      have ev := Nat.not_odd_iff_even.mp bad
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,dvd_mul_of_dvd_left ev.two_dvd e,even.two_dvd⟩) mc
    apply term_nonneg
    exact table ⟨m,by omega⟩ (by change 1 < m;omega) odd
  rw [classWeight_multiples _ _ _ _ ep,mul_sum]
  change _  ≤  ∑m∈T, moebius e*integerWeight bits scale A (m*e)
  rw [←sum_erase_add T _ one,one_mul]
  omega
theorem uniform {bits scale A B E e f : ℕ} (hc : e∈classes B) (hf : f∈smallMasks)
    (hE : 0 < E) (low : E ≤ e) (cut : B < 15*E) :
    (-(classWeight B f (integerWeight bits scale A) e):ℚ)  ≤
      (scale:ℚ)*upperLog bits B*17^e.primeFactors.card/(16^e.primeFactors.card*E)+1 := by
  have H := single_le_class (bits:=bits) (scale:=scale) (A:=A) hc hf (by omega : B < 15*e)
  have cop := (mem_filter.mp (mem_filter.mp hc).1).2
  have hi := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hc).1).1).2
  have mu : |(moebius e:ℚ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=e))
  calc
    _  ≤  -((moebius e:ℚ)*(integerWeight bits scale A e:ℚ)) := by exact_mod_cast neg_le_neg H
    _  ≤  |(moebius e:ℚ)*(integerWeight bits scale A e:ℚ)| := neg_le_abs _
    _  ≤  1*|(integerWeight bits scale A e:ℚ)| := by rw [abs_mul];gcongr
    _  ≤  _ := by
      simpa using (GoldbachOddTail.at_multiple (bits:=bits) (scale:=scale) (A:=A) cop hE low
        (by decide : 0 < 1) (by simpa using hi : 1*e ≤ B))
theorem off_from_prefix {bits scale A B E J : ℕ} (w : ℕ→ℤ) (S : Finset ℕ)
    (t : Fin 32→ℕ→ℤ) (hE : 0<E) (cut : B<15*E) (cap : B<17^(J+1))
    (hw : ∀d≤B, w d=integerWeight bits scale A d)
    (small : ∀e<E, e∈classes B → e∉S → ∀i : Fin 32, -classWeight B (GoldbachMaskCodes.mask i) w e≤t i e.primeFactors.card)
    (large : ∀i : Fin 32, ∀j, 1≤j → j≤J →
      (scale:ℚ)*upperLog bits B*17^j/(16^j*E)+1 ≤ (t i j:ℚ)) :
    ∀e∈classes B, e∉S → ∀i : Fin 32, -classWeight B (GoldbachMaskCodes.mask i) w e≤t i e.primeFactors.card := by
  intro e hc outside i
  by_cases lt : e<E
  · exact small e lt hc outside i
  have hf : ∀i : Fin 32, GoldbachMaskCodes.mask i∈smallMasks := by decide +kernel
  obtain ⟨low,high⟩ := degree_bounds hc cap
  have bound := (uniform (bits:=bits) (scale:=scale) (A:=A) hc (hf i) hE (by omega) cut).trans
    (large i _ low high)
  have eq : classWeight B (GoldbachMaskCodes.mask i) w e =
      classWeight B (GoldbachMaskCodes.mask i) (integerWeight bits scale A) e := by
    unfold classWeight
    congr 1
    apply sum_congr rfl
    intro d hd
    exact hw d (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).2
  rw [eq]
  exact_mod_cast bound
def allowance (bits scale B E j R : ℕ) : ℚ :=
  ∑ m ∈ (Icc 1 R).filter Odd, (if 0 < moebius m then
    (scale:ℚ)*upperLog bits B*17^j/(16^j*E*m.totient)+1 else 0)
theorem uniform_quotients {bits scale A B E R e f : ℕ} (hc : e∈classes B) (hf : f∈smallMasks)
    (hE : 0 < E) (low : E≤e) (cut : B<(R+1)*E) :
    (-(classWeight B f (integerWeight bits scale A) e):ℚ) ≤
      allowance bits scale B E e.primeFactors.card R := by
  have cop := (mem_filter.mp (mem_filter.mp hc).1).2
  have ep := hE.trans_le low
  have range_lim : B/e < R+1 := (Nat.div_lt_iff_lt_mul ep).mpr
    (cut.trans_le (Nat.mul_le_mul_left _ low))
  have em := (mem_filter.mp hf).2
  let T := (Icc 1 (B/e)).filter (fun m => (m*e).Coprime f)
  have sub : T ⊆ (Icc 1 R).filter Odd := by
    intro m hm
    obtain ⟨h,mc⟩ := mem_filter.mp hm
    have bounds := mem_Icc.mp h
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨bounds.1,by omega⟩,?_⟩
    by_contra! bad
    have ev := Nat.not_odd_iff_even.mp bad
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨2,Nat.prime_two,dvd_mul_of_dvd_left ev.two_dvd e,em.two_dvd⟩) mc
  rw [classWeight_multiples _ _ _ _ ep]
  push_cast
  let w (m : ℕ) : ℚ := integerWeight bits scale A (m*e)
  let loss (m : ℕ) : ℚ := if 0 < moebius m then
    (scale:ℚ)*upperLog bits B*17^e.primeFactors.card/(16^e.primeFactors.card*E*m.totient)+1 else 0
  change -((moebius e:ℚ)*(∑ m∈T,w m))≤_
  rw [mul_sum,←sum_neg_distrib]
  have mu : |(moebius e:ℚ)|≤1 := by exact_mod_cast (abs_moebius_le_one (n:=e))
  calc
    _ ≤ ∑m∈T,loss m := by
      apply sum_le_sum
      intro m hm
      have bounds := mem_Icc.mp (mem_filter.mp hm).1
      by_cases h : 0 < moebius m
      · calc
          _ ≤ |(moebius e:ℚ)*w m| := neg_le_abs _
          _ ≤ 1*|w m| := by rw [abs_mul];gcongr
          _ ≤ _ := by
            simpa [loss,h,w] using (GoldbachOddTail.at_multiple (bits:=bits) (scale:=scale) (A:=A)
              cop hE low bounds.1 ((Nat.le_div_iff_mul_le ep).mp bounds.2))
      · have sign := term_nonneg (bits:=bits) (scale:=scale) (A:=A) (e:=e) (le_of_not_gt h)
        simp only [loss,w,if_neg h]
        exact_mod_cast neg_nonpos.mpr sign
    _ ≤ _ := by
      change _ ≤ ∑m∈(Icc 1 R).filter Odd,loss m
      apply sum_le_sum_of_subset_of_nonneg sub
      intro m _ _
      unfold loss
      split <;> first | unfold upperLog;positivity | rfl
end GoldbachSignedTail
end

section
namespace GoldbachOracleWeights1900k
open Finset ArithmeticFunction GoldbachArithmetic1900k GoldbachIntegerWeights
open GoldbachPackedMasks GoldbachLossBudget
def optional (A d : ℕ) : ℤ :=
  if d ≤ A then base 256 1000000000 d else min 0 (base 256 1000000000 d)
theorem optional_spec {A d : ℕ} (hd : d ≤ 1900000) :
    optional A d = integerWeight 256 1000000000 A d := by
  rw [optional_weight, optional, base_spec _ _ _ hd]
namespace GoldbachBundlePrivate35
private theorem log_bound {d : ℕ} (hd : d ≤ 1900000) (pos : d ≠ 0) :
    Nat.log2 (d ^ 256) < 5377 := by
  have hpow : d^256 ≤ (2^21)^256 := Nat.pow_le_pow_left (by omega : d ≤ 2^21) 256
  apply (Nat.log2_lt (pow_ne_zero _ pos)).mpr
  apply hpow.trans_lt
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (a := 2) (m := 21*256) (n := 5377) (by decide) (by decide)
end GoldbachBundlePrivate35
open GoldbachBundlePrivate35
namespace GoldbachBundlePrivate35
private theorem quotient_abs {a z : ℤ} (hz : 0 < z)
    (lo : -16000000000 * z ≤ a) (hi : a ≤ 16000000000 * z) :
    |a / z| ≤ 16000000000 :=
  abs_le.mpr ⟨(Int.le_ediv_iff_mul_le hz).mpr lo, Int.ediv_le_of_le_mul hz hi⟩
end GoldbachBundlePrivate35
namespace GoldbachBundlePrivate35
private theorem signed_abs (k φ : ℕ) (m : ℤ) (hk : k < 5377) (hp : 1 ≤ φ)
    (hm : m = 0 ∨ m = 1 ∨ m = -1) :
    |(if m = 0 then 0 else
      (1000000000 * -m * (if 0 ≤ -m then k*6931471803 else (k+1)*6931471808 : ℕ)) /
        ((10000000000*256*φ : ℕ) : ℤ) : ℤ)| ≤ 16000000000 := by
  have hk' : (k : ℤ) ≤ 5376 := by exact_mod_cast (show k ≤ 5376 by omega)
  have hp' : (1 : ℤ) ≤ (φ : ℤ) := by exact_mod_cast hp
  have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
  rcases hm with rfl | rfl | rfl
  · rw [if_pos rfl, abs_zero]
    decide
  · rw [if_neg (by decide : (1 : ℤ) ≠ 0), if_neg (by decide : ¬ (0 : ℤ) ≤ -1)]
    push_cast
    apply quotient_abs <;> linarith only [hk', hp', hk0]
  · rw [if_neg (by decide : (-1 : ℤ) ≠ 0), if_pos (by decide : (0 : ℤ) ≤ -(-1))]
    push_cast
    apply quotient_abs <;> linarith only [hk', hp', hk0]
end GoldbachBundlePrivate35
namespace GoldbachBundlePrivate35
private theorem raw_abs {d : ℕ} (hd : d ≤ 1900000) :
    |raw 256 1000000000 d (moebius d) d.totient| ≤ 16000000000 := by
  rcases eq_or_ne d 0 with rfl | pos
  · simp [raw]
  exact signed_abs _ _ _ (log_bound hd pos) (Nat.totient_pos.mpr (Nat.pos_of_ne_zero pos))
    (moebius_eq_or d)
end GoldbachBundlePrivate35
theorem abs_optional {A d : ℕ} (hd : d ≤ 1900000) : |optional A d| ≤ 16000000000 := by
  have hbase : |base 256 1000000000 d| ≤ 16000000000 := by
    simpa [base, weight, facts_spec hd] using raw_abs hd
  unfold optional
  split_ifs
  · exact hbase
  · rw [abs_le] at *
    omega
def oracle (A : ℕ) : GoldbachSparseOracle.Data := ⟨optional A, fun d => (facts d).1, fun d => (facts d).2⟩
theorem mass {B : ℕ} (A e : ℕ) (hB : B ≤ 1900000) (he : 0 < e) :
    ∑ m ∈ Icc 1 (B/e), |(oracle A).weight (m*e)| ≤ 2^61 := by
  apply (mass_le B e he _ (C := 16000000000) (by decide) (fun _ hd => abs_optional (hd.trans hB))).trans
  have bound : (B : ℤ) ≤ 1900000 := by exact_mod_cast hB
  omega
end GoldbachOracleWeights1900k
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
namespace GoldbachWeightView
open GoldbachPackedFacts GoldbachBitPages
def word (bits offset : ℕ) := (bits >>> offset) % 2^32
theorem bit_word (bits offset j : ℕ) :
    (word bits offset).testBit j = (decide (j<32) && bits.testBit (offset+j)) := by
  simp only [word, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
def join (slots a b : ℕ) := (a % 2^(32*slots)) ||| (b <<< (32*slots))
theorem word_join_low (s a b i : ℕ) (hi : i<s) :
    word (join s a b) (32*i) = word a (32*i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<32
  · have h : 32*i+j < 32*s := by omega
    simp only [bit_word,join,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
    simp [hj,h,show ¬32*s≤32*i+j by omega]
  · simp [bit_word,hj]
theorem word_join_high (s a b i : ℕ) :
    word (join s a b) (32*(s+i)) = word b (32*i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<32
  · have h : 32*s ≤ 32*(s+i)+j := by omega
    simp only [bit_word,join,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
    simp [hj,h,not_lt.mpr h,
      show 32*(s+i)+j-32*s=32*i+j by omega]
  · simp [bit_word,hj]
def project : ℕ → ℕ → ℕ
  | 0, raw => word raw 25
  | h+1, raw => join (2^h) (project h raw) (project h (raw >>> (80*2^h)))
theorem project_spec (h raw i : ℕ) (hi : i<2^h) :
    word (project h raw) (32*i) = word raw (80*i+25) := by
  induction h generalizing raw i with
  | zero =>
    have : i=0 := by simpa using hi
    simp [this,project,word]
  | succ h ih =>
    simp only [project]
    by_cases low : i<2^h
    · rw [word_join_low _ _ _ _ low,ih _ _ low]
    · have lt : i-2^h<2^h := by rw [pow_succ] at hi; omega
      have split : 2^h+(i-2^h)=i := by omega
      rw [← split,word_join_high,ih _ _ lt]
      simp only [word,← Nat.shiftRight_add,show 80*2^h+(80*(i-2^h)+25)=80*(2^h+(i-2^h))+25 by omega]
def page (raw : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, start => project 6 (raw start)
  | t+1, start => join (64*2^t) (page raw t start) (page raw t (start+2^t))
theorem page_spec (raw : ℕ → ℕ) (t start k i : ℕ) (hk : k<2^t) (hi : i<64) :
    word (page raw t start) (32*(64*k+i)) = word (raw (start+k)) (80*i+25) := by
  induction t generalizing start k with
  | zero =>
    have k0 : k=0 := by simpa using hk
    simpa [page,k0] using project_spec 6 (raw start) i hi
  | succ t ih =>
    simp only [page]
    by_cases low : k<2^t
    · rw [word_join_low _ _ _ _ (by omega)]
      exact ih start k low
    · have lt : k-2^t<2^t := by rw [pow_succ] at hk; omega
      rw [show 64*k+i=64*2^t+(64*(k-2^t)+i) by omega,word_join_high, ih _ _ lt]
      congr 2
      omega
def make (raw : ℕ → ℕ) (t : ℕ) : ℕ → ℕ → Pages
  | 0, start => .leaf (page raw t (start*2^t))
  | h+1, start => .branch (make raw t h start) (make raw t h (start+2^h))
theorem leaf_make (raw : ℕ → ℕ) (t h start j : ℕ) (hj : j<2^h) :
    leaf h (make raw t h start) j = page raw t ((start+j)*2^t) := by
  induction h generalizing start j with
  | zero =>
    have j0 : j=0 := by simpa using hj
    simp [j0,make,leaf]
  | succ h ih =>
    by_cases low : j<2^h
    · simp [make,leaf,low,ih _ _ low]
    · have lt : j-2^h<2^h := by rw [pow_succ] at hj; omega
      simp [make,leaf,low,ih _ _ lt,show start+2^h+(j-2^h)=start+j by omega]
def check (old new : Pages) (t h j : ℕ) :=
  leaf h new j == page (leaf (h+t) old) t (j*2^t)
def unsigned (new : Pages) (t h d : ℕ) :=
  word (leaf h new (d / 64 / 2^t)) (32*(64*(d / 64 % 2^t) + d%64))
def weight (new : Pages) (t h d : ℕ) : ℤ :=
  (unsigned new t h d : ℤ) - 2147483648
theorem field_word (raw offset : ℕ) :
    word ((raw >>> offset) % 2^80) 25 = word raw (offset+25) := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<32
  · simp only [bit_word,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
    simp [hj,show 25+j<80 by omega,Nat.add_assoc]
  · simp [bit_word,hj]
theorem unsigned_spec (old new : Pages) (t h : ℕ) (cert : ∀ j<2^h, check old new t h j=true)
    (d : ℕ) (hd : d / 64 / 2^t < 2^h) :
    unsigned new t h d = word (slot 64 (h+t) old d) 25 := by
  have pageEq := eq_of_beq (cert _ hd)
  unfold unsigned
  change leaf h new (d/64/2^t) = _ at pageEq
  rw [pageEq,page_spec _ _ _ _ _ (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by decide))]
  rw [show d/64/2^t*2^t+d/64%2^t=d/64 by exact Nat.div_add_mod' _ _]
  exact (field_word _ _).symm
theorem weight_spec (old new : Pages) (t h : ℕ) (cert : ∀ j<2^h, check old new t h j=true)
    (d : ℕ) (hd : d / 64 / 2^t < 2^h) :
    weight new t h d = GoldbachPackedFacts.weight (slot 64 (h+t) old d) := by
  rw [weight,unsigned_spec old new t h cert d hd]
  rfl
def fast (bank : Pages) (size height d : ℕ) : ℤ :=
  ((((leaf height bank (d/size) >>> (32*(d%size))) % 4294967296 : ℕ) : ℤ) - 2147483648)
theorem fast_eq (bank : Pages) (t h d : ℕ) : fast bank (64*2^t) h d = weight bank t h d := by
  have idx := Nat.div_add_mod (d%(64*2^t)) 64
  rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at idx
  unfold fast weight unsigned word
  rw [Nat.div_div_eq_div_mul,idx]
  rfl
end GoldbachWeightView
end

section
namespace GoldbachPrimeCredits
open Finset ArithmeticFunction GoldbachLossBudget GoldbachLargeClasses GoldbachClasses
theorem lowerLog_mono {bits d D : ℕ} (hd : 0 < d) (hi : d ≤ D) :
    lowerLog bits d ≤ lowerLog bits D := by
  have nz : d^bits≠0 := (Nat.pow_pos hd).ne'
  have bq : D^bits≠0 := (Nat.pow_pos (hd.trans_le hi)).ne'
  have exp := (Nat.le_log2 bq).mpr ((Nat.log2_self_le nz).trans (Nat.pow_le_pow_left hi bits))
  unfold lowerLog
  gcongr
theorem loss_le {bits scale A B m e : ℕ} (mp : 0 < m) (ep : 0 < e) (hi : m*e ≤ B) :
    -((moebius e:ℚ)*(integerWeight bits scale A (m*e):ℚ))  ≤
      (scale:ℚ)*upperLog bits B/(m.totient:ℚ)/e.totient+1 := by
  have mpos : (0:ℚ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr mp
  have epos : (0:ℚ) < e.totient := by exact_mod_cast Nat.totient_pos.mpr ep
  have denom : (m.totient:ℚ)*e.totient ≤ (m*e).totient := by
    exact_mod_cast Nat.totient_super_multiplicative m e
  have mu : |(moebius e:ℚ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=e))
  calc
    _  ≤  |(moebius e:ℚ)*(integerWeight bits scale A (m*e):ℚ)| := neg_le_abs _
    _  ≤  1*|(integerWeight bits scale A (m*e):ℚ)| := by rw [abs_mul]; gcongr
    _  ≤  _ := by
      rw [one_mul,div_div]
      refine (abs_integerWeight (Nat.mul_pos mp ep) hi).trans ?_
      apply add_le_add_left
      exact div_le_div_of_nonneg_left (by unfold upperLog; positivity) (mul_pos mpos epos) denom
theorem prime_credit {bits scale A B p e L : ℕ} (hc : e∈classes B) (hp : p.Prime)
    (cop : p.Coprime e) (lp : 0 < L) (low : L ≤ e) (present : p*e ≤ A) :
    (scale:ℚ)*lowerLog bits (p*L)/(p.totient:ℚ)/e.totient-1  ≤
      (moebius e:ℚ)*(integerWeight bits scale A (p*e):ℚ) := by
  have ep := lp.trans_le low
  have logs := lowerLog_mono (bits:=bits) (Nat.mul_pos hp.pos lp) (Nat.mul_le_mul_left p low)
  have high := (logs_le (bits:=bits) (Nat.mul_pos hp.pos lp) (Nat.mul_le_mul_left p low)).1
  have phi := Nat.totient_mul cop
  have m : moebius (p*e) = -moebius e := by
    rw [isMultiplicative_moebius.map_mul_of_coprime cop,moebius_apply_prime hp,neg_one_mul]
  have notzero := (mem_filter.mp hc).2
  have scaleNonneg : (0:ℚ) ≤ scale := by positivity
  have lo (s : ℚ) (hs : lowerLog bits (p*L) ≤ s) :
      (scale:ℚ)*lowerLog bits (p*L)/p.totient/e.totient  ≤  (scale:ℚ)*(s/(p.totient*e.totient)) := by
    rw [div_div,mul_div_assoc]
    gcongr
  rcases moebius_eq_or e with z|z|z
  · exact (notzero z).elim
  · have fl := Int.lt_floor_add_one ((scale:ℚ)*(lowerLog bits (p*e)/(p.totient*e.totient)))
    simp only [integerWeight,if_pos present,lowerWeight,m,z,neg_neg,
      if_true,Int.cast_one,one_mul,phi,Nat.cast_mul]
    rw [if_pos (by decide : (0:ℤ) ≤ 1)]
    linarith only [fl,lo _ logs]
  · have fl := Int.floor_le ((scale:ℚ)*(-(upperLog bits (p*e))/(p.totient*e.totient)))
    simp only [integerWeight,if_pos present,lowerWeight,m,z,neg_neg,Int.reduceNeg,Int.reduceLE,
      if_false,Int.cast_neg,Int.cast_one,neg_one_mul,phi,Nat.cast_mul]
    have hi := lo _ high
    simp only [neg_div,mul_neg] at fl ⊢
    linarith only [fl,hi]
def small : Finset ℕ := {3,5,7,11,13}
def admittedPrimes (f K : ℕ) := small.filter (fun p => p ≤ K ∧ p.Coprime f)
def harmful (f R : ℕ) := (Icc 1 R).filter (fun m => Odd m ∧ m.Coprime f ∧ 0 < moebius m)
def coefficient (bits B L f R K : ℕ) : ℚ :=
  (∑ m∈harmful f R, upperLog bits B/m.totient) -
  ∑ p∈admittedPrimes f K, lowerLog bits (p*L)/p.totient
def allowance (bits scale B L f j R K : ℕ) : ℚ :=
  ((scale:ℚ)*max 0 (coefficient bits B L f R K))*17^j/(16^j*L) +
  ((harmful f R).card+(admittedPrimes f K).card : ℕ)
theorem scaled_uniform {bits scale A B L U R K e f : ℕ} (hc : e∈classes B) (hf : f∈smallMasks)
    (hAB : A ≤ B) (lp : 0 < L) (low : L ≤ e) (high : e ≤ U) (cut : B < (R+1)*L)
    (present : K*U ≤ A) :
    (-(classWeight B f (integerWeight bits scale A) e):ℚ) ≤
      (scale:ℚ)/e.totient*coefficient bits B L f R K +
      ((harmful f R).card+(admittedPrimes f K).card : ℕ) := by
  classical
  let T := (Icc 1 (B/e)).filter (fun m => (m*e).Coprime f)
  let G := admittedPrimes f K
  let P := harmful f R
  let u (m : ℕ) : ℚ := -((moebius e:ℚ)*(integerWeight bits scale A (m*e):ℚ))
  let c : ℚ := (scale:ℚ)/e.totient
  let bval (m : ℕ) : ℚ := upperLog bits B/m.totient
  let gval (p : ℕ) : ℚ := lowerLog bits (p*L)/p.totient
  have ep := lp.trans_le low
  have ec : e.Coprime 30030 := (mem_filter.mp (mem_filter.mp hc).1).2
  obtain ⟨fd,even⟩ := mem_filter.mp hf
  have ef := ec.coprime_dvd_right (Nat.mem_divisors.mp fd).1
  have smallFacts : ∀p∈small, p.Prime ∧ p∣30030 := by decide +kernel
  have data {p : ℕ} (pg : p∈G) : p.Prime ∧ p.Coprime e ∧ p.Coprime f ∧ p*e ≤ A := by
    obtain ⟨ps,pk,pf⟩ := mem_filter.mp pg
    obtain ⟨prime,dvd⟩ := smallFacts p ps
    exact ⟨prime,(ec.coprime_dvd_right dvd).symm,pf,(Nat.mul_le_mul pk high).trans present⟩
  have gs : G ⊆ T := by
    intro p pg
    obtain ⟨prime,pe,pf,available⟩ := data pg
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨prime.pos,(Nat.le_div_iff_mul_le ep).mpr (available.trans hAB)⟩,pf.mul_left ef⟩
  have range_lim : B/e < R+1 := (Nat.div_lt_iff_lt_mul ep).mpr (cut.trans_le (Nat.mul_le_mul_left _ low))
  have ps : ((T\G).filter (fun m => 0 < moebius m)) ⊆ P := by
    intro m hm
    obtain ⟨rg,mu⟩ := mem_filter.mp hm
    obtain ⟨interval,mc⟩ := mem_filter.mp (mem_sdiff.mp rg).1
    obtain ⟨mp,bound⟩ := mem_Icc.mp interval
    have odd : Odd m := by
      by_contra! notodd
      have ev := Nat.not_odd_iff_even.mp notodd
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨2,Nat.prime_two,dvd_mul_of_dvd_left ev.two_dvd e,even.two_dvd⟩) mc
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨mp,by omega⟩,odd,(Nat.coprime_mul_iff_left.mp mc).1,mu⟩
  have rest : ∑m∈T\G,u m ≤ ∑m∈P,(c*bval m+1) := by
    calc
      _ ≤ ∑m∈(T\G).filter (fun m=>0 < moebius m),(c*bval m+1) := by
        rw [sum_filter]
        apply sum_le_sum
        intro m hm
        obtain ⟨hD,_⟩ := mem_filter.mp (mem_sdiff.mp hm).1
        obtain ⟨mp,div⟩ := mem_Icc.mp hD
        by_cases mu : 0 < moebius m
        · rw [if_pos mu]
          calc
            _ ≤ (scale:ℚ)*upperLog bits B/m.totient/e.totient+1 :=
              loss_le mp ep ((Nat.le_div_iff_mul_le ep).mp div)
            _ = _ := by dsimp [c,bval];ring
        · rw [if_neg mu]
          dsimp [u]
          exact_mod_cast neg_nonpos.mpr (GoldbachSignedTail.term_nonneg (bits:=bits) (scale:=scale) (A:=A)
            (e:=e) (le_of_not_gt mu))
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg ps
        intro m _ _
        dsimp [c,bval]
        unfold upperLog
        positivity
  have good : ∑p∈G,u p ≤ ∑p∈G,(-(c*gval p)+1) := by
    apply sum_le_sum
    intro p pg
    obtain ⟨prime,pe,_,bound⟩ := data pg
    have credit:=prime_credit (bits:=bits) (scale:=scale) hc prime pe lp low bound
    dsimp [u,c,gval]
    rw [show (scale:ℚ)/e.totient*(lowerLog bits (p*L)/p.totient)=
        (scale:ℚ)*lowerLog bits (p*L)/p.totient/e.totient by ring]
    linarith only [credit]
  rw [classWeight_multiples _ _ _ _ ep]
  push_cast
  change -((moebius e:ℚ)*∑m∈T,(integerWeight bits scale A (m*e):ℚ)) ≤ _
  rw [mul_sum,←sum_neg_distrib]
  change ∑m∈T,u m ≤ _
  rw [←sum_sdiff gs]
  apply (add_le_add rest good).trans
  change _ ≤ c*((∑m∈P,bval m)-(∑p∈G,gval p))+_
  simp only [sum_add_distrib,←mul_sum,sum_neg_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.cast_add]
  dsimp only [P,G]
  push_cast
  linarith only
theorem uniform {bits scale A B L U R K e f : ℕ} (hc : e∈classes B) (hf : f∈smallMasks)
    (hAB : A ≤ B) (lp : 0 < L) (low : L ≤ e) (high : e ≤ U) (cut : B < (R+1)*L)
    (present : K*U ≤ A) :
    (-(classWeight B f (integerWeight bits scale A) e):ℚ) ≤
      allowance bits scale B L f e.primeFactors.card R K := by
  let j := e.primeFactors.card
  let c := coefficient bits B L f R K
  have ep : (0:ℚ)<e.totient := by exact_mod_cast Nat.totient_pos.mpr (lp.trans_le low)
  have den : (0:ℚ)<16^j*L := by positivity
  have ratio : (16:ℚ)^j*L ≤ 17^j*e.totient := by
    exact_mod_cast (Nat.mul_le_mul_left (16^j) low).trans (totient_class (mem_filter.mp (mem_filter.mp hc).1).2)
  have q : (scale:ℚ)/e.totient*c ≤ (scale:ℚ)*max 0 c*17^j/(16^j*L) := by
    calc
      _ ≤ (scale:ℚ)/e.totient*max 0 c := mul_le_mul_of_nonneg_left (le_max_right ..) (by positivity)
      _ = (scale:ℚ)*max 0 c/e.totient := by ring
      _ ≤ _ := by
        apply (div_le_div_iff₀ ep den).mpr
        have h := mul_le_mul_of_nonneg_left ratio (show 0 ≤ (scale:ℚ)*max 0 c by positivity)
        linarith only [h]
  exact (scaled_uniform hc hf hAB lp low high cut present).trans (add_le_add_left q _)
structure Segment where
  lo : ℕ
  hi : ℕ
  quotients : ℕ
  primes : ℕ
deriving DecidableEq
def covers : List Segment → ℕ → ℕ → Bool
  | [],start,finish => decide (finish < start)
  | r::rs,start,finish => decide (r.lo ≤ start ∧ start ≤ r.hi) && covers rs (r.hi+1) finish
theorem exists_segment {rs : List Segment} {first last e : ℕ} (hc : covers rs first last=true)
    (lo : first ≤ e) (hi : e ≤ last) : ∃r∈rs, r.lo ≤ e ∧ e ≤ r.hi := by
  induction rs generalizing first with
  | nil =>
    have h : last < first := of_decide_eq_true hc
    omega
  | cons r rs ih =>
    change (decide (r.lo ≤ first ∧ first ≤ r.hi) && covers rs (r.hi+1) last) = true at hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨left,right⟩ := hc
    obtain ⟨rlo,_⟩ := of_decide_eq_true left
    by_cases inside : e ≤ r.hi
    · exact ⟨r,List.mem_cons_self,rlo.trans lo,inside⟩
    · obtain ⟨s,mem,bds⟩ := ih right (by omega)
      exact ⟨s,List.mem_cons_of_mem _ mem,bds⟩
def admissible (A B : ℕ) (s : Segment) : Prop :=
  0 < s.lo ∧ B < (s.quotients+1)*s.lo ∧ s.primes*s.hi ≤ A
instance (A B : ℕ) (s : Segment) : Decidable (admissible A B s) := by unfold admissible;infer_instance
def thresholdTest (bits scale B f J : ℕ) (t : ℕ→ℤ) (rs : List Segment) : Bool :=
  rs.all (fun s => (List.range (J+1)).all (fun j => decide
    (j=0 ∨ allowance bits scale B s.lo f j s.quotients s.primes ≤ (t j:ℚ))))
theorem off_from_segments {bits scale A B E J : ℕ} (w : ℕ→ℤ) (S : Finset ℕ)
    (t : Fin 32→ℕ→ℤ) (rs : List Segment) (hAB : A ≤ B) (cap : B < 17^(J+1))
    (hw : ∀d ≤ B, w d=integerWeight bits scale A d)
    (cover : covers rs E B=true) (valid : ∀s∈rs,admissible A B s)
    (tests : ∀i : Fin 32,thresholdTest bits scale B (GoldbachMaskCodes.mask i) J (t i) rs=true)
    (small : ∀e < E, e∈classes B → e∉S → ∀i : Fin 32, -classWeight B (GoldbachMaskCodes.mask i) w e ≤ t i e.primeFactors.card) :
    ∀e∈classes B,e∉S → ∀i : Fin 32,-classWeight B (GoldbachMaskCodes.mask i) w e ≤ t i e.primeFactors.card := by
  intro e hc outside i
  by_cases lt : e < E
  · exact small e lt hc outside i
  have masks : ∀i : Fin 32,GoldbachMaskCodes.mask i∈smallMasks := by decide +kernel
  have hi := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hc).1).1).2
  obtain ⟨s,ss,left,right⟩ := exists_segment cover (le_of_not_gt lt) hi
  obtain ⟨lp,cut,pr⟩ := valid s ss
  obtain ⟨jlo,jhi⟩ := degree_bounds hc cap
  have ok := List.all_eq_true.mp (List.all_eq_true.mp (tests i) s ss) e.primeFactors.card
    (List.mem_range.mpr (by omega))
  have numeric := (of_decide_eq_true ok).resolve_left (by omega)
  have bnd := (uniform (bits:=bits) (scale:=scale) hc (masks i) hAB lp left right cut pr).trans numeric
  have eq : classWeight B (GoldbachMaskCodes.mask i) w e = classWeight B (GoldbachMaskCodes.mask i) (integerWeight bits scale A) e := by
    unfold classWeight
    congr 1
    apply sum_congr rfl
    intro d hd
    exact hw d (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).2
  rw [eq]
  exact_mod_cast bnd
end GoldbachPrimeCredits
end

section
namespace GoldbachSparseOracle.Data
open Finset ArithmeticFunction GoldbachPackedMasks GoldbachLaneGuard GoldbachMaskCodes
open GoldbachLossBudget GoldbachFiniteRows GoldbachClasses GoldbachCutoff
variable (o : Data)
theorem certify_by_tail {A B E k L bits scale : ℕ} (S : Finset ℕ) (flag : ℕ→Bool) (cache T : ℕ→ℤ) (t : ℕ→ℕ→ℤ) (bias : ℤ)
    (loB : 1≤B) (hL : 1≤L) (hs : 0<scale) (hb : 0<bits)
    (weightOK : ∀ d≤B, o.weight d=integerWeight bits scale A d)
    (pairOK : ∀ d≤B, o.pair d=(moebius d,d.totient))
    (degreeOK : ∀ d≤B, o.degree d=d.primeFactors.card)
    (mass : ∀ e, 0<e → ∑ m ∈ Icc 1 (B/e), |o.weight (m*e)| ≤ 2^61)
    (budget : nBound B ≤ 2*(firstPrimes L).prod id) (card : (firstPrimes L).card-1=k)
    (ht : ∀ i j, 0≤t i j ∧ t i j≤2^61)
    (thresholds : ∀ j : Fin 8, T j=pack radix 32 (fun i => t i j))
    (hbias : bias=pack radix 32 (fun _=>midpoint))
    (hE : 1<E) (hEB : E≤B)
    (off : (∀e<E, e∈classes B → e∉S → ∀i : Fin 32,
      -classWeight B (mask i) o.weight e ≤ t i e.primeFactors.card) →
      ∀e∈classes B, e∉S → ∀i : Fin 32, -classWeight B (mask i) o.weight e ≤ t i e.primeFactors.card)
    (onS : ∀ e ∈ S, flag e=true ∧ e<E) (baseFlag : flag 1=true) (base : o.multiples B 1=cache 1)
    (cells : ∀ e<E, o.checkCell B S flag cache T bias e=true)
    (scores : ∀ i : Fin 32, o.score scale k S cache t i)
    (n : ℕ) (hn : 50000<n) (he : Even n) (lo : A≤cutoff n) (hi : cutoff n≤B) :
    1<GoldbachMiddle.mainTerm n := by
  have cell {e : ℕ} (inC : e∈classes B) (below : e<E) :
      if flag e=true then e∈S ∧ o.multiples B e=cache e
      else o.degree e<8 ∧ full (bias+(o.pair e).1*o.multiples B e+T (o.degree e))=true := by
    have mem := mem_Icc.mp (mem_filter.mp (mem_filter.mp inC).1).1
    have tag := GoldbachFactorDegrees.kind_on_classes o.pair o.degree pairOK degreeOK (le_refl B) inC
    change o.tag e = e.primeFactors.card+1 at tag
    have c := cells e below
    simp only [checkCell,if_neg (show ¬ (e=1 ∨ o.tag e=0) by omega)] at c
    split <;> rename_i f <;> simpa [f] using c
  let limited (e : ℕ) := if e<E then flag e else false
  have baseFlag' : limited 1=true := by simp [limited,hE,baseFlag]
  apply GoldbachSparseMasks.band_even (bits:=bits) (scale:=scale) o.weight (o.value B limited cache) S (fun i => t i)
    loB hL hs hb budget card weightOK
    (fun e ep => (mass e ep).trans (by decide)) (fun i j => (ht i j).1) _ _ _ n hn he lo hi
  · intro e ec
    change o.multiples B e = o.value B limited cache e
    rcases ec with rfl|inC
    · simpa only [value,baseFlag',if_true] using base
    · by_cases lt : e<E
      · have ch := cell inC lt
        simp only [value,limited,if_pos lt]
        split <;> rename_i f
        · rw [if_pos f] at ch; exact ch.2
        · rfl
      · simp [value,limited,lt]
  · apply off
    intro e lt inC out i
    have c := cell inC lt
    have f : ¬ flag e=true := by
      intro h
      rw [if_pos h] at c
      exact out c.1
    rw [if_neg f] at c
    have mem := mem_Icc.mp (mem_filter.mp (mem_filter.mp inC).1).1
    have exactPair := pairOK e mem.2
    have exactDeg := degreeOK e mem.2
    rw [exactPair] at c
    rw [←exactDeg]
    apply row_no_charge (by omega) o.weight (o.multiples B e) (T (o.degree e)) (fun l => t l (o.degree e))
      (mass e (by omega)) rfl (fun j _ => ht j _) (thresholds ⟨_,c.1⟩) _ i
    simpa only [←hbias] using c.2
  · intro i
    have eq (e : ℕ) (es : e∈S) :
        max 0 (-(moebius e*decode (o.value B limited cache e) i)-t i e.primeFactors.card) =
        max 0 (-((o.pair e).1*decode (cache e) i)-t i (o.degree e)) := by
      obtain ⟨flagged,lt⟩ := onS e es
      have ee := lt.le.trans hEB
      simp only [value,limited,if_pos lt,flagged,if_true,pairOK e ee,degreeOK e ee]
    rw [sum_congr rfl eq,show o.value B limited cache 1=cache 1 from if_pos baseFlag']
    exact scores i
theorem certify_signed_prefix {A B E J k L bits scale : ℕ} (S : Finset ℕ) (flag : ℕ→Bool) (cache T : ℕ→ℤ) (t : ℕ→ℕ→ℤ) (bias : ℤ)
    (loB : 1≤B) (hL : 1≤L) (hs : 0<scale) (hb : 0<bits)
    (weightOK : ∀ d≤B, o.weight d=integerWeight bits scale A d)
    (pairOK : ∀ d≤B, o.pair d=(moebius d,d.totient))
    (degreeOK : ∀ d≤B, o.degree d=d.primeFactors.card)
    (mass : ∀ e, 0<e → ∑ m ∈ Icc 1 (B/e), |o.weight (m*e)| ≤ 2^61)
    (budget : nBound B ≤ 2*(firstPrimes L).prod id) (card : (firstPrimes L).card-1=k)
    (ht : ∀ i j, 0≤t i j ∧ t i j≤2^61)
    (thresholds : ∀ j : Fin 8, T j=pack radix 32 (fun i => t i j))
    (hbias : bias=pack radix 32 (fun _=>midpoint))
    (hE : 1<E) (hEB : E≤B) (cut : B<15*E) (cap : B<17^(J+1))
    (large : ∀i : Fin 32, ∀j, 1≤j → j≤J →
      (scale:ℚ)*upperLog bits B*17^j/(16^j*E)+1 ≤ (t i j:ℚ))
    (onS : ∀ e ∈ S, flag e=true ∧ e<E) (baseFlag : flag 1=true) (base : o.multiples B 1=cache 1)
    (cells : ∀ e<E, o.checkCell B S flag cache T bias e=true)
    (scores : ∀ i : Fin 32, o.score scale k S cache t i)
    (n : ℕ) (hn : 50000<n) (he : Even n) (lo : A≤cutoff n) (hi : cutoff n≤B) :
    1<GoldbachMiddle.mainTerm n := by
  exact o.certify_by_tail S flag cache T t bias loB hL hs hb weightOK pairOK degreeOK mass
    budget card ht thresholds hbias hE hEB
    (fun small => GoldbachSignedTail.off_from_prefix o.weight S (fun i=>t i) (by omega) cut cap weightOK small large)
    onS baseFlag base cells scores n hn he lo hi
theorem certify_quotient_prefix {A B E J R k L bits scale : ℕ} (S : Finset ℕ) (flag : ℕ→Bool) (cache T : ℕ→ℤ) (t : ℕ→ℕ→ℤ) (bias : ℤ)
    (loB : 1≤B) (hL : 1≤L) (hs : 0<scale) (hb : 0<bits)
    (weightOK : ∀ d≤B, o.weight d=integerWeight bits scale A d)
    (pairOK : ∀ d≤B, o.pair d=(moebius d,d.totient))
    (degreeOK : ∀ d≤B, o.degree d=d.primeFactors.card)
    (mass : ∀ e, 0<e → ∑ m ∈ Icc 1 (B/e), |o.weight (m*e)| ≤ 2^61)
    (budget : nBound B ≤ 2*(firstPrimes L).prod id) (card : (firstPrimes L).card-1=k)
    (ht : ∀ i j, 0≤t i j ∧ t i j≤2^61)
    (thresholds : ∀ j : Fin 8, T j=pack radix 32 (fun i => t i j))
    (hbias : bias=pack radix 32 (fun _=>midpoint))
    (hE : 1<E) (hEB : E≤B) (cut : B<(R+1)*E) (cap : B<17^(J+1))
    (large : ∀i : Fin 32, ∀j, 1≤j → j≤J →
      GoldbachSignedTail.allowance bits scale B E j R ≤ (t i j:ℚ))
    (onS : ∀ e ∈ S, flag e=true ∧ e<E) (baseFlag : flag 1=true) (base : o.multiples B 1=cache 1)
    (cells : ∀ e<E, o.checkCell B S flag cache T bias e=true)
    (scores : ∀ i : Fin 32, o.score scale k S cache t i)
    (n : ℕ) (hn : 50000<n) (he : Even n) (lo : A≤cutoff n) (hi : cutoff n≤B) :
    1<GoldbachMiddle.mainTerm n := by
  apply o.certify_by_tail S flag cache T t bias loB hL hs hb weightOK pairOK degreeOK mass
    budget card ht thresholds hbias hE hEB _ onS baseFlag base cells scores n hn he lo hi
  intro small e hc outside i
  by_cases below : e<E
  · exact small e below hc outside i
  have masks : ∀i : Fin 32, mask i ∈ smallMasks := by decide +kernel
  obtain ⟨low,high⟩ := GoldbachLargeClasses.degree_bounds hc cap
  have loss := (GoldbachSignedTail.uniform_quotients (bits:=bits) (scale:=scale) (A:=A)
    hc (masks i) (by omega : 0<E) (by omega) cut).trans (large i _ low high)
  have eq : classWeight B (mask i) o.weight e = classWeight B (mask i) (integerWeight bits scale A) e := by
    unfold classWeight
    congr 1
    apply sum_congr rfl
    intro d hd
    exact weightOK d (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).2
  rw [eq]
  exact_mod_cast loss
theorem certify_prefix {A B E J k L bits scale : ℕ} (S : Finset ℕ) (flag : ℕ→Bool) (cache T : ℕ→ℤ) (t : ℕ→ℕ→ℤ) (bias : ℤ)
    (loB : 1≤B) (hL : 1≤L) (hs : 0<scale) (hb : 0<bits)
    (weightOK : ∀ d≤B, o.weight d=integerWeight bits scale A d)
    (pairOK : ∀ d≤B, o.pair d=(moebius d,d.totient))
    (degreeOK : ∀ d≤B, o.degree d=d.primeFactors.card)
    (mass : ∀ e, 0<e → ∑ m ∈ Icc 1 (B/e), |o.weight (m*e)| ≤ 2^61)
    (budget : nBound B ≤ 2*(firstPrimes L).prod id) (card : (firstPrimes L).card-1=k)
    (ht : ∀ i j, 0≤t i j ∧ t i j≤2^61)
    (thresholds : ∀ j : Fin 8, T j=pack radix 32 (fun i => t i j))
    (hbias : bias=pack radix 32 (fun _=>midpoint))
    (hE : 1<E) (hEB : E≤B) (cut : B<3*E) (cap : B<17^(J+1))
    (large : ∀i : Fin 32, ∀j, 1≤j → j≤J →
      (scale:ℚ)*upperLog bits B*17^j/(16^j*E)+1 ≤ (t i j:ℚ))
    (onS : ∀ e ∈ S, flag e=true ∧ e<E) (baseFlag : flag 1=true) (base : o.multiples B 1=cache 1)
    (cells : ∀ e<E, o.checkCell B S flag cache T bias e=true)
    (scores : ∀ i : Fin 32, o.score scale k S cache t i)
    (n : ℕ) (hn : 50000<n) (he : Even n) (lo : A≤cutoff n) (hi : cutoff n≤B) :
    1<GoldbachMiddle.mainTerm n := by
  exact o.certify_signed_prefix S flag cache T t bias loB hL hs hb weightOK pairOK degreeOK mass
    budget card ht thresholds hbias hE hEB (by omega) cap large onS baseFlag base cells scores n hn he lo hi
end GoldbachSparseOracle.Data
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
namespace GoldbachSWARWeights
open GoldbachWeightView GoldbachPackedFacts GoldbachPackedCheck GoldbachBitPages
namespace GoldbachBundlePrivate41
private def masks : Array ℕ := #[0xffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff000000000000ffffffff,0xffffffffffffffff000000000000000000000000ffffffffffffffff000000000000000000000000ffffffffffffffff000000000000000000000000ffffffffffffffff000000000000000000000000ffffffffffffffff000000000000000000000000ffffffffffffffff000000000000000000000000ffffffffffffffff000000000000000000000000ffffffffffffffff000000000000000000000000ffffffffffffffff000000000000000000000000ffffffffffffffff000000000000000000000000ffffffffffffffff000000000000000000000000ffffffffffffffff000000000000000000000000ffffffffffffffff000000000000000000000000ffffffffffffffff000000000000000000000000ffffffffffffffff000000000000000000000000ffffffffffffffff000000000000000000000000ffffffffffffffff000000000000000000000000ffffffffffffffff000000000000000000000000ffffffffffffffff000000000000000000000000ffffffffffffffff000000000000000000000000ffffffffffffffff000000000000000000000000ffffffffffffffff000000000000000000000000ffffffffffffffff000000000000000000000000ffffffffffffffff000000000000000000000000ffffffffffffffff000000000000000000000000ffffffffffffffff000000000000000000000000ffffffffffffffff000000000000000000000000ffffffffffffffff000000000000000000000000ffffffffffffffff000000000000000000000000ffffffffffffffff000000000000000000000000ffffffffffffffff000000000000000000000000ffffffffffffffff,0xffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]
end GoldbachBundlePrivate41
open GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private def mask (d : ℕ) := masks[d]?.getD 0
end GoldbachBundlePrivate41
def convert : ℕ → ℕ → ℕ
  | 0, raw => (raw >>> 25) &&& mask 0
  | d+1, raw => withNat (convert d raw) (fun x => (x ||| (x >>> (48*2^d))) &&& mask (d+1))
namespace GoldbachBundlePrivate41
private inductive Origin where
  | blank
  | one (j : ℕ)
  | many
  deriving DecidableEq
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private def merge : Origin → Origin → Origin
  | .blank, b => b
  | a, .blank => a
  | _,_ => .many
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private def origin : ℕ → ℕ → Origin
  | 0,i => if (mask 0).testBit i then .one (25+i) else .blank
  | d+1,i => if (mask (d+1)).testBit i then merge (origin d i) (origin d (48*2^d+i)) else .blank
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private def Reflects (raw : ℕ) (val : Bool) : Origin → Prop
  | .blank => val=false
  | .one j => val=raw.testBit j
  | .many => True
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem merge_ok (raw : ℕ) (a b : Bool) (s t : Origin)
    (ha : Reflects raw a s) (hb : Reflects raw b t) : Reflects raw (a||b) (merge s t) := by
  cases s <;> cases t <;> simp_all [Reflects,merge]
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem reflects (d raw i : ℕ) : Reflects raw ((convert d raw).testBit i) (origin d i) := by
  induction d generalizing i with
  | zero =>
    simp only [convert,origin,Nat.testBit_and,Nat.testBit_shiftRight]
    split <;> rename_i h <;> simp [Reflects,h]
  | succ d ih =>
    simp only [convert,withNat_eq,origin,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftRight]
    split
    · rename_i hit
      simp only [hit,Bool.and_true]
      exact merge_ok raw _ _ _ _ (ih _) (ih _)
    · rename_i miss
      simp [Reflects,miss]
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private def validBit (u : ℕ) : Bool := decide (origin 6 u = .one (80*(u/32)+25+u%32))
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits0 : ∀i<0, validBit i=true := by omega
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits64 : ∀i<64, validBit i=true := GoldbachIntegerWeights.append_range validBit 0 64 bits0 (by decide +kernel)
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits128 : ∀i<128, validBit i=true := GoldbachIntegerWeights.append_range validBit 64 64 bits64 (by decide +kernel)
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits192 : ∀i<192, validBit i=true := GoldbachIntegerWeights.append_range validBit 128 64 bits128 (by decide +kernel)
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits256 : ∀i<256, validBit i=true := GoldbachIntegerWeights.append_range validBit 192 64 bits192 (by decide +kernel)
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits320 : ∀i<320, validBit i=true := GoldbachIntegerWeights.append_range validBit 256 64 bits256 (by decide +kernel)
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits384 : ∀i<384, validBit i=true := GoldbachIntegerWeights.append_range validBit 320 64 bits320 (by decide +kernel)
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits448 : ∀i<448, validBit i=true := GoldbachIntegerWeights.append_range validBit 384 64 bits384 (by decide +kernel)
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits512 : ∀i<512, validBit i=true := GoldbachIntegerWeights.append_range validBit 448 64 bits448 (by decide +kernel)
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits576 : ∀i<576, validBit i=true := GoldbachIntegerWeights.append_range validBit 512 64 bits512 (by decide +kernel)
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits640 : ∀i<640, validBit i=true := GoldbachIntegerWeights.append_range validBit 576 64 bits576 (by decide +kernel)
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits704 : ∀i<704, validBit i=true := GoldbachIntegerWeights.append_range validBit 640 64 bits640 (by decide +kernel)
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits768 : ∀i<768, validBit i=true := GoldbachIntegerWeights.append_range validBit 704 64 bits704 (by decide +kernel)
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits832 : ∀i<832, validBit i=true := GoldbachIntegerWeights.append_range validBit 768 64 bits768 (by decide +kernel)
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits896 : ∀i<896, validBit i=true := GoldbachIntegerWeights.append_range validBit 832 64 bits832 (by decide +kernel)
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits960 : ∀i<960, validBit i=true := GoldbachIntegerWeights.append_range validBit 896 64 bits896 (by decide +kernel)
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits1024 : ∀i<1024, validBit i=true := GoldbachIntegerWeights.append_range validBit 960 64 bits960 (by decide +kernel)
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits1088 : ∀i<1088, validBit i=true := GoldbachIntegerWeights.append_range validBit 1024 64 bits1024 (by decide +kernel)
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits1152 : ∀i<1152, validBit i=true := GoldbachIntegerWeights.append_range validBit 1088 64 bits1088 (by decide +kernel)
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits1216 : ∀i<1216, validBit i=true := GoldbachIntegerWeights.append_range validBit 1152 64 bits1152 (by decide +kernel)
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits1280 : ∀i<1280, validBit i=true := GoldbachIntegerWeights.append_range validBit 1216 64 bits1216 (by decide +kernel)
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits1344 : ∀i<1344, validBit i=true := GoldbachIntegerWeights.append_range validBit 1280 64 bits1280 (by decide +kernel)
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits1408 : ∀i<1408, validBit i=true := GoldbachIntegerWeights.append_range validBit 1344 64 bits1344 (by decide +kernel)
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits1472 : ∀i<1472, validBit i=true := GoldbachIntegerWeights.append_range validBit 1408 64 bits1408 (by decide +kernel)
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits1536 : ∀i<1536, validBit i=true := GoldbachIntegerWeights.append_range validBit 1472 64 bits1472 (by decide +kernel)
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits1600 : ∀i<1600, validBit i=true := GoldbachIntegerWeights.append_range validBit 1536 64 bits1536 (by decide +kernel)
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits1664 : ∀i<1664, validBit i=true := GoldbachIntegerWeights.append_range validBit 1600 64 bits1600 (by decide +kernel)
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits1728 : ∀i<1728, validBit i=true := GoldbachIntegerWeights.append_range validBit 1664 64 bits1664 (by decide +kernel)
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits1792 : ∀i<1792, validBit i=true := GoldbachIntegerWeights.append_range validBit 1728 64 bits1728 (by decide +kernel)
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits1856 : ∀i<1856, validBit i=true := GoldbachIntegerWeights.append_range validBit 1792 64 bits1792 (by decide +kernel)
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits1920 : ∀i<1920, validBit i=true := GoldbachIntegerWeights.append_range validBit 1856 64 bits1856 (by decide +kernel)
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits1984 : ∀i<1984, validBit i=true := GoldbachIntegerWeights.append_range validBit 1920 64 bits1920 (by decide +kernel)
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem bits2048 : ∀i<2048, validBit i=true := GoldbachIntegerWeights.append_range validBit 1984 64 bits1984 (by decide +kernel)
end GoldbachBundlePrivate41
theorem word_spec (raw i : ℕ) (hi : i<64) : word (convert 6 raw) (32*i)=word raw (80*i+25) := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j<32
  · have o := of_decide_eq_true (bits2048 (32*i+j) (by omega))
    change origin 6 (32*i+j) = .one (80*((32*i+j)/32)+25+(32*i+j)%32) at o
    have h := reflects 6 raw (32*i+j)
    rw [o] at h
    simp only [Reflects] at h
    simp only [bit_word,hj,decide_true,Bool.true_and]
    simpa only [show (32*i+j)/32=i by omega,show (32*i+j)%32=j by omega] using h
  · simp [bit_word,hj]
namespace GoldbachBundlePrivate41
private theorem project_out (h raw j : ℕ) (lo : 32*2^h≤j) : (project h raw).testBit j=false := by
  induction h generalizing raw j with
  | zero =>
    have hj : ¬j<32 := by simpa using lo
    simp [project,bit_word,hj]
  | succ h ih =>
    rw [pow_succ] at lo
    have lower : ¬j<32*2^h := by omega
    have upper : 32*2^h≤j-32*2^h := by omega
    simp only [project,GoldbachWeightView.join,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
    simp [lower,ih _ _ upper]
end GoldbachBundlePrivate41
namespace GoldbachBundlePrivate41
private theorem convert_out (raw j : ℕ) (lo : 2048≤j) : (convert 6 raw).testBit j=false := by
  have mask_eq : mask 6=2^2048-1 := by decide +kernel
  have masklt : mask 6 < 2^j := lt_of_lt_of_le (by rw [mask_eq]; omega) (Nat.pow_le_pow_right (by decide) lo)
  change (withNat (convert 5 raw) (fun x => (x ||| (x >>> (48*2^5))) &&& mask 6)).testBit j=false
  rw [withNat_eq]
  simp only [Nat.testBit_and,Nat.testBit_lt_two_pow masklt,Bool.and_false]
end GoldbachBundlePrivate41
theorem convert_eq (raw : ℕ) : convert 6 raw = project 6 raw := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hi : j<2048
  · have small : j/32 <64 := by omega
    have eq := congrArg (fun z : ℕ => z.testBit (j%32))
      ((word_spec raw (j/32) small).trans (project_spec 6 raw (j/32) small).symm)
    change (word (convert 6 raw) (32*(j/32))).testBit (j%32) =
      (word (project 6 raw) (32*(j/32))).testBit (j%32) at eq
    simpa only [bit_word,show j%32<32 by omega,decide_true,Bool.true_and,Nat.div_add_mod] using eq
  · rw [convert_out _ _ (by omega),project_out _ _ _ (by omega)]
def fastPage (raw : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, start => convert 6 (raw start)
  | t+1,start => GoldbachWeightView.join (64*2^t) (fastPage raw t start) (fastPage raw t (start+2^t))
theorem fastPage_eq (raw : ℕ → ℕ) (t start : ℕ) : fastPage raw t start = page raw t start := by
  induction t generalizing start with
  | zero => exact convert_eq _
  | succ _ ih => simp only [fastPage,page,ih]
def fastCheck (old new : Pages) (t h j : ℕ) :=
  leaf h new j == fastPage (leaf (h+t) old) t (j*2^t)
theorem checked {old new : Pages} {t h j : ℕ} (ok : fastCheck old new t h j=true) :
    check old new t h j=true := by
  simpa only [fastCheck,check,fastPage_eq] using ok
end GoldbachSWARWeights
end

section
namespace GoldbachThirdCreditBounds524287
open GoldbachThirdBandParameters524287 GoldbachPrimeCredits GoldbachMaskCodes
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def segments0 : List Segment := [⟨13556,18074,19,13⟩,⟨18075,19399,14,13⟩,⟨19400,22927,13,11⟩,⟨22928,36028,11,7⟩,⟨36029,50439,7,5⟩,⟨50440,84066,5,3⟩,⟨84067,271113,3,0⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem cover0 : covers segments0 13556 band0.B = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem valid0 : ∀s∈segments0, admissible band0.A band0.B s := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem large0 : ∀i : Fin 32, thresholdTest 256 1000000000 band0.B (mask i) 4 (band0.threshold i) segments0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def segments1 : List Segment := [⟨12144,13878,23,13⟩,⟨13879,19429,20,13⟩,⟨19430,20854,14,13⟩,⟨20855,24646,13,11⟩,⟨24647,38730,11,7⟩,⟨38731,54222,7,5⟩,⟨54223,90371,5,3⟩,⟨90372,291446,3,0⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem cover1 : covers segments1 12144 band1.B = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem valid1 : ∀s∈segments1, admissible band1.A band1.B s := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem large1 : ∀i : Fin 32, thresholdTest 256 1000000000 band1.B (mask i) 4 (band1.threshold i) segments1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def segments2 : List Segment := [⟨13055,14919,23,13⟩,⟨14920,20886,20,13⟩,⟨20887,22418,14,13⟩,⟨22419,26495,13,11⟩,⟨26496,41635,11,7⟩,⟨41636,58289,7,5⟩,⟨58290,97148,5,3⟩,⟨97149,313304,3,0⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem cover2 : covers segments2 13055 band2.B = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem valid2 : ∀s∈segments2, admissible band2.A band2.B s := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem large2 : ∀i : Fin 32, thresholdTest 256 1000000000 band2.B (mask i) 4 (band2.threshold i) segments2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def segments3 : List Segment := [⟨14034,16038,23,13⟩,⟨16039,22453,20,13⟩,⟨22454,24100,14,13⟩,⟨24101,28482,13,11⟩,⟨28483,44757,11,7⟩,⟨44758,62660,7,5⟩,⟨62661,104434,5,3⟩,⟨104435,336801,3,0⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem cover3 : covers segments3 14034 band3.B = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem valid3 : ∀s∈segments3, admissible band3.A band3.B s := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem large3 : ∀i : Fin 32, thresholdTest 256 1000000000 band3.B (mask i) 4 (band3.threshold i) segments3 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def segments4 : List Segment := [⟨15086,17241,23,13⟩,⟨17242,24137,20,13⟩,⟨24138,25907,14,13⟩,⟨25908,30618,13,11⟩,⟨30619,48114,11,7⟩,⟨48115,67360,7,5⟩,⟨67361,112267,5,3⟩,⟨112268,362061,3,0⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem cover4 : covers segments4 15086 band4.B = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem valid4 : ∀s∈segments4, admissible band4.A band4.B s := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem large4 : ∀i : Fin 32, thresholdTest 256 1000000000 band4.B (mask i) 4 (band4.threshold i) segments4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def segments5 : List Segment := [⟨16218,18534,23,13⟩,⟨18535,25947,20,13⟩,⟨25948,27850,14,13⟩,⟨27851,32914,13,11⟩,⟨32915,51723,11,7⟩,⟨51724,72412,7,5⟩,⟨72413,120687,5,3⟩,⟨120688,389215,3,0⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem cover5 : covers segments5 16218 band5.B = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem valid5 : ∀s∈segments5, admissible band5.A band5.B s := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem large5 : ∀i : Fin 32, thresholdTest 256 1000000000 band5.B (mask i) 4 (band5.threshold i) segments5 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def segments6 : List Segment := [⟨17434,19924,23,13⟩,⟨19925,27893,20,13⟩,⟨27894,29939,14,13⟩,⟨29940,35383,13,11⟩,⟨35384,55602,11,7⟩,⟨55603,77843,7,5⟩,⟨77844,129738,5,3⟩,⟨129739,418405,3,0⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem cover6 : covers segments6 17434 band6.B = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem valid6 : ∀s∈segments6, admissible band6.A band6.B s := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem large6 : ∀i : Fin 32, thresholdTest 256 1000000000 band6.B (mask i) 4 (band6.threshold i) segments6 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def segments7 : List Segment := [⟨18742,21418,23,13⟩,⟨21419,29985,20,13⟩,⟨29986,32185,14,13⟩,⟨32186,38036,13,11⟩,⟨38037,59772,11,7⟩,⟨59773,83681,7,5⟩,⟨83682,139468,5,3⟩,⟨139469,449785,3,0⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem cover7 : covers segments7 18742 band7.B = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem valid7 : ∀s∈segments7, admissible band7.A band7.B s := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem large7 : ∀i : Fin 32, thresholdTest 256 1000000000 band7.B (mask i) 4 (band7.threshold i) segments7 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def segments8 : List Segment := [⟨16118,23024,29,13⟩,⟨23025,32234,20,13⟩,⟨32235,34598,14,13⟩,⟨34599,40889,13,11⟩,⟨40890,64255,11,7⟩,⟨64256,89957,7,5⟩,⟨89958,149928,5,3⟩,⟨149929,483518,3,0⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem cover8 : covers segments8 16118 band8.B = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem valid8 : ∀s∈segments8, admissible band8.A band8.B s := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem large8 : ∀i : Fin 32, thresholdTest 256 1000000000 band8.B (mask i) 4 (band8.threshold i) segments8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
def segments9 : List Segment := [⟨26215,34952,19,13⟩,⟨34953,37193,14,13⟩,⟨37194,43956,14,11⟩,⟨43957,69074,11,7⟩,⟨69075,96703,7,5⟩,⟨96704,161172,5,3⟩,⟨161173,524287,3,0⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem cover9 : covers segments9 26215 band9.B = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem valid9 : ∀s∈segments9, admissible band9.A band9.B s := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem large9 : ∀i : Fin 32, thresholdTest 256 1000000000 band9.B (mask i) 4 (band9.threshold i) segments9 = true := by decide +kernel
end GoldbachThirdCreditBounds524287
end

section
namespace GoldbachSparseOracle.Data
open Finset ArithmeticFunction GoldbachPackedMasks GoldbachLaneGuard GoldbachMaskCodes
open GoldbachLossBudget GoldbachFiniteRows GoldbachClasses GoldbachCutoff
variable (o : Data)
theorem certify_credit_prefix {A B E J k L bits scale : ℕ} {segments : List GoldbachPrimeCredits.Segment} (S : Finset ℕ) (flag : ℕ→Bool) (cache T : ℕ→ℤ) (t : ℕ→ℕ→ℤ) (bias : ℤ)
    (loB : 1≤B) (hL : 1≤L) (hs : 0<scale) (hb : 0<bits)
    (weightOK : ∀ d≤B, o.weight d=integerWeight bits scale A d)
    (pairOK : ∀ d≤B, o.pair d=(moebius d,d.totient))
    (degreeOK : ∀ d≤B, o.degree d=d.primeFactors.card)
    (mass : ∀ e, 0<e → ∑ m ∈ Icc 1 (B/e), |o.weight (m*e)| ≤ 2^61)
    (budget : nBound B ≤ 2*(firstPrimes L).prod id) (card : (firstPrimes L).card-1=k)
    (ht : ∀ i j, 0≤t i j ∧ t i j≤2^61)
    (thresholds : ∀ j : Fin 8, T j=pack radix 32 (fun i => t i j))
    (hbias : bias=pack radix 32 (fun _=>midpoint))
    (hE : 1<E) (hEB : E≤B) (hAB : A≤B) (cap : B<17^(J+1))
    (cover : GoldbachPrimeCredits.covers segments E B=true)
    (valid : ∀s∈segments,GoldbachPrimeCredits.admissible A B s)
    (large : ∀i : Fin 32,GoldbachPrimeCredits.thresholdTest bits scale B (mask i) J (t i) segments=true)
    (onS : ∀ e ∈ S, flag e=true ∧ e<E) (baseFlag : flag 1=true) (base : o.multiples B 1=cache 1)
    (cells : ∀ e<E, o.checkCell B S flag cache T bias e=true)
    (scores : ∀ i : Fin 32, o.score scale k S cache t i)
    (n : ℕ) (hn : 50000<n) (he : Even n) (lo : A≤cutoff n) (hi : cutoff n≤B) :
    1<GoldbachMiddle.mainTerm n := by
  exact o.certify_by_tail S flag cache T t bias loB hL hs hb weightOK pairOK degreeOK mass
    budget card ht thresholds hbias hE hEB
    (GoldbachPrimeCredits.off_from_segments o.weight S (fun i=>t i) segments hAB cap weightOK cover valid large)
    onS baseFlag base cells scores n hn he lo hi
end GoldbachSparseOracle.Data
end

section
namespace GoldbachSparseOracle.Data
open GoldbachPackedMasks GoldbachMaskCodes GoldbachLaneGuard
def oddMultiples (o : Data) (B e : ℕ) : ℤ :=
  scan (fun j => let m:=2*j-1; o.weight (m*e)*lookup m) ((B/e+1)/2) 0 0
theorem multiples_eq_odd (o : Data) {e : ℕ} (he : e.Coprime 30030) (B : ℕ) :
    o.multiples B e=o.oddMultiples B e :=
  GoldbachOddRows.odd_multiples o.weight he _
def oddCell (o : Data) (B : ℕ) (S : Finset ℕ) (flag : ℕ→Bool) (cache T : ℕ→ℤ) (bias : ℤ) (e : ℕ) : Bool :=
  if e=1 ∨ o.tag e=0 then true else if flag e then
    decide (e∈S ∧ o.oddMultiples B e=cache e)
  else decide (o.degree e<8 ∧ full (bias+(o.pair e).1*o.oddMultiples B e+T (o.degree e))=true)
theorem checkCell_eq_odd (o : Data) (B : ℕ) (S : Finset ℕ) (flag : ℕ→Bool) (cache T : ℕ→ℤ) (bias : ℤ) (e : ℕ) :
    o.checkCell B S flag cache T bias e = o.oddCell B S flag cache T bias e := by
  unfold checkCell oddCell
  split_ifs with skip flagged
  · rfl
  all_goals
    have hc : e.Coprime 30030 := by
      by_contra bad
      exact skip (Or.inr (by simp [tag,GoldbachFactorDegrees.kind,bad]))
    rw [multiples_eq_odd o hc]
end GoldbachSparseOracle.Data
end

section
namespace GoldbachSquarefreePacked
open GoldbachPackedCheck GoldbachPackedFacts GoldbachOddPackedCheck
def inactive (_ z : ℕ) := (weight z == 0) && ((pair z).1 == 0)
def flagWord (page : ℕ) := (GoldbachSquarefree1048575.bits >>> (page*64)) % 2^64
def pageTest (height page : ℕ) (bank : GoldbachBitPages.Pages) :=
  withNat (flagWord page) fun bits => oddLeaf (fun n => !(bits.testBit (n%64))) height page bank inactive
namespace GoldbachBundlePrivate45
private theorem flag_bit (n : ℕ) :
    (flagWord (n/64)).testBit (n%64) = GoldbachSquarefree1048575.bits.testBit n := by
  rw [flagWord, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [show n%64<64 by omega, show n/64*64+n%64=n by omega]
end GoldbachBundlePrivate45
open GoldbachBundlePrivate45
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
namespace GoldbachIncrementalOracle
open GoldbachSparseOracle GoldbachIncrementalPacked GoldbachOddAdvance GoldbachMaskCodes Finset
theorem full_congr {B e : ℕ} (ep : 0<e) {w u : ℕ→ℤ} (h : ∀d≤B, w d=u d) :
    full w lookup B e=full u lookup B e := by
  apply scan_congr_on
  intro m hm
  have mlo := (mem_Icc.mp hm).2
  unfold term
  rw [h _ ((Nat.le_div_iff_mul_le ep).mp (by simpa using mlo))]
theorem checkpoint (o : Data) (canonical w : ℕ→ℤ) {A B e : ℕ} (hAB : A≤B) (ep : 0<e)
    (cop : e.Coprime 30030) (hw : ∀d≤B, w d=canonical d)
    (optionalOK : ∀d≤B, o.weight d=optional A w d) {z : ℤ}
    (prior : full canonical lookup A e=z) :
    step w e (count B e-count A e) (count A e) (z,z) =
      (full canonical lookup B e,o.oddMultiples B e) := by
  have old := (full_congr ep (fun d hd => hw d (hd.trans hAB))).trans prior
  rw [step_spec w hAB ep cop old,full_congr ep hw]
  have same : full o.weight lookup B e=full (optional A w) lookup B e := full_congr ep optionalOK
  have convert : full o.weight lookup B e=o.oddMultiples B e := o.multiples_eq_odd cop B
  rw [←same,convert]
theorem recoverRow (o : Data) (canonical w : ℕ→ℤ) {A B e : ℕ} (hAB : A≤B) (ep : 0<e)
    (cop : e.Coprime 30030) (hw : ∀d≤B, w d=canonical d)
    (optionalOK : ∀d≤B, o.weight d=optional A w d) {z : ℤ} (row : o.oddMultiples B e=z) :
    full canonical lookup B e = z +
      GoldbachPackedMasks.scan (fun j => let m:=2*j-1; max 0 (w (m*e))*lookup m)
        (count B e-count A e) (count A e) 0 := by
  rw [←full_congr ep hw,recover w hAB ep cop,←full_congr ep optionalOK]
  have conv : full o.weight lookup B e=o.oddMultiples B e := o.multiples_eq_odd cop B
  rw [conv,row]
theorem canonical_step (canonical w : ℕ→ℤ) {A B e : ℕ} (hAB : A≤B) (ep : 0<e)
    (cop : e.Coprime 30030) (hw : ∀d≤B, w d=canonical d) {z : ℤ}
    (prior : full canonical lookup A e=z) :
    step w e (count B e-count A e) (count A e) (z,z) =
      (full canonical lookup B e,full (optional A canonical) lookup B e) := by
  have old := (full_congr ep (fun d hd => hw d (hd.trans hAB))).trans prior
  have clip : ∀d≤B,optional A w d=optional A canonical d := by
    intro d hd
    unfold GoldbachIncrementalPacked.optional
    rw [hw d hd]
  rw [step_spec w hAB ep cop old,full_congr ep hw,full_congr ep clip]
theorem useClipped (o : Data) {bits scale A B e : ℕ} (ep : 0<e) (cop : e.Coprime 30030)
    (hw : ∀d≤B,o.weight d=GoldbachLossBudget.integerWeight bits scale A d) {z : ℤ}
    (h : full (optional A (fun d => GoldbachLossBudget.integerWeight bits scale d d)) lookup B e=z) :
    o.oddMultiples B e=z := by
  have clip : ∀d≤B,o.weight d=optional A (fun d => GoldbachLossBudget.integerWeight bits scale d d) d := by
    intro d hd
    rw [hw d hd,GoldbachIntegerWeights.optional_weight]
    rfl
  have cv : full o.weight lookup B e=o.oddMultiples B e := o.multiples_eq_odd cop B
  rw [←cv,full_congr ep clip,h]
end GoldbachIncrementalOracle
end

section
namespace GoldbachSparseBlocks
open GoldbachSparseOracle GoldbachLaneGuard
def indexBits : List ℕ → ℕ
  | [] => 0
  | i::is => (2^i) ||| indexBits is
theorem bit_iff_mem (xs : List ℕ) (j : ℕ) : (indexBits xs).testBit j=true ↔ j∈xs := by
  induction xs with
  | nil => simp [indexBits]
  | cons x xs ih =>
    rw [indexBits,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    tauto
def except (bits : ℕ) (test : ℕ→Bool) (e : ℕ) : Bool :=
  if bits.testBit e then true else test e
theorem restore {test : ℕ→Bool} {bits E : ℕ} {xs : List ℕ} (eq : indexBits xs=bits)
    (special : ∀e∈xs, test e=true) (rest : ∀e<E, except bits test e=true) :
    ∀e<E, test e=true := by
  intro e hi
  by_cases mem : bits.testBit e=true
  · rw [←eq] at mem
    exact special e ((bit_iff_mem xs e).mp mem)
  · simpa [except,mem] using rest e hi
theorem consFacts {P : ℕ→Prop} {a : ℕ} {xs : List ℕ} (h : P a) (rest : ∀x∈xs,P x) :
    ∀x∈a::xs,P x := List.forall_mem_cons.mpr ⟨h,rest⟩
theorem nilFacts {P : ℕ→Prop} : ∀x∈([] : List ℕ),P x := by simp
def cellValue (o : Data) (S : Finset ℕ) (flag : ℕ→Bool) (cache T : ℕ→ℤ) (bias : ℤ)
    (e : ℕ) (v : ℤ) : Bool :=
  if e=1 ∨ o.tag e=0 then true else if flag e then
    decide (e∈S ∧ v=cache e)
  else decide (o.degree e<8 ∧ full (bias+(o.pair e).1*v+T (o.degree e))=true)
theorem oddCell_checked {o : Data} {B e : ℕ} {S : Finset ℕ} {flag : ℕ→Bool}
    {cache T : ℕ→ℤ} {bias z : ℤ} (row : o.oddMultiples B e=z)
    (test : cellValue o S flag cache T bias e z=true) :
    o.oddCell B S flag cache T bias e=true := by
  change cellValue o S flag cache T bias e (o.oddMultiples B e)=true
  rwa [row]
end GoldbachSparseBlocks
end

section
namespace GoldbachSelectedArithmetic524287
open GoldbachPackedFacts GoldbachPackedCheck
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
def bank : GoldbachBitPages.Pages := eval% generate 64 13 0
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
def data := slot 64 13 bank
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def page (j : ℕ) := GoldbachSquarefreePacked.pageTest 13 j bank
end GoldbachBundlePrivate48
open GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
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
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b0len256 : Covered page 0 256 := join 128 block0 block128
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b256len256 : Covered page 256 256 := join 128 block256 block384
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b512len256 : Covered page 512 256 := join 128 block512 block640
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b768len256 : Covered page 768 256 := join 128 block768 block896
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b1024len256 : Covered page 1024 256 := join 128 block1024 block1152
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b1280len256 : Covered page 1280 256 := join 128 block1280 block1408
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b1536len256 : Covered page 1536 256 := join 128 block1536 block1664
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b1792len256 : Covered page 1792 256 := join 128 block1792 block1920
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b2048len256 : Covered page 2048 256 := join 128 block2048 block2176
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b2304len256 : Covered page 2304 256 := join 128 block2304 block2432
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b2560len256 : Covered page 2560 256 := join 128 block2560 block2688
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b2816len256 : Covered page 2816 256 := join 128 block2816 block2944
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b3072len256 : Covered page 3072 256 := join 128 block3072 block3200
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b3328len256 : Covered page 3328 256 := join 128 block3328 block3456
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b3584len256 : Covered page 3584 256 := join 128 block3584 block3712
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b3840len256 : Covered page 3840 256 := join 128 block3840 block3968
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b4096len256 : Covered page 4096 256 := join 128 block4096 block4224
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b4352len256 : Covered page 4352 256 := join 128 block4352 block4480
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b4608len256 : Covered page 4608 256 := join 128 block4608 block4736
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b4864len256 : Covered page 4864 256 := join 128 block4864 block4992
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b5120len256 : Covered page 5120 256 := join 128 block5120 block5248
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b5376len256 : Covered page 5376 256 := join 128 block5376 block5504
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b5632len256 : Covered page 5632 256 := join 128 block5632 block5760
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b5888len256 : Covered page 5888 256 := join 128 block5888 block6016
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b6144len256 : Covered page 6144 256 := join 128 block6144 block6272
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b6400len256 : Covered page 6400 256 := join 128 block6400 block6528
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b6656len256 : Covered page 6656 256 := join 128 block6656 block6784
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b6912len256 : Covered page 6912 256 := join 128 block6912 block7040
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b7168len256 : Covered page 7168 256 := join 128 block7168 block7296
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b7424len256 : Covered page 7424 256 := join 128 block7424 block7552
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b7680len256 : Covered page 7680 256 := join 128 block7680 block7808
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b7936len256 : Covered page 7936 256 := join 128 block7936 block8064
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b0len512 : Covered page 0 512 := join 256 b0len256 b256len256
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b512len512 : Covered page 512 512 := join 256 b512len256 b768len256
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b1024len512 : Covered page 1024 512 := join 256 b1024len256 b1280len256
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b1536len512 : Covered page 1536 512 := join 256 b1536len256 b1792len256
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b2048len512 : Covered page 2048 512 := join 256 b2048len256 b2304len256
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b2560len512 : Covered page 2560 512 := join 256 b2560len256 b2816len256
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b3072len512 : Covered page 3072 512 := join 256 b3072len256 b3328len256
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b3584len512 : Covered page 3584 512 := join 256 b3584len256 b3840len256
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b4096len512 : Covered page 4096 512 := join 256 b4096len256 b4352len256
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b4608len512 : Covered page 4608 512 := join 256 b4608len256 b4864len256
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b5120len512 : Covered page 5120 512 := join 256 b5120len256 b5376len256
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b5632len512 : Covered page 5632 512 := join 256 b5632len256 b5888len256
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b6144len512 : Covered page 6144 512 := join 256 b6144len256 b6400len256
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b6656len512 : Covered page 6656 512 := join 256 b6656len256 b6912len256
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b7168len512 : Covered page 7168 512 := join 256 b7168len256 b7424len256
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b7680len512 : Covered page 7680 512 := join 256 b7680len256 b7936len256
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b0len1024 : Covered page 0 1024 := join 512 b0len512 b512len512
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b1024len1024 : Covered page 1024 1024 := join 512 b1024len512 b1536len512
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b2048len1024 : Covered page 2048 1024 := join 512 b2048len512 b2560len512
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b3072len1024 : Covered page 3072 1024 := join 512 b3072len512 b3584len512
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b4096len1024 : Covered page 4096 1024 := join 512 b4096len512 b4608len512
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b5120len1024 : Covered page 5120 1024 := join 512 b5120len512 b5632len512
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b6144len1024 : Covered page 6144 1024 := join 512 b6144len512 b6656len512
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b7168len1024 : Covered page 7168 1024 := join 512 b7168len512 b7680len512
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b0len2048 : Covered page 0 2048 := join 1024 b0len1024 b1024len1024
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b2048len2048 : Covered page 2048 2048 := join 1024 b2048len1024 b3072len1024
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b4096len2048 : Covered page 4096 2048 := join 1024 b4096len1024 b5120len1024
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b6144len2048 : Covered page 6144 2048 := join 1024 b6144len1024 b7168len1024
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b0len4096 : Covered page 0 4096 := join 2048 b0len2048 b2048len2048
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b4096len4096 : Covered page 4096 4096 := join 2048 b4096len2048 b6144len2048
end GoldbachBundlePrivate48
namespace GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b0len8192 : Covered page 0 8192 := join 4096 b0len4096 b4096len4096
end GoldbachBundlePrivate48
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem facts {d : ℕ} (hd : d ≤ 524287) (odd : Odd d) :
    (pair (data d)).1 = ArithmeticFunction.moebius d ∧
    weight (data d) = GoldbachIntegerWeights.raw 256 1000000000 d (ArithmeticFunction.moebius d) d.totient ∧
    (Squarefree d → (pair (data d)).2 = d.totient ∧ degree (data d) = d.primeFactors.card) :=
  GoldbachSquarefreePacked.data (pages:=8192) (height:=13) bank (by decide) b0len8192 (by omega) odd
end GoldbachSelectedArithmetic524287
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
namespace GoldbachReflectedRowBank
open GoldbachOddAdvance GoldbachIncrementalPacked GoldbachMaskCodes
inductive Bank where
  | leaf (value : ℤ × ℤ)
  | node (low high : Bank)
  deriving Lean.ToExpr
def create (f : ℕ → ℤ × ℤ) : ℕ → ℕ → Bank
  | 0, offset => .leaf (f offset)
  | h+1, offset => .node (create f h offset) (create f h (offset+2^h))
def get : ℕ → Bank → ℕ → ℤ × ℤ
  | _, .leaf value, _ => value
  | 0, .node _ _, _ => (0,0)
  | h+1, .node low high, e => if e < 2^h then get h low e else get h high (e-2^h)
def Valid (w : ℕ → ℤ) (active : ℕ → Bool) (A B E : ℕ) (rows : ℕ → ℤ × ℤ) : Prop :=
  ∀ e < E, active e = true →
    (full w lookup B e, full (optional A w) lookup B e) = rows e
def before (w : ℕ → ℤ) (old : ℕ → ℤ × ℤ) (A limit e : ℕ) :=
  if e < limit then (old e).1 else (step w e (count A e) 0 (0,0)).1
def compute (w : ℕ → ℤ) (old : ℕ → ℤ × ℤ) (A B limit e : ℕ) :=
  let start := before w old A limit e
  step w e (count B e-count A e) (count A e) (start,start)
def agrees (w : ℕ → ℤ) (old rows : ℕ → ℤ × ℤ) (active : ℕ → Bool) (A B limit e : ℕ) : Bool :=
  if active e then rows e == compute w old A B limit e else true
namespace GoldbachBundlePrivate50
private theorem fresh (w : ℕ → ℤ) (e A : ℕ) (ep : 0<e) (hc : e.Coprime 30030) :
    (step w e (count A e) 0 (0,0)).1 = full w lookup A e := by
  have seed : full w lookup 0 e = 0 := by simp [full,GoldbachPackedMasks.scan]
  have h := step_spec w (A:=0) (B:=A) (by omega) ep hc seed
  simpa [count] using congrArg Prod.fst h
end GoldbachBundlePrivate50
open GoldbachBundlePrivate50
theorem promote (w : ℕ → ℤ) (active : ℕ → Bool) (old rows : ℕ → ℤ × ℤ)
    {prior A B E limit : ℕ} (hAB : A≤B)
    (domain : ∀ e, active e = true → 0<e ∧ e.Coprime 30030)
    (previous : Valid w active prior A limit old)
    (checked : ∀ e < E, agrees w old rows active A B limit e=true) :
    Valid w active A B E rows := by
  intro e he yes
  obtain ⟨ep,cop⟩ := domain e yes
  have seed : full w lookup A e=before w old A limit e := by
    by_cases pre : e<limit
    · simpa [before,pre] using congrArg Prod.fst (previous e pre yes)
    · simpa [before,pre] using (fresh w e A ep cop).symm
  have cell := checked e he
  simp only [agrees,yes,if_true,beq_iff_eq,compute,step_spec w hAB ep cop seed] at cell
  exact cell.symm
end GoldbachReflectedRowBank
end

section
namespace GoldbachWeightView524287T6Fast
open GoldbachPackedFacts GoldbachBitPages GoldbachWeightView
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private abbrev old := GoldbachSelectedArithmetic524287.bank
end GoldbachBundlePrivate51
open GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def bank : Pages := eval% make (leaf 13 old) 6 7 0
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private def good := GoldbachSWARWeights.fastCheck old bank 6 7
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p0 : ∀ j<0, good j=true := by omega
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p4 : ∀ j<4, good j=true :=
  GoldbachIntegerWeights.append_range good 0 4 p0 (by decide +kernel)
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p8 : ∀ j<8, good j=true :=
  GoldbachIntegerWeights.append_range good 4 4 p4 (by decide +kernel)
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p12 : ∀ j<12, good j=true :=
  GoldbachIntegerWeights.append_range good 8 4 p8 (by decide +kernel)
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p16 : ∀ j<16, good j=true :=
  GoldbachIntegerWeights.append_range good 12 4 p12 (by decide +kernel)
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p20 : ∀ j<20, good j=true :=
  GoldbachIntegerWeights.append_range good 16 4 p16 (by decide +kernel)
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p24 : ∀ j<24, good j=true :=
  GoldbachIntegerWeights.append_range good 20 4 p20 (by decide +kernel)
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p28 : ∀ j<28, good j=true :=
  GoldbachIntegerWeights.append_range good 24 4 p24 (by decide +kernel)
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p32 : ∀ j<32, good j=true :=
  GoldbachIntegerWeights.append_range good 28 4 p28 (by decide +kernel)
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p36 : ∀ j<36, good j=true :=
  GoldbachIntegerWeights.append_range good 32 4 p32 (by decide +kernel)
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p40 : ∀ j<40, good j=true :=
  GoldbachIntegerWeights.append_range good 36 4 p36 (by decide +kernel)
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p44 : ∀ j<44, good j=true :=
  GoldbachIntegerWeights.append_range good 40 4 p40 (by decide +kernel)
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p48 : ∀ j<48, good j=true :=
  GoldbachIntegerWeights.append_range good 44 4 p44 (by decide +kernel)
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p52 : ∀ j<52, good j=true :=
  GoldbachIntegerWeights.append_range good 48 4 p48 (by decide +kernel)
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p56 : ∀ j<56, good j=true :=
  GoldbachIntegerWeights.append_range good 52 4 p52 (by decide +kernel)
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p60 : ∀ j<60, good j=true :=
  GoldbachIntegerWeights.append_range good 56 4 p56 (by decide +kernel)
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p64 : ∀ j<64, good j=true :=
  GoldbachIntegerWeights.append_range good 60 4 p60 (by decide +kernel)
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p68 : ∀ j<68, good j=true :=
  GoldbachIntegerWeights.append_range good 64 4 p64 (by decide +kernel)
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p72 : ∀ j<72, good j=true :=
  GoldbachIntegerWeights.append_range good 68 4 p68 (by decide +kernel)
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p76 : ∀ j<76, good j=true :=
  GoldbachIntegerWeights.append_range good 72 4 p72 (by decide +kernel)
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p80 : ∀ j<80, good j=true :=
  GoldbachIntegerWeights.append_range good 76 4 p76 (by decide +kernel)
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p84 : ∀ j<84, good j=true :=
  GoldbachIntegerWeights.append_range good 80 4 p80 (by decide +kernel)
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p88 : ∀ j<88, good j=true :=
  GoldbachIntegerWeights.append_range good 84 4 p84 (by decide +kernel)
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p92 : ∀ j<92, good j=true :=
  GoldbachIntegerWeights.append_range good 88 4 p88 (by decide +kernel)
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p96 : ∀ j<96, good j=true :=
  GoldbachIntegerWeights.append_range good 92 4 p92 (by decide +kernel)
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p100 : ∀ j<100, good j=true :=
  GoldbachIntegerWeights.append_range good 96 4 p96 (by decide +kernel)
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p104 : ∀ j<104, good j=true :=
  GoldbachIntegerWeights.append_range good 100 4 p100 (by decide +kernel)
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p108 : ∀ j<108, good j=true :=
  GoldbachIntegerWeights.append_range good 104 4 p104 (by decide +kernel)
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p112 : ∀ j<112, good j=true :=
  GoldbachIntegerWeights.append_range good 108 4 p108 (by decide +kernel)
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p116 : ∀ j<116, good j=true :=
  GoldbachIntegerWeights.append_range good 112 4 p112 (by decide +kernel)
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p120 : ∀ j<120, good j=true :=
  GoldbachIntegerWeights.append_range good 116 4 p116 (by decide +kernel)
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p124 : ∀ j<124, good j=true :=
  GoldbachIntegerWeights.append_range good 120 4 p120 (by decide +kernel)
end GoldbachBundlePrivate51
namespace GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem p128 : ∀ j<128, good j=true :=
  GoldbachIntegerWeights.append_range good 124 4 p124 (by decide +kernel)
end GoldbachBundlePrivate51
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def weight (d : ℕ) := GoldbachWeightView.fast bank 4096 7 d
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem weight_spec (d : ℕ) (hd : d≤524287) : weight d = GoldbachPackedFacts.weight (GoldbachSelectedArithmetic524287.data d) :=
  (GoldbachWeightView.fast_eq bank 6 7 d).trans (GoldbachWeightView.weight_spec old bank 6 7 (fun j hj => GoldbachSWARWeights.checked (p128 j hj)) d (by omega))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem weight_eq_base (d : ℕ) (hd : d≤524287) (odd : d%2=1) :
    weight d = GoldbachSelectedOracle.base GoldbachSelectedArithmetic524287.data d := by
  simpa only [GoldbachSelectedOracle.base,odd,if_true] using weight_spec d hd
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
def base (d : ℕ) := if d%2=1 then weight d else GoldbachSelectedOracle.base GoldbachSelectedArithmetic524287.data d
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem base_eq (d : ℕ) (hd : d≤524287) : base d = GoldbachSelectedOracle.base GoldbachSelectedArithmetic524287.data d := by
  unfold base
  split
  · exact weight_eq_base d hd ‹_›
  · rfl
end GoldbachWeightView524287T6Fast
end

section
namespace GoldbachCompactRowCert
open GoldbachSparseOracle GoldbachReflectedRowBank GoldbachIncrementalPacked GoldbachMaskCodes
def live (o : Data) (e : ℕ) := decide (e ≠ 1 ∧ o.tag e ≠ 0)
theorem live_domain (o : Data) (e : ℕ) (yes : live o e=true) :
    0<e ∧ e.Coprime 30030 := by
  simp only [live,decide_eq_true_eq,Data.tag,GoldbachFactorDegrees.kind] at yes
  by_contra no
  have h : ¬ (2 ≤ e ∧ e.Coprime 30030 ∧ (o.pair e).1 ≠ 0) := by
    rintro ⟨lo,cop,_⟩
    exact no ⟨by omega,cop⟩
  simp [h] at yes
theorem cells (o : Data) (w : ℕ → ℤ) (A B : ℕ) (rows : ℕ → ℤ × ℤ)
    (S : Finset ℕ) (flag : ℕ → Bool) (cache T : ℕ → ℤ) (bias : ℤ)
    (weight : o.weight = optional A w) (valid : Valid w (live o) A B (B+1) rows)
    (test : ∀ e≤B, GoldbachSparseBlocks.cellValue o S flag cache T bias e (rows e).2 = true)
    {e : ℕ} (he : e≤B) : o.checkCell B S flag cache T bias e = true := by
  by_cases skip : e=1 ∨ o.tag e=0
  · simp [Data.checkCell,skip]
  · have yes : live o e=true := by simpa [live,not_or] using skip
    have row := congrArg Prod.snd (valid e (by omega) yes)
    have scaled : o.multiples B e = (rows e).2 := by
      change full o.weight lookup B e = _
      rw [weight]
      exact row
    change GoldbachSparseBlocks.cellValue o S flag cache T bias e (o.multiples B e) = true
    rw [scaled]
    exact test e he
end GoldbachCompactRowCert
end

section
namespace GoldbachFastRowChecks
open GoldbachSparseOracle GoldbachReflectedRowBank GoldbachLaneGuard GoldbachPackedFacts
def selected (data : ℕ→ℕ) (A : ℕ) : Data :=
  ⟨GoldbachSelectedOracle.optional data A,GoldbachSelectedOracle.pairAt data,GoldbachSelectedOracle.degreeAt data⟩
def active (data : ℕ→ℕ) (e : ℕ) :=
  decide (2≤e ∧ e.Coprime 30030 ∧ (pair (data e)).1≠0)
namespace GoldbachBundlePrivate53
private theorem odd_of_coprime {e : ℕ} (h : e.Coprime 30030) : Odd e :=
  Nat.coprime_two_right.mp (h.coprime_dvd_right (by decide : 2 ∣ 30030))
end GoldbachBundlePrivate53
open GoldbachBundlePrivate53
theorem active_iff (data : ℕ→ℕ) (A e : ℕ) :
    active data e = GoldbachCompactRowCert.live (selected data A) e := by
  by_cases good : 2≤e ∧ e.Coprime 30030
  · have odd := Nat.odd_iff.mp (odd_of_coprime good.2)
    have ne : e≠1 := by omega
    simp [active,GoldbachCompactRowCert.live,Data.tag,GoldbachFactorDegrees.kind,
      selected,GoldbachSelectedOracle.pairAt,good.1,odd,ne]
  · have no {P : Prop} : ¬(2≤e ∧ e.Coprime 30030 ∧ P) := fun h => good ⟨h.1,h.2.1⟩
    simp [active,GoldbachCompactRowCert.live,Data.tag,GoldbachFactorDegrees.kind,no]
def rowCheck (data : ℕ→ℕ) (w : ℕ→ℤ) (old rows : ℕ→ℤ×ℤ) (A B limit : ℕ)
    (S : Finset ℕ) (flag : ℕ→Bool) (cache T : ℕ→ℤ) (bias : ℤ) (e : ℕ) : Bool :=
  if active data e then
    let v := rows e
    v == compute w old A B limit e && (if flag e then decide (e∈S ∧ v.2=cache e) else
      let d := degree (data e)
      decide (d<8 ∧ full (bias+(pair (data e)).1*v.2+T d)=true))
  else true
theorem rowCheck_spec {N : ℕ} (bound : N≤1048575) (data : ℕ→ℕ)
    (spec : GoldbachSelectedOracle.Correct N data) (w : ℕ→ℤ) (old rows : ℕ→ℤ×ℤ)
    (A B limit : ℕ) (S : Finset ℕ) (flag : ℕ→Bool) (cache T : ℕ→ℤ) (bias : ℤ)
    {e : ℕ} (he : e≤N) (ok : rowCheck data w old rows A B limit S flag cache T bias e=true) :
    agrees w old rows (GoldbachCompactRowCert.live (selected data A)) A B limit e=true ∧
    GoldbachSparseBlocks.cellValue (selected data A) S flag cache T bias e (rows e).2=true := by
  have eq := active_iff data A e
  by_cases act : active data e=true
  · have live := eq ▸ act
    have hn := act
    simp only [active,decide_eq_true_eq] at hn
    have odd := odd_of_coprime hn.2.1
    have facts := spec e he odd
    have sf := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp (facts.1 ▸ hn.2.2)
    have keep := (GoldbachSquarefree1048575.keep_iff e).mpr ⟨he.trans bound,sf⟩
    have no : ¬ (e=1 ∨ (selected data A).tag e=0) := by
      simpa [GoldbachCompactRowCert.live,not_or] using live
    simp only [agrees,live,if_true,GoldbachSparseBlocks.cellValue,no,if_false]
    simpa only [rowCheck,act,if_true,Bool.and_eq_true,selected,GoldbachSelectedOracle.pairAt,GoldbachSelectedOracle.degreeAt,
      Nat.odd_iff.mp odd,keep,true_and] using ok
  · have dead : GoldbachCompactRowCert.live (selected data A) e=false := by
      rw [←eq];exact Bool.eq_false_iff.mpr act
    have skip : e=1 ∨ (selected data A).tag e=0 := by
      by_contra no
      have both : e≠1 ∧ (selected data A).tag e≠0 := by simpa only [not_or] using no
      simp [GoldbachCompactRowCert.live,both] at dead
    simp [agrees,dead,GoldbachSparseBlocks.cellValue,skip]
end GoldbachFastRowChecks
end

section
namespace GoldbachFlaggedRows
open GoldbachReflectedRowBank GoldbachFastRowChecks GoldbachLaneGuard GoldbachPackedFacts
def bitmap : List ℕ → ℕ
  | [] => 0
  | k :: tail => 2^k ||| bitmap tail
theorem bitmap_iff (ks : List ℕ) (e : ℕ) : (bitmap ks).testBit e = true ↔ e∈ks.toFinset := by
  induction ks with
  | nil => simp [bitmap]
  | cons k ks ih =>
    simp only [bitmap,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
      List.toFinset_cons,Finset.mem_insert,ih]
    exact or_congr eq_comm Iff.rfl
def cell (data : ℕ→ℕ) (rows : ℕ→ℤ×ℤ) (flag : ℕ→Bool) (cache T : ℕ→ℤ) (bias : ℤ) (e : ℕ) :=
  if active data e then
    let v := rows e
    if flag e then decide (v.2=cache e) else
      let d := degree (data e)
      decide (d<8 ∧ full (bias+(pair (data e)).1*v.2+T d)=true)
  else true
theorem checked (data : ℕ→ℕ) (w : ℕ→ℤ) (old rows : ℕ→ℤ×ℤ) (A B limit : ℕ)
    (S : Finset ℕ) (flag : ℕ→Bool) (cache T : ℕ→ℤ) (bias : ℤ) (e : ℕ)
    (members : flag e=true → e∈S)
    (row : active data e=true → rows e=compute w old A B limit e)
    (ok : cell data rows flag cache T bias e=true) :
    rowCheck data w old rows A B limit S flag cache T bias e=true := by
  by_cases active : GoldbachFastRowChecks.active data e=true
  · have yes := row active
    simp only [rowCheck,active,if_true,beq_iff_eq.mpr yes,Bool.true_and]
    by_cases marked : flag e=true
    · simpa only [cell,active,if_true,marked,members marked,true_and] using ok
    · simpa [cell,active,marked] using ok
  · simp [rowCheck,active]
end GoldbachFlaggedRows
end

section
namespace GoldbachReflectedBandStep
open GoldbachReflectedRowBank GoldbachFastRowChecks GoldbachSparseOracle
open GoldbachMaskCodes GoldbachIncrementalPacked
def includeBase (data : ℕ→ℕ) (e : ℕ) := (e==1) || active data e
def check (data : ℕ→ℕ) (w : ℕ→ℤ) (old rows : ℕ→ℤ×ℤ) (A B limit : ℕ)
    (S : Finset ℕ) (flag : ℕ→Bool) (cache T : ℕ→ℤ) (bias : ℤ) (e : ℕ) :=
  if e=1 then rows e == compute w old A B limit e
  else rowCheck data w old rows A B limit S flag cache T bias e
namespace GoldbachBundlePrivate55
private theorem domain (data : ℕ→ℕ) (e : ℕ) (yes : includeBase data e=true) :
    0<e ∧ e.Coprime 30030 := by
  by_cases h : e=1
  · simp [h]
  · have act : active data e=true := by simpa [includeBase,h] using yes
    rw [active_iff data 0 e] at act
    exact GoldbachCompactRowCert.live_domain _ _ act
end GoldbachBundlePrivate55
open GoldbachBundlePrivate55
theorem advance {N previous A B E limit : ℕ} (cap : N≤1048575) (hi : E≤N+1)
    (order : A≤B) (data : ℕ→ℕ) (facts : GoldbachSelectedOracle.Correct N data) (w : ℕ→ℤ)
    (old rows : ℕ→ℤ×ℤ) (S : Finset ℕ) (flag : ℕ→Bool) (cache T : ℕ→ℤ) (bias : ℤ)
    (prior : Valid w (includeBase data) previous A limit old)
    (checks : ∀e<E, check data w old rows A B limit S flag cache T bias e=true) :
    Valid w (includeBase data) A B E rows := by
  apply promote w _ old rows order (domain data) prior
  intro e he
  have ok := checks e he
  by_cases h : e=1
  · simpa [agrees,check,includeBase,h] using ok
  · have c : rowCheck data w old rows A B limit S flag cache T bias e=true := by simpa [check,h] using ok
    have proved := (rowCheck_spec cap data facts w old rows A B limit S flag cache T bias (by omega : e≤N) c).1
    simpa [agrees,includeBase,h,active_iff data A e] using proved
theorem cells {N A B E limit : ℕ} (cap : N≤1048575) (hi : E≤N+1)
    (data : ℕ→ℕ) (facts : GoldbachSelectedOracle.Correct N data) (w : ℕ→ℤ)
    (old rows : ℕ→ℤ×ℤ) (S : Finset ℕ) (flag : ℕ→Bool) (cache T : ℕ→ℤ) (bias : ℤ)
    (weight : (selected data A).weight = optional A w) (bank : Valid w (includeBase data) A B E rows)
    (checks : ∀e<E, check data w old rows A B limit S flag cache T bias e=true)
    {e : ℕ} (he : e<E) : (selected data A).checkCell B S flag cache T bias e=true := by
  by_cases h : e=1 ∨ (selected data A).tag e=0
  · simp [Data.checkCell,h]
  have both := not_or.mp h
  have live : GoldbachCompactRowCert.live (selected data A) e=true := by
    simp [GoldbachCompactRowCert.live,both]
  have included : includeBase data e=true := by
    simp [includeBase,active_iff data A e,live]
  have row := congrArg Prod.snd (bank e he included)
  have scaled : (selected data A).multiples B e=(rows e).2 := by
    change full (selected data A).weight lookup B e=_
    rw [weight]
    exact row
  have c : rowCheck data w old rows A B limit S flag cache T bias e=true := by
    simpa [check,both.1] using checks e he
  have cell := (rowCheck_spec cap data facts w old rows A B limit S flag cache T bias (by omega : e≤N) c).2
  change GoldbachSparseBlocks.cellValue _ S flag cache T bias e ((selected data A).multiples B e)=true
  rw [scaled]
  exact cell
theorem principal {A B E : ℕ} (lo : 1<E) (data : ℕ→ℕ) (w : ℕ→ℤ)
    (rows : ℕ→ℤ×ℤ) (weight : (selected data A).weight=optional A w)
    (bank : Valid w (includeBase data) A B E rows) :
    (selected data A).multiples B 1=(rows 1).2 := by
  have row := congrArg Prod.snd (bank 1 lo (by simp [includeBase]))
  change full (selected data A).weight lookup B 1=_
  rw [weight]
  exact row
end GoldbachReflectedBandStep
end

section
namespace GoldbachRangeSeal
open Finset GoldbachSparseOracle GoldbachReflectedRowBank GoldbachMaskCodes GoldbachPackedMasks GoldbachCutoff
open GoldbachFastRowChecks GoldbachLaneGuard
structure Arithmetic where
  N : ℕ
  data : ℕ → ℕ
  limit : N ≤ 1048575
  correct : GoldbachSelectedOracle.Correct N data
def Arithmetic.weight (ar : Arithmetic) := GoldbachSelectedOracle.base ar.data
structure Params where
  A : ℕ
  B : ℕ
  k : ℕ
  L : ℕ
  keys : List ℕ
  threshold : ℕ → ℕ → ℕ
def Params.t (p : Params) (i j : ℕ) : ℤ := (p.threshold i j % 2305843009213693952 : ℕ)
def Params.height (p : Params) := p.B.log2+1
def Params.half (p : Params) := (p.B+1)/2
def Params.o (p : Params) (ar : Arithmetic) := selected ar.data p.A
def initial (_ : ℕ) : ℤ×ℤ := (0,0)
def fullBias := pack radix 32 (fun _=>midpoint)
def baseTerm (ar : Arithmetic) (p : Params) (j : ℕ) := let m:=2*j-1; (p.o ar).weight m * lookup m
structure Witness where
  bits : ℕ
  bounds : Array ℤ
  rows : Bank
  states : Array ℤ
  scores : List GoldbachReflectedScore.Row
  deriving Lean.ToExpr
def bankValue (p : Params) (r : Witness) := get p.height r.rows
def base (p : Params) (r : Witness) := GoldbachChunkedScan.value r.states (GoldbachChunkedScan.blocks p.half)
def cached (p : Params) (r : Witness) (e : ℕ) := if e=1 then base p r else (bankValue p r e).2
def column (r : Witness) (j : ℕ) := r.bounds[j]?.getD 0
def flag (r : Witness) (e : ℕ) := r.bits.testBit e
def build (ar : Arithmetic) (p : Params) : Witness := Id.run do
  let rows := create (fun e => if active ar.data e then compute ar.weight initial p.A p.B 0 e else (0,0)) p.height 0
  let states := GoldbachChunkedScan.build (baseTerm ar p) p.half (GoldbachChunkedScan.blocks p.half)
  let prelim : Witness := ⟨GoldbachFlaggedRows.bitmap p.keys,Array.ofFn (fun j : Fin 8 => pack radix 32 (fun i => p.t i j)),rows,states,[]⟩
  return { prelim with scores := p.keys.map (GoldbachReflectedScore.read (p.o ar) (cached p prelim)) }
def rowTest (ar : Arithmetic) (p : Params) (r : Witness) (e : ℕ) : Bool :=
  (if active ar.data e then bankValue p r e == compute ar.weight initial p.A p.B 0 e else true) &&
    GoldbachFlaggedRows.cell ar.data (bankValue p r) (flag r) (cached p r) (column r) fullBias e
theorem certify (ar : Arithmetic) (p : Params) (r : Witness) (range : p.A≤p.B ∧ 1≤p.B ∧ p.B≤ar.N ∧ 1≤p.L)
    (budget : GoldbachFiniteRows.nBound p.B ≤ 2*(GoldbachFiniteRows.firstPrimes p.L).prod id)
    (card : (GoldbachFiniteRows.firstPrimes p.L).card-1=p.k)
    (bits : r.bits=GoldbachFlaggedRows.bitmap p.keys) (first : flag r 1=true)
    (keysIn : ∀ e∈p.keys.toFinset, e≤p.B)
    (columns : ∀ j : Fin 8, column r j=pack radix 32 (fun i => p.t i j))
    (zero : GoldbachChunkedScan.value r.states 0=0)
    (baseChecks : ∀j<GoldbachChunkedScan.blocks p.half, GoldbachChunkedScan.test (baseTerm ar p) p.half r.states j=true)
    (rowChecks : ∀e≤p.B, rowTest ar p r e=true)
    (records : r.scores=p.keys.map (GoldbachReflectedScore.read (p.o ar) (cached p r)))
    (scores : ∀i : Fin 32, GoldbachReflectedScore.checked 1000000000 p.k r.scores (cached p r 1) p.t i=true)
    (n : ℕ) (hn : 50000<n) (he : Even n) (lo : p.A≤cutoff n) (hi : cutoff n≤p.B) :
    1<GoldbachMiddle.mainTerm n := by
  have marked (e : ℕ) : flag r e=true ↔ e∈p.keys.toFinset := by simp only [flag,bits,GoldbachFlaggedRows.bitmap_iff]
  have cells (e : ℕ) (bound : e≤p.B) := by
    have tmp := rowChecks e bound
    simp only [rowTest,Bool.and_eq_true] at tmp
    have fast := GoldbachFlaggedRows.checked ar.data ar.weight initial (bankValue p r) p.A p.B 0 p.keys.toFinset
      (flag r) (cached p r) (column r) fullBias e (marked e).mp
      (fun yes => by simpa [yes] using tmp.1) tmp.2
    exact rowCheck_spec ar.limit ar.data ar.correct ar.weight initial (bankValue p r) p.A p.B 0 p.keys.toFinset
      (flag r) (cached p r) (column r) fullBias (bound.trans range.2.2.1) fast
  have valid : Valid ar.weight (GoldbachCompactRowCert.live (p.o ar)) p.A p.B (p.B+1) (bankValue p r) :=
    promote ar.weight _ initial _ (prior:=0) range.1 (GoldbachCompactRowCert.live_domain (p.o ar))
      (by intro e bad;omega) (fun e h => (cells e (by omega)).1)
  apply (p.o ar).certify_even (bits:=256) (scale:=1000000000) (L:=p.L) p.keys.toFinset (flag r) (cached p r)
    (column r) p.t fullBias range.2.1 range.2.2.2 (by decide) (by decide)
    (fun _ h => GoldbachSelectedOracle.optional_spec ar.limit ar.data ar.correct (h.trans range.2.2.1))
    (fun _ h => (GoldbachSelectedOracle.fields ar.limit ar.data ar.correct (h.trans range.2.2.1)).1)
    (fun _ h => (GoldbachSelectedOracle.fields ar.limit ar.data ar.correct (h.trans range.2.2.1)).2.1)
    _ budget card _ columns rfl (fun e h => ⟨(marked e).mpr h,keysIn e h⟩) first _
    (fun e h => GoldbachCompactRowCert.cells (p.o ar) ar.weight _ _ (bankValue p r) _ _ _ _ _ rfl valid
      (fun j hj => (cells j hj).2) h)
    (fun i => GoldbachReflectedScore.score (p.o ar) _ _ p.keys _ p.t records i (scores i)) n hn he lo hi
  · intro e ep
    apply (mass_le p.B e ep _ (C:=16000000000) (by decide) _).trans
    · have h : (p.B:ℤ)≤1048575 := by exact_mod_cast range.2.2.1.trans ar.limit
      omega
    · intro d hd
      have h := GoldbachOracleWeights1900k.abs_optional (A:=p.A) (d:=d) ((hd.trans range.2.2.1).trans (ar.limit.trans (by decide)))
      rw [GoldbachOracleWeights1900k.optional_spec ((hd.trans range.2.2.1).trans (ar.limit.trans (by decide)))] at h
      rw [show (p.o ar).weight d=GoldbachLossBudget.integerWeight 256 1000000000 p.A d from
        GoldbachSelectedOracle.optional_spec ar.limit ar.data ar.correct (hd.trans range.2.2.1)]
      exact h
  · intro i j
    exact ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr (Nat.le_of_lt (Nat.mod_lt _ (by decide)))⟩
  · rw [(p.o ar).multiples_eq_odd (by decide : (1:ℕ).Coprime 30030),Data.oddMultiples,cached,if_pos rfl]
    simp only [Nat.div_one,Nat.mul_one]
    exact GoldbachChunkedScan.sound _ _ _ zero baseChecks
end GoldbachRangeSeal
end

section
namespace GoldbachIncrementalRangeSeal
open Finset GoldbachSparseOracle GoldbachReflectedRowBank GoldbachMaskCodes GoldbachPackedMasks GoldbachCutoff
open GoldbachFastRowChecks GoldbachLaneGuard GoldbachRangeSeal
def values (p : Params) (r : Witness) (e : ℕ) := (bankValue p r e).2
def make (ar : Arithmetic) (p : Params) (old : ℕ→ℤ×ℤ) (limit : ℕ) : Witness := Id.run do
  let rows := create (fun e => if GoldbachReflectedBandStep.includeBase ar.data e then compute ar.weight old p.A p.B limit e else (0,0)) p.height 0
  let prelim : Witness := ⟨GoldbachFlaggedRows.bitmap p.keys,Array.ofFn (fun j : Fin 8 => pack radix 32 (fun i => p.t i j)),rows,#[],[]⟩
  return { prelim with scores := p.keys.map (GoldbachReflectedScore.read (p.o ar) (values p prelim)) }
def test (ar : Arithmetic) (p : Params) (r : Witness) (old : ℕ→ℤ×ℤ) (limit e : ℕ) :=
  let rows := bankValue p r
  if e=1 then rows e == compute ar.weight old p.A p.B limit e else
    (if active ar.data e then rows e == compute ar.weight old p.A p.B limit e else true) &&
    GoldbachFlaggedRows.cell ar.data rows (flag r) (values p r) (column r) fullBias e
def CoveredBand (p : Params) :=
  ∀n : ℕ, 50000<n → Even n → p.A≤cutoff n → cutoff n≤p.B → 1<GoldbachMiddle.mainTerm n
def Known (ar : Arithmetic) (a b limit : ℕ) (rows : ℕ→ℤ×ℤ) :=
  Valid ar.weight (GoldbachReflectedBandStep.includeBase ar.data) a b limit rows
theorem empty (ar : Arithmetic) (a : ℕ) : Known ar 0 a 0 initial := by intro e h;omega
theorem certify (ar : Arithmetic) (p : Params) (r : Witness) (old : ℕ→ℤ×ℤ) (previous limit : ℕ)
    (prior : Known ar previous p.A limit old) (range : p.A≤p.B ∧ 1≤p.B ∧ p.B≤ar.N ∧ 1≤p.L)
    (budget : GoldbachFiniteRows.nBound p.B ≤ 2*(GoldbachFiniteRows.firstPrimes p.L).prod id)
    (card : (GoldbachFiniteRows.firstPrimes p.L).card-1=p.k)
    (bits : r.bits=GoldbachFlaggedRows.bitmap p.keys) (first : flag r 1=true)
    (keysIn : ∀ e∈p.keys.toFinset, e≤p.B)
    (columns : ∀ j : Fin 8, column r j=pack radix 32 (fun i => p.t i j))
    (checks : ∀e≤p.B, test ar p r old limit e=true)
    (records : r.scores=p.keys.map (GoldbachReflectedScore.read (p.o ar) (values p r)))
    (scores : ∀i : Fin 32, GoldbachReflectedScore.checked 1000000000 p.k r.scores (values p r 1) p.t i=true)
    : Known ar p.A p.B (p.B+1) (bankValue p r) ∧ CoveredBand p := by
  have marked (e : ℕ) : flag r e=true ↔ e∈p.keys.toFinset := by simp only [flag,bits,GoldbachFlaggedRows.bitmap_iff]
  have checked (e : ℕ) (he : e<p.B+1) :
      GoldbachReflectedBandStep.check ar.data ar.weight old (bankValue p r) p.A p.B limit
        p.keys.toFinset (flag r) (values p r) (column r) fullBias e=true := by
    have h := checks e (by omega)
    by_cases one : e=1
    · simpa only [test,GoldbachReflectedBandStep.check,one,if_true] using h
    · simp only [test,one,if_false,Bool.and_eq_true] at h
      simp only [GoldbachReflectedBandStep.check,one,if_false]
      exact GoldbachFlaggedRows.checked ar.data ar.weight old (bankValue p r) p.A p.B limit p.keys.toFinset
        (flag r) (values p r) (column r) fullBias e (marked e).mp (fun ht => by simpa [ht] using h.1) h.2
  have valid := GoldbachReflectedBandStep.advance ar.limit (Nat.succ_le_succ range.2.2.1) range.1 ar.data ar.correct ar.weight
    old (bankValue p r) p.keys.toFinset (flag r) (values p r) (column r) fullBias prior checked
  refine ⟨valid,?_⟩
  intro n hn he lo hi
  apply (p.o ar).certify_even (bits:=256) (scale:=1000000000) (L:=p.L) p.keys.toFinset (flag r) (values p r)
    (column r) p.t fullBias range.2.1 range.2.2.2 (by decide) (by decide)
    (fun _ h => GoldbachSelectedOracle.optional_spec ar.limit ar.data ar.correct (h.trans range.2.2.1))
    (fun _ h => (GoldbachSelectedOracle.fields ar.limit ar.data ar.correct (h.trans range.2.2.1)).1)
    (fun _ h => (GoldbachSelectedOracle.fields ar.limit ar.data ar.correct (h.trans range.2.2.1)).2.1)
    _ budget card _ columns rfl (fun e h => ⟨(marked e).mpr h,keysIn e h⟩) first
    (GoldbachReflectedBandStep.principal (by omega) ar.data ar.weight (bankValue p r) rfl valid)
    (fun e h => GoldbachReflectedBandStep.cells ar.limit (Nat.succ_le_succ range.2.2.1) ar.data ar.correct ar.weight
      old (bankValue p r) _ _ _ _ _ rfl valid checked (by omega : e<p.B+1))
    (fun i => GoldbachReflectedScore.score (p.o ar) _ _ p.keys _ p.t records i (scores i)) n hn he lo hi
  · intro e ep
    apply (mass_le p.B e ep _ (C:=16000000000) (by decide) _).trans
    · have h : (p.B:ℤ)≤1048575 := by exact_mod_cast range.2.2.1.trans ar.limit
      omega
    · intro d hd
      have h := GoldbachOracleWeights1900k.abs_optional (A:=p.A) (d:=d) ((hd.trans range.2.2.1).trans (ar.limit.trans (by decide)))
      rw [GoldbachOracleWeights1900k.optional_spec ((hd.trans range.2.2.1).trans (ar.limit.trans (by decide)))] at h
      rw [show (p.o ar).weight d=GoldbachLossBudget.integerWeight 256 1000000000 p.A d from
        GoldbachSelectedOracle.optional_spec ar.limit ar.data ar.correct (hd.trans range.2.2.1)]
      exact h
  · intro i j
    exact ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr (Nat.le_of_lt (Nat.mod_lt _ (by decide)))⟩
end GoldbachIncrementalRangeSeal
end

section
namespace GoldbachIncrementalPrefixSeal
open Finset GoldbachSparseOracle GoldbachReflectedRowBank GoldbachMaskCodes GoldbachPackedMasks GoldbachCutoff
open GoldbachFastRowChecks GoldbachLaneGuard GoldbachRangeSeal GoldbachIncrementalRangeSeal
def createBelow (f : ℕ→ℤ×ℤ) (stop : ℕ) : ℕ → ℕ → Bank
  | 0, e => .leaf (if e<stop then f e else (0,0))
  | h+1, e => if stop≤e then .leaf (0,0) else
    .node (createBelow f stop h e) (createBelow f stop h (e+2^h))
def makePrefix (ar : Arithmetic) (p : Params) (old : ℕ→ℤ×ℤ) (limit E : ℕ) : Witness := Id.run do
  let rows := createBelow (fun e => if GoldbachReflectedBandStep.includeBase ar.data e then compute ar.weight old p.A p.B limit e else (0,0)) E p.height 0
  let prelim : Witness := ⟨GoldbachFlaggedRows.bitmap p.keys,Array.ofFn (fun j : Fin 8 => pack radix 32 (fun i => p.t i j)),rows,#[],[]⟩
  return { prelim with scores := p.keys.map (GoldbachReflectedScore.read (p.o ar) (values p prelim)) }
theorem certify_by_tail (ar : Arithmetic) (p : Params) (r : Witness) (old : ℕ→ℤ×ℤ) (previous limit E : ℕ)
    (prior : Known ar previous p.A limit old) (range : p.A≤p.B ∧ 1≤p.B ∧ p.B≤ar.N ∧ 1≤p.L)
    (budget : GoldbachFiniteRows.nBound p.B ≤ 2*(GoldbachFiniteRows.firstPrimes p.L).prod id)
    (card : (GoldbachFiniteRows.firstPrimes p.L).card-1=p.k)
    (bits : r.bits=GoldbachFlaggedRows.bitmap p.keys) (first : flag r 1=true)
    (hE : 1<E) (upper : E≤p.B)
    (off : (∀e<E, e∈GoldbachLossBudget.classes p.B → e∉p.keys.toFinset → ∀i : Fin 32,
        -GoldbachClasses.classWeight p.B (mask i) (p.o ar).weight e ≤ p.t i e.primeFactors.card) →
      ∀e∈GoldbachLossBudget.classes p.B, e∉p.keys.toFinset → ∀i : Fin 32,
        -GoldbachClasses.classWeight p.B (mask i) (p.o ar).weight e ≤ p.t i e.primeFactors.card)
    (keysIn : ∀ e∈p.keys.toFinset, e<E)
    (columns : ∀ j : Fin 8, column r j=pack radix 32 (fun i => p.t i j))
    (checks : ∀e<E, test ar p r old limit e=true)
    (records : r.scores=p.keys.map (GoldbachReflectedScore.read (p.o ar) (values p r)))
    (scores : ∀i : Fin 32, GoldbachReflectedScore.checked 1000000000 p.k r.scores (values p r 1) p.t i=true)
    : Known ar p.A p.B E (bankValue p r) ∧ CoveredBand p := by
  have marked (e : ℕ) : flag r e=true ↔ e∈p.keys.toFinset := by simp only [flag,bits,GoldbachFlaggedRows.bitmap_iff]
  have checked (e : ℕ) (he : e<E) :
      GoldbachReflectedBandStep.check ar.data ar.weight old (bankValue p r) p.A p.B limit
        p.keys.toFinset (flag r) (values p r) (column r) fullBias e=true := by
    have h := checks e he
    by_cases one : e=1
    · simpa only [test,GoldbachReflectedBandStep.check,one,if_true] using h
    · simp only [test,one,if_false,Bool.and_eq_true] at h
      simp only [GoldbachReflectedBandStep.check,one,if_false]
      exact GoldbachFlaggedRows.checked ar.data ar.weight old (bankValue p r) p.A p.B limit p.keys.toFinset
        (flag r) (values p r) (column r) fullBias e (marked e).mp (fun ht => by simpa [ht] using h.1) h.2
  have valid := GoldbachReflectedBandStep.advance ar.limit (upper.trans (range.2.2.1.trans (Nat.le_succ _))) range.1 ar.data ar.correct ar.weight
    old (bankValue p r) p.keys.toFinset (flag r) (values p r) (column r) fullBias prior checked
  refine ⟨valid,?_⟩
  intro n hn he lo hi
  apply (p.o ar).certify_by_tail (bits:=256) (scale:=1000000000) (L:=p.L) p.keys.toFinset (flag r) (values p r)
    (column r) p.t fullBias range.2.1 range.2.2.2 (by decide) (by decide)
    (fun _ h => GoldbachSelectedOracle.optional_spec ar.limit ar.data ar.correct (h.trans range.2.2.1))
    (fun _ h => (GoldbachSelectedOracle.fields ar.limit ar.data ar.correct (h.trans range.2.2.1)).1)
    (fun _ h => (GoldbachSelectedOracle.fields ar.limit ar.data ar.correct (h.trans range.2.2.1)).2.1)
    _ budget card _ columns rfl hE upper off (fun e h => ⟨(marked e).mpr h,keysIn e h⟩) first
    (GoldbachReflectedBandStep.principal (by omega) ar.data ar.weight (bankValue p r) rfl valid)
    (fun e h => GoldbachReflectedBandStep.cells ar.limit (upper.trans (range.2.2.1.trans (Nat.le_succ _))) ar.data ar.correct ar.weight
      old (bankValue p r) _ _ _ _ _ rfl valid checked h)
    (fun i => GoldbachReflectedScore.score (p.o ar) _ _ p.keys _ p.t records i (scores i)) n hn he lo hi
  · intro e ep
    apply (mass_le p.B e ep _ (C:=16000000000) (by decide) _).trans
    · have h : (p.B:ℤ)≤1048575 := by exact_mod_cast range.2.2.1.trans ar.limit
      omega
    · intro d hd
      have h := GoldbachOracleWeights1900k.abs_optional (A:=p.A) (d:=d) ((hd.trans range.2.2.1).trans (ar.limit.trans (by decide)))
      rw [GoldbachOracleWeights1900k.optional_spec ((hd.trans range.2.2.1).trans (ar.limit.trans (by decide)))] at h
      rw [show (p.o ar).weight d=GoldbachLossBudget.integerWeight 256 1000000000 p.A d from
        GoldbachSelectedOracle.optional_spec ar.limit ar.data ar.correct (hd.trans range.2.2.1)]
      exact h
  · intro i j
    exact ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr (Nat.le_of_lt (Nat.mod_lt _ (by decide)))⟩
end GoldbachIncrementalPrefixSeal
end

section
namespace GoldbachCreditRangeSeal
open Finset GoldbachSparseOracle GoldbachReflectedRowBank GoldbachMaskCodes GoldbachPackedMasks
open GoldbachRangeSeal GoldbachIncrementalRangeSeal GoldbachIncrementalPrefixSeal
open GoldbachLossBudget GoldbachClasses
theorem certify (ar : Arithmetic) (p : Params) (r : Witness) (old : ℕ→ℤ×ℤ)
    (previous limit E J : ℕ) (segments : List GoldbachPrimeCredits.Segment) (prior : Known ar previous p.A limit old)
    (range : p.A≤p.B ∧ 1≤p.B ∧ p.B≤ar.N ∧ 1≤p.L)
    (budget : GoldbachFiniteRows.nBound p.B ≤ 2*(GoldbachFiniteRows.firstPrimes p.L).prod id)
    (card : (GoldbachFiniteRows.firstPrimes p.L).card-1=p.k)
    (bits : r.bits=GoldbachFlaggedRows.bitmap p.keys) (first : flag r 1=true)
    (tail : 1<E ∧ E≤p.B ∧ p.B<17^(J+1))
    (cover : GoldbachPrimeCredits.covers segments E p.B=true)
    (valid : ∀s∈segments, GoldbachPrimeCredits.admissible p.A p.B s)
    (large : ∀i : Fin 32, GoldbachPrimeCredits.thresholdTest 256 1000000000 p.B (mask i) J (p.t i) segments=true)
    (keysIn : p.keys.all (fun e => decide (e<E))=true)
    (cols : ∀j : Fin 8, column r j=pack radix 32 (fun i => p.t i j))
    (checks : ∀e<E, test ar p r old limit e=true)
    (records : r.scores=p.keys.map (GoldbachReflectedScore.read (p.o ar) (values p r)))
    (scores : ∀i : Fin 32, GoldbachReflectedScore.checked 1000000000 p.k r.scores (values p r 1) p.t i=true) :
    Known ar p.A p.B E (bankValue p r) ∧ CoveredBand p := by
  apply certify_by_tail ar p r old previous limit E prior range budget card bits first tail.1 tail.2.1
    _ _ cols checks records scores
  · apply GoldbachPrimeCredits.off_from_segments (p.o ar).weight p.keys.toFinset (fun i=>p.t i)
      segments range.1 tail.2.2 (fun d hd => GoldbachSelectedOracle.optional_spec ar.limit ar.data ar.correct
        (hd.trans range.2.2.1)) cover valid large
  · intro e he
    exact of_decide_eq_true (List.all_eq_true.mp keysIn e (List.mem_toFinset.mp he))
end GoldbachCreditRangeSeal
end

section
namespace GoldbachFastIncrementalChecks
open GoldbachRangeSeal GoldbachIncrementalRangeSeal
open GoldbachReflectedRowBank GoldbachFastRowChecks
def useWeight (ar : Arithmetic) (fast : ℕ → ℤ) (d : ℕ) :=
  if d≤ar.N then fast d else ar.weight d
theorem useWeight_eq (ar : Arithmetic) (fast : ℕ → ℤ) (correct : ∀d≤ar.N, fast d=ar.weight d) :
    useWeight ar fast=ar.weight := by
  funext d
  by_cases h : d≤ar.N
  · simp only [useWeight,if_pos h,correct d h]
  · simp only [useWeight,if_neg h]
def testWith (w : ℕ→ℤ) (ar : Arithmetic) (p : Params) (r : Witness) (old : ℕ→ℤ×ℤ) (limit e : ℕ) :=
  let rows := bankValue p r
  if e=1 then rows e == compute w old p.A p.B limit e
  else if active ar.data e then
    let v := rows e
    v == compute w old p.A p.B limit e && (if flag r e then decide (v.2=values p r e) else
      let d := GoldbachPackedFacts.degree (ar.data e)
      decide (d<8 ∧ GoldbachLaneGuard.full (fullBias+(GoldbachPackedFacts.pair (ar.data e)).1*v.2+column r d)=true))
  else true
theorem test_eq (ar : Arithmetic) (fast : ℕ→ℤ) (correct : ∀d≤ar.N, fast d=ar.weight d)
    (p : Params) (r : Witness) (old : ℕ→ℤ×ℤ) (limit e : ℕ) :
    testWith (useWeight ar fast) ar p r old limit e = test ar p r old limit e := by
  rw [useWeight_eq ar fast correct]
  by_cases one : e=1
  · simp only [testWith,test,one,if_true,ite_true]
  · by_cases live : active ar.data e=true
    · simp only [testWith,test,one,if_false,GoldbachFlaggedRows.cell,live,if_true]
    · simp [testWith,test,one,GoldbachFlaggedRows.cell,live]
end GoldbachFastIncrementalChecks
end

section
namespace GoldbachEarlyRows
open GoldbachReflectedRowBank GoldbachChunkedScan GoldbachRangeSeal GoldbachIncrementalRangeSeal
open GoldbachOddAdvance GoldbachStepBlocks GoldbachFastIncrementalChecks
structure Witness where
  leading : Array Pair
  added : Array Pair
  deriving Lean.ToExpr
def headLen (p : Params) (limit e : ℕ) := if e<limit then 0 else count p.A e
def tailLen (p : Params) (e : ℕ) := count p.B e-count p.A e
def seed (p : Params) (old : ℕ→Pair) (limit e : ℕ) (leading : Array Pair) :=
  if e<limit then (old e).1 else (state leading (blocks (headLen p limit e))).1
def make (w : ℕ→ℤ) (p : Params) (old : ℕ→Pair) (limit e : ℕ) : Witness :=
  let leading := GoldbachStepBlocks.build w e (headLen p limit e) 0 (0,0) (blocks (headLen p limit e))
  let z := seed p old limit e leading
  let added := GoldbachStepBlocks.build w e (tailLen p e) (count p.A e) (z,z) (blocks (tailLen p e))
  ⟨leading,added⟩
def total (p : Params) (limit e : ℕ) := blocks (headLen p limit e)+blocks (tailLen p e)
def checks (w : ℕ→ℤ) (p : Params) (limit e : ℕ) (g : Witness) (k : ℕ) :=
  let boundary := blocks (headLen p limit e)
  if k<boundary then GoldbachStepBlocks.test w e (headLen p limit e) 0 g.leading k
  else if k<total p limit e then GoldbachStepBlocks.test w e (tailLen p e) (count p.A e) g.added (k-boundary)
  else true
def ends (p : Params) (old : ℕ→Pair) (limit e : ℕ) (g : Witness) (r : GoldbachRangeSeal.Witness) :=
  let z := seed p old limit e g.leading
  state g.leading 0 == (0,0) && state g.added 0 == (z,z) &&
    state g.added (blocks (tailLen p e)) == bankValue p r e
theorem computed (ar : Arithmetic) (fast : ℕ→ℤ) (correct : ∀d≤ar.N,fast d=ar.weight d)
    (p : Params) (r : GoldbachRangeSeal.Witness) (old : ℕ→Pair) (limit e : ℕ) (g : Witness)
    (endsOK : ends p old limit e g r=true)
    (ok : ∀k<total p limit e, checks (useWeight ar fast) p limit e g k=true) :
    bankValue p r e=compute ar.weight old p.A p.B limit e := by
  rw [useWeight_eq ar fast correct] at ok
  simp only [ends,Bool.and_eq_true,beq_iff_eq] at endsOK
  have leading := GoldbachStepBlocks.sound ar.weight e (headLen p limit e) 0 (0,0) g.leading endsOK.1.1 (by
    intro k hk
    have out := ok k (by unfold total;omega)
    simpa only [checks,hk,if_true] using out)
  let z := seed p old limit e g.leading
  have last := GoldbachStepBlocks.sound ar.weight e (tailLen p e) (count p.A e) (z,z) g.added endsOK.1.2 (by
    intro k hk
    have out := ok (blocks (headLen p limit e)+k) (by unfold total;omega)
    have lo : ¬blocks (headLen p limit e)+k<blocks (headLen p limit e) := by omega
    have hi : blocks (headLen p limit e)+k<total p limit e := by unfold total;omega
    simpa only [checks,lo,if_false,hi,if_true,Nat.add_sub_cancel_left] using out)
  have start : before ar.weight old p.A limit e=z := by
    by_cases inside : e<limit
    · simp [before,z,seed,inside]
    · simpa [before,z,seed,headLen,inside] using congrArg Prod.fst leading
  have row : compute ar.weight old p.A p.B limit e=bankValue p r e := by
    rw [compute,start]
    exact last.trans endsOK.2
  exact row.symm
def light (ar : Arithmetic) (p : Params) (r : GoldbachRangeSeal.Witness) (e : ℕ) :=
  if e=1 then true else GoldbachFlaggedRows.cell ar.data (bankValue p r) (flag r) (values p r) (column r) fullBias e
theorem checked (ar : Arithmetic) (p : Params) (r : GoldbachRangeSeal.Witness) (old : ℕ→Pair)
    (limit e : ℕ) (row : bankValue p r e=compute ar.weight old p.A p.B limit e)
    (ok : light ar p r e=true) : GoldbachIncrementalRangeSeal.test ar p r old limit e=true := by
  by_cases one : e=1
  · simp only [GoldbachIncrementalRangeSeal.test,one,if_true] at *
    exact beq_iff_eq.mpr row
  · simpa [GoldbachIncrementalRangeSeal.test,light,one,beq_iff_eq.mpr row] using ok
end GoldbachEarlyRows
end

section
namespace GoldbachThirdThrough524287
open GoldbachRangeSeal GoldbachIncrementalRangeSeal GoldbachIncrementalPrefixSeal GoldbachPackedCheck GoldbachCutoff
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def ar : Arithmetic := ⟨524287,GoldbachSelectedArithmetic524287.data,by decide,fun _ hd => GoldbachSelectedArithmetic524287.facts hd⟩
end GoldbachBundlePrivate62
open GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def fast := GoldbachWeightView524287T6Fast.base
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem correct (d : ℕ) (hd : d≤ar.N) : fast d=ar.weight d := GoldbachWeightView524287T6Fast.base_eq d hd
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private abbrev w := GoldbachFastIncrementalChecks.useWeight ar fast
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def adapt (x : GoldbachThirdBandParameters524287.Entry) : Params := ⟨x.A,x.B,x.k,x.L,x.keys,fun i j => (x.threshold i j).toNat⟩
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem thresholdEq (x : GoldbachThirdBandParameters524287.Entry) : (adapt x).t=x.threshold := by
  funext i j; simp only [adapt,Params.t,GoldbachThirdBandParameters524287.Entry.threshold,Int.toNat_natCast]
  apply Int.ofNat_inj.mpr
  exact Nat.mod_eq_of_lt ((Nat.mod_lt _ (by decide : 0<2147483648)).trans (by decide))
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem group {test : ℕ→Bool} {n k : ℕ} (ok : GoldbachIntegerWeights.allRange test n k=true) : Covered test k n := fun d lo hi => GoldbachIntegerWeights.allRange_sound test n k d lo hi ok
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def guard (p : Params) (r : Witness) (old : ℕ→ℤ×ℤ) (limit E skip e : ℕ) := if skip.testBit e then true else if e<E then GoldbachFastIncrementalChecks.testWith w ar p r old limit e else true
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem unwrap {p : Params} {r : Witness} {old : ℕ→ℤ×ℤ} {limit E skip count : ℕ} (cap : E≤count)
    (small : ∀e, skip.testBit e=true → test ar p r old limit e=true) (checks : Covered (guard p r old limit E skip) 0 count) : ∀e<E, test ar p r old limit e=true := by
  intro e he; by_cases h : skip.testBit e=true
  · exact small e h
  · have hh := checks e (by omega) (by omega)
    rw [←GoldbachFastIncrementalChecks.test_eq ar fast correct p r old limit e];simpa [guard,h,he] using hh
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def smallKs : List ℕ := [1,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127]
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def smallBits : ℕ := eval% GoldbachFlaggedRows.bitmap smallKs
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem member {e : ℕ} (h : smallBits.testBit e=true) : e∈smallKs := by
  rw [show smallBits=GoldbachFlaggedRows.bitmap smallKs by decide +kernel] at h
  exact List.mem_toFinset.mp ((GoldbachFlaggedRows.bitmap_iff _ _).mp h)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def p271113 := adapt GoldbachThirdBandParameters524287.band0
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def r271113 := eval% makePrefix ar p271113 initial 0 13556
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g271113e1 := eval% GoldbachEarlyRows.make w p271113 initial 0 1
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c271113e1 : Covered (GoldbachEarlyRows.checks w p271113 0 1 g271113e1) 0 2048 := by
  apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply join 128
  all_goals apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked271113e1 : test ar p271113 r271113 initial 0 1=true := by
  apply GoldbachEarlyRows.checked ar p271113 r271113 initial 0 1 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p271113 r271113 initial 0 1 g271113e1 (by decide +kernel)
  have h : GoldbachEarlyRows.total p271113 0 1≤2048 := by decide +kernel
  intro k hk; exact c271113e1 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g271113e17 := eval% GoldbachEarlyRows.make w p271113 initial 0 17
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c271113e17 : Covered (GoldbachEarlyRows.checks w p271113 0 17 g271113e17) 0 64 := by
  apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked271113e17 : test ar p271113 r271113 initial 0 17=true := by
  apply GoldbachEarlyRows.checked ar p271113 r271113 initial 0 17 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p271113 r271113 initial 0 17 g271113e17 (by decide +kernel)
  have h : GoldbachEarlyRows.total p271113 0 17≤64 := by decide +kernel
  intro k hk; exact c271113e17 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g271113e19 := eval% GoldbachEarlyRows.make w p271113 initial 0 19
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c271113e19 : Covered (GoldbachEarlyRows.checks w p271113 0 19 g271113e19) 0 64 := by
  apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked271113e19 : test ar p271113 r271113 initial 0 19=true := by
  apply GoldbachEarlyRows.checked ar p271113 r271113 initial 0 19 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p271113 r271113 initial 0 19 g271113e19 (by decide +kernel)
  have h : GoldbachEarlyRows.total p271113 0 19≤64 := by decide +kernel
  intro k hk; exact c271113e19 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g271113e23 := eval% GoldbachEarlyRows.make w p271113 initial 0 23
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c271113e23 : Covered (GoldbachEarlyRows.checks w p271113 0 23 g271113e23) 0 64 := by
  apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked271113e23 : test ar p271113 r271113 initial 0 23=true := by
  apply GoldbachEarlyRows.checked ar p271113 r271113 initial 0 23 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p271113 r271113 initial 0 23 g271113e23 (by decide +kernel)
  have h : GoldbachEarlyRows.total p271113 0 23≤64 := by decide +kernel
  intro k hk; exact c271113e23 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g271113e29 := eval% GoldbachEarlyRows.make w p271113 initial 0 29
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c271113e29 : Covered (GoldbachEarlyRows.checks w p271113 0 29 g271113e29) 0 64 := by
  apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked271113e29 : test ar p271113 r271113 initial 0 29=true := by
  apply GoldbachEarlyRows.checked ar p271113 r271113 initial 0 29 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p271113 r271113 initial 0 29 g271113e29 (by decide +kernel)
  have h : GoldbachEarlyRows.total p271113 0 29≤64 := by decide +kernel
  intro k hk; exact c271113e29 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g271113e31 := eval% GoldbachEarlyRows.make w p271113 initial 0 31
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c271113e31 : Covered (GoldbachEarlyRows.checks w p271113 0 31 g271113e31) 0 64 := by
  apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked271113e31 : test ar p271113 r271113 initial 0 31=true := by
  apply GoldbachEarlyRows.checked ar p271113 r271113 initial 0 31 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p271113 r271113 initial 0 31 g271113e31 (by decide +kernel)
  have h : GoldbachEarlyRows.total p271113 0 31≤64 := by decide +kernel
  intro k hk; exact c271113e31 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g271113e37 := eval% GoldbachEarlyRows.make w p271113 initial 0 37
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c271113e37 : Covered (GoldbachEarlyRows.checks w p271113 0 37 g271113e37) 0 32 := by
  apply join 16
  all_goals apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked271113e37 : test ar p271113 r271113 initial 0 37=true := by
  apply GoldbachEarlyRows.checked ar p271113 r271113 initial 0 37 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p271113 r271113 initial 0 37 g271113e37 (by decide +kernel)
  have h : GoldbachEarlyRows.total p271113 0 37≤32 := by decide +kernel
  intro k hk; exact c271113e37 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g271113e41 := eval% GoldbachEarlyRows.make w p271113 initial 0 41
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c271113e41 : Covered (GoldbachEarlyRows.checks w p271113 0 41 g271113e41) 0 32 := by
  apply join 16
  all_goals apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked271113e41 : test ar p271113 r271113 initial 0 41=true := by
  apply GoldbachEarlyRows.checked ar p271113 r271113 initial 0 41 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p271113 r271113 initial 0 41 g271113e41 (by decide +kernel)
  have h : GoldbachEarlyRows.total p271113 0 41≤32 := by decide +kernel
  intro k hk; exact c271113e41 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g271113e43 := eval% GoldbachEarlyRows.make w p271113 initial 0 43
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c271113e43 : Covered (GoldbachEarlyRows.checks w p271113 0 43 g271113e43) 0 32 := by
  apply join 16
  all_goals apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked271113e43 : test ar p271113 r271113 initial 0 43=true := by
  apply GoldbachEarlyRows.checked ar p271113 r271113 initial 0 43 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p271113 r271113 initial 0 43 g271113e43 (by decide +kernel)
  have h : GoldbachEarlyRows.total p271113 0 43≤32 := by decide +kernel
  intro k hk; exact c271113e43 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g271113e47 := eval% GoldbachEarlyRows.make w p271113 initial 0 47
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c271113e47 : Covered (GoldbachEarlyRows.checks w p271113 0 47 g271113e47) 0 32 := by
  apply join 16
  all_goals apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked271113e47 : test ar p271113 r271113 initial 0 47=true := by
  apply GoldbachEarlyRows.checked ar p271113 r271113 initial 0 47 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p271113 r271113 initial 0 47 g271113e47 (by decide +kernel)
  have h : GoldbachEarlyRows.total p271113 0 47≤32 := by decide +kernel
  intro k hk; exact c271113e47 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g271113e53 := eval% GoldbachEarlyRows.make w p271113 initial 0 53
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c271113e53 : Covered (GoldbachEarlyRows.checks w p271113 0 53 g271113e53) 0 32 := by
  apply join 16
  all_goals apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked271113e53 : test ar p271113 r271113 initial 0 53=true := by
  apply GoldbachEarlyRows.checked ar p271113 r271113 initial 0 53 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p271113 r271113 initial 0 53 g271113e53 (by decide +kernel)
  have h : GoldbachEarlyRows.total p271113 0 53≤32 := by decide +kernel
  intro k hk; exact c271113e53 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g271113e59 := eval% GoldbachEarlyRows.make w p271113 initial 0 59
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c271113e59 : Covered (GoldbachEarlyRows.checks w p271113 0 59 g271113e59) 0 32 := by
  apply join 16
  all_goals apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked271113e59 : test ar p271113 r271113 initial 0 59=true := by
  apply GoldbachEarlyRows.checked ar p271113 r271113 initial 0 59 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p271113 r271113 initial 0 59 g271113e59 (by decide +kernel)
  have h : GoldbachEarlyRows.total p271113 0 59≤32 := by decide +kernel
  intro k hk; exact c271113e59 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g271113e61 := eval% GoldbachEarlyRows.make w p271113 initial 0 61
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c271113e61 : Covered (GoldbachEarlyRows.checks w p271113 0 61 g271113e61) 0 32 := by
  apply join 16
  all_goals apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked271113e61 : test ar p271113 r271113 initial 0 61=true := by
  apply GoldbachEarlyRows.checked ar p271113 r271113 initial 0 61 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p271113 r271113 initial 0 61 g271113e61 (by decide +kernel)
  have h : GoldbachEarlyRows.total p271113 0 61≤32 := by decide +kernel
  intro k hk; exact c271113e61 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g271113e67 := eval% GoldbachEarlyRows.make w p271113 initial 0 67
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c271113e67 : Covered (GoldbachEarlyRows.checks w p271113 0 67 g271113e67) 0 32 := by
  apply join 16
  all_goals apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked271113e67 : test ar p271113 r271113 initial 0 67=true := by
  apply GoldbachEarlyRows.checked ar p271113 r271113 initial 0 67 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p271113 r271113 initial 0 67 g271113e67 (by decide +kernel)
  have h : GoldbachEarlyRows.total p271113 0 67≤32 := by decide +kernel
  intro k hk; exact c271113e67 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g271113e71 := eval% GoldbachEarlyRows.make w p271113 initial 0 71
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c271113e71 : Covered (GoldbachEarlyRows.checks w p271113 0 71 g271113e71) 0 16 := by
  apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked271113e71 : test ar p271113 r271113 initial 0 71=true := by
  apply GoldbachEarlyRows.checked ar p271113 r271113 initial 0 71 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p271113 r271113 initial 0 71 g271113e71 (by decide +kernel)
  have h : GoldbachEarlyRows.total p271113 0 71≤16 := by decide +kernel
  intro k hk; exact c271113e71 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g271113e73 := eval% GoldbachEarlyRows.make w p271113 initial 0 73
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c271113e73 : Covered (GoldbachEarlyRows.checks w p271113 0 73 g271113e73) 0 16 := by
  apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked271113e73 : test ar p271113 r271113 initial 0 73=true := by
  apply GoldbachEarlyRows.checked ar p271113 r271113 initial 0 73 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p271113 r271113 initial 0 73 g271113e73 (by decide +kernel)
  have h : GoldbachEarlyRows.total p271113 0 73≤16 := by decide +kernel
  intro k hk; exact c271113e73 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g271113e79 := eval% GoldbachEarlyRows.make w p271113 initial 0 79
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c271113e79 : Covered (GoldbachEarlyRows.checks w p271113 0 79 g271113e79) 0 16 := by
  apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked271113e79 : test ar p271113 r271113 initial 0 79=true := by
  apply GoldbachEarlyRows.checked ar p271113 r271113 initial 0 79 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p271113 r271113 initial 0 79 g271113e79 (by decide +kernel)
  have h : GoldbachEarlyRows.total p271113 0 79≤16 := by decide +kernel
  intro k hk; exact c271113e79 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g271113e83 := eval% GoldbachEarlyRows.make w p271113 initial 0 83
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c271113e83 : Covered (GoldbachEarlyRows.checks w p271113 0 83 g271113e83) 0 16 := by
  apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked271113e83 : test ar p271113 r271113 initial 0 83=true := by
  apply GoldbachEarlyRows.checked ar p271113 r271113 initial 0 83 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p271113 r271113 initial 0 83 g271113e83 (by decide +kernel)
  have h : GoldbachEarlyRows.total p271113 0 83≤16 := by decide +kernel
  intro k hk; exact c271113e83 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g271113e89 := eval% GoldbachEarlyRows.make w p271113 initial 0 89
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c271113e89 : Covered (GoldbachEarlyRows.checks w p271113 0 89 g271113e89) 0 16 := by
  apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked271113e89 : test ar p271113 r271113 initial 0 89=true := by
  apply GoldbachEarlyRows.checked ar p271113 r271113 initial 0 89 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p271113 r271113 initial 0 89 g271113e89 (by decide +kernel)
  have h : GoldbachEarlyRows.total p271113 0 89≤16 := by decide +kernel
  intro k hk; exact c271113e89 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g271113e97 := eval% GoldbachEarlyRows.make w p271113 initial 0 97
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c271113e97 : Covered (GoldbachEarlyRows.checks w p271113 0 97 g271113e97) 0 16 := by
  apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked271113e97 : test ar p271113 r271113 initial 0 97=true := by
  apply GoldbachEarlyRows.checked ar p271113 r271113 initial 0 97 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p271113 r271113 initial 0 97 g271113e97 (by decide +kernel)
  have h : GoldbachEarlyRows.total p271113 0 97≤16 := by decide +kernel
  intro k hk; exact c271113e97 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g271113e101 := eval% GoldbachEarlyRows.make w p271113 initial 0 101
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c271113e101 : Covered (GoldbachEarlyRows.checks w p271113 0 101 g271113e101) 0 16 := by
  apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked271113e101 : test ar p271113 r271113 initial 0 101=true := by
  apply GoldbachEarlyRows.checked ar p271113 r271113 initial 0 101 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p271113 r271113 initial 0 101 g271113e101 (by decide +kernel)
  have h : GoldbachEarlyRows.total p271113 0 101≤16 := by decide +kernel
  intro k hk; exact c271113e101 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g271113e103 := eval% GoldbachEarlyRows.make w p271113 initial 0 103
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c271113e103 : Covered (GoldbachEarlyRows.checks w p271113 0 103 g271113e103) 0 16 := by
  apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked271113e103 : test ar p271113 r271113 initial 0 103=true := by
  apply GoldbachEarlyRows.checked ar p271113 r271113 initial 0 103 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p271113 r271113 initial 0 103 g271113e103 (by decide +kernel)
  have h : GoldbachEarlyRows.total p271113 0 103≤16 := by decide +kernel
  intro k hk; exact c271113e103 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g271113e107 := eval% GoldbachEarlyRows.make w p271113 initial 0 107
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c271113e107 : Covered (GoldbachEarlyRows.checks w p271113 0 107 g271113e107) 0 16 := by
  apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked271113e107 : test ar p271113 r271113 initial 0 107=true := by
  apply GoldbachEarlyRows.checked ar p271113 r271113 initial 0 107 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p271113 r271113 initial 0 107 g271113e107 (by decide +kernel)
  have h : GoldbachEarlyRows.total p271113 0 107≤16 := by decide +kernel
  intro k hk; exact c271113e107 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g271113e109 := eval% GoldbachEarlyRows.make w p271113 initial 0 109
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c271113e109 : Covered (GoldbachEarlyRows.checks w p271113 0 109 g271113e109) 0 16 := by
  apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked271113e109 : test ar p271113 r271113 initial 0 109=true := by
  apply GoldbachEarlyRows.checked ar p271113 r271113 initial 0 109 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p271113 r271113 initial 0 109 g271113e109 (by decide +kernel)
  have h : GoldbachEarlyRows.total p271113 0 109≤16 := by decide +kernel
  intro k hk; exact c271113e109 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g271113e113 := eval% GoldbachEarlyRows.make w p271113 initial 0 113
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c271113e113 : Covered (GoldbachEarlyRows.checks w p271113 0 113 g271113e113) 0 16 := by
  apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked271113e113 : test ar p271113 r271113 initial 0 113=true := by
  apply GoldbachEarlyRows.checked ar p271113 r271113 initial 0 113 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p271113 r271113 initial 0 113 g271113e113 (by decide +kernel)
  have h : GoldbachEarlyRows.total p271113 0 113≤16 := by decide +kernel
  intro k hk; exact c271113e113 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g271113e127 := eval% GoldbachEarlyRows.make w p271113 initial 0 127
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c271113e127 : Covered (GoldbachEarlyRows.checks w p271113 0 127 g271113e127) 0 16 := by
  apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked271113e127 : test ar p271113 r271113 initial 0 127=true := by
  apply GoldbachEarlyRows.checked ar p271113 r271113 initial 0 127 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p271113 r271113 initial 0 127 g271113e127 (by decide +kernel)
  have h : GoldbachEarlyRows.total p271113 0 127≤16 := by decide +kernel
  intro k hk; exact c271113e127 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem small271113 (e : ℕ) (h : (smallBits:ℕ).testBit e=true) : test ar p271113 r271113 initial 0 e=true := by
  have hmem := member h
  simp only [smallKs,List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · simpa only [h] using checked271113e1
  · simpa only [h] using checked271113e17
  · simpa only [h] using checked271113e19
  · simpa only [h] using checked271113e23
  · simpa only [h] using checked271113e29
  · simpa only [h] using checked271113e31
  · simpa only [h] using checked271113e37
  · simpa only [h] using checked271113e41
  · simpa only [h] using checked271113e43
  · simpa only [h] using checked271113e47
  · simpa only [h] using checked271113e53
  · simpa only [h] using checked271113e59
  · simpa only [h] using checked271113e61
  · simpa only [h] using checked271113e67
  · simpa only [h] using checked271113e71
  · simpa only [h] using checked271113e73
  · simpa only [h] using checked271113e79
  · simpa only [h] using checked271113e83
  · simpa only [h] using checked271113e89
  · simpa only [h] using checked271113e97
  · simpa only [h] using checked271113e101
  · simpa only [h] using checked271113e103
  · simpa only [h] using checked271113e107
  · simpa only [h] using checked271113e109
  · simpa only [h] using checked271113e113
  · simpa only [h] using checked271113e127
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem rows271113 : Covered (guard p271113 r271113 initial 0 13556 smallBits) 0 16384 := by
  apply join 8192
  all_goals apply join 4096
  all_goals apply join 2048
  all_goals apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply join 128
  all_goals apply join 64
  all_goals apply join 32
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem ok271113 : Known ar 252199 271113 13556 (bankValue p271113 r271113) ∧ CoveredBand p271113 := by
  apply GoldbachCreditRangeSeal.certify ar p271113 r271113 initial 0 0 13556 4 GoldbachThirdCreditBounds524287.segments0 (empty ar _) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    GoldbachThirdCreditBounds524287.cover0 GoldbachThirdCreditBounds524287.valid0 _ (by decide +kernel) (by decide +kernel) (unwrap (by decide) small271113 rows271113) (by decide +kernel) _
  · intro i; change GoldbachPrimeCredits.thresholdTest 256 1000000000 GoldbachThirdBandParameters524287.band0.B (GoldbachMaskCodes.mask i) 4 ((adapt GoldbachThirdBandParameters524287.band0).t i) GoldbachThirdCreditBounds524287.segments0=true
    rw [thresholdEq]; exact GoldbachThirdCreditBounds524287.large0 i
  · intro i; fin_cases i <;> decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def p291446 := adapt GoldbachThirdBandParameters524287.band1
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def r291446 := eval% makePrefix ar p291446 (bankValue p271113 r271113) 13556 12144
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g291446e1 := eval% GoldbachEarlyRows.make w p291446 (bankValue p271113 r271113) 13556 1
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c291446e1 : Covered (GoldbachEarlyRows.checks w p291446 13556 1 g291446e1) 0 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked291446e1 : test ar p291446 r291446 (bankValue p271113 r271113) 13556 1=true := by
  apply GoldbachEarlyRows.checked ar p291446 r291446 (bankValue p271113 r271113) 13556 1 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p291446 r291446 (bankValue p271113 r271113) 13556 1 g291446e1 (by decide +kernel)
  have h : GoldbachEarlyRows.total p291446 13556 1≤128 := by decide +kernel
  intro k hk; exact c291446e1 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem small291446 (e : ℕ) (h : (2:ℕ).testBit e=true) : test ar p291446 r291446 (bankValue p271113 r271113) 13556 e=true := by
  have bit : (2:ℕ)=2^1 := by decide
  rw [bit,Nat.testBit_two_pow] at h
  have eq : 1=e := by simpa using h
  simpa only [←eq] using checked291446e1
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem rows291446 : Covered (guard p291446 r291446 (bankValue p271113 r271113) 13556 12144 2) 0 16384 := by
  apply join 8192
  all_goals apply join 4096
  all_goals apply join 2048
  all_goals apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem ok291446 : Known ar 271113 291446 12144 (bankValue p291446 r291446) ∧ CoveredBand p291446 := by
  apply GoldbachCreditRangeSeal.certify ar p291446 r291446 (bankValue p271113 r271113) 252199 13556 12144 4 GoldbachThirdCreditBounds524287.segments1 ok271113.1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    GoldbachThirdCreditBounds524287.cover1 GoldbachThirdCreditBounds524287.valid1 _ (by decide +kernel) (by decide +kernel) (unwrap (by decide) small291446 rows291446) (by decide +kernel) _
  · intro i; change GoldbachPrimeCredits.thresholdTest 256 1000000000 GoldbachThirdBandParameters524287.band1.B (GoldbachMaskCodes.mask i) 4 ((adapt GoldbachThirdBandParameters524287.band1).t i) GoldbachThirdCreditBounds524287.segments1=true
    rw [thresholdEq]; exact GoldbachThirdCreditBounds524287.large1 i
  · intro i; fin_cases i <;> decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def p313304 := adapt GoldbachThirdBandParameters524287.band2
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def r313304 := eval% makePrefix ar p313304 (bankValue p291446 r291446) 12144 13055
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g313304e1 := eval% GoldbachEarlyRows.make w p313304 (bankValue p291446 r291446) 12144 1
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c313304e1 : Covered (GoldbachEarlyRows.checks w p313304 12144 1 g313304e1) 0 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked313304e1 : test ar p313304 r313304 (bankValue p291446 r291446) 12144 1=true := by
  apply GoldbachEarlyRows.checked ar p313304 r313304 (bankValue p291446 r291446) 12144 1 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p313304 r313304 (bankValue p291446 r291446) 12144 1 g313304e1 (by decide +kernel)
  have h : GoldbachEarlyRows.total p313304 12144 1≤128 := by decide +kernel
  intro k hk; exact c313304e1 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem small313304 (e : ℕ) (h : (2:ℕ).testBit e=true) : test ar p313304 r313304 (bankValue p291446 r291446) 12144 e=true := by
  have bit : (2:ℕ)=2^1 := by decide
  rw [bit,Nat.testBit_two_pow] at h
  have eq : 1=e := by simpa using h
  simpa only [←eq] using checked313304e1
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem rows313304 : Covered (guard p313304 r313304 (bankValue p291446 r291446) 12144 13055 2) 0 16384 := by
  apply join 8192
  all_goals apply join 4096
  all_goals apply join 2048
  all_goals apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem ok313304 : Known ar 291446 313304 13055 (bankValue p313304 r313304) ∧ CoveredBand p313304 := by
  apply GoldbachCreditRangeSeal.certify ar p313304 r313304 (bankValue p291446 r291446) 271113 12144 13055 4 GoldbachThirdCreditBounds524287.segments2 ok291446.1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    GoldbachThirdCreditBounds524287.cover2 GoldbachThirdCreditBounds524287.valid2 _ (by decide +kernel) (by decide +kernel) (unwrap (by decide) small313304 rows313304) (by decide +kernel) _
  · intro i; change GoldbachPrimeCredits.thresholdTest 256 1000000000 GoldbachThirdBandParameters524287.band2.B (GoldbachMaskCodes.mask i) 4 ((adapt GoldbachThirdBandParameters524287.band2).t i) GoldbachThirdCreditBounds524287.segments2=true
    rw [thresholdEq]; exact GoldbachThirdCreditBounds524287.large2 i
  · intro i; fin_cases i <;> decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def p336801 := adapt GoldbachThirdBandParameters524287.band3
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def r336801 := eval% makePrefix ar p336801 (bankValue p313304 r313304) 13055 14034
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g336801e1 := eval% GoldbachEarlyRows.make w p336801 (bankValue p313304 r313304) 13055 1
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c336801e1 : Covered (GoldbachEarlyRows.checks w p336801 13055 1 g336801e1) 0 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked336801e1 : test ar p336801 r336801 (bankValue p313304 r313304) 13055 1=true := by
  apply GoldbachEarlyRows.checked ar p336801 r336801 (bankValue p313304 r313304) 13055 1 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p336801 r336801 (bankValue p313304 r313304) 13055 1 g336801e1 (by decide +kernel)
  have h : GoldbachEarlyRows.total p336801 13055 1≤128 := by decide +kernel
  intro k hk; exact c336801e1 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem small336801 (e : ℕ) (h : (2:ℕ).testBit e=true) : test ar p336801 r336801 (bankValue p313304 r313304) 13055 e=true := by
  have bit : (2:ℕ)=2^1 := by decide
  rw [bit,Nat.testBit_two_pow] at h
  have eq : 1=e := by simpa using h
  simpa only [←eq] using checked336801e1
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem rows336801 : Covered (guard p336801 r336801 (bankValue p313304 r313304) 13055 14034 2) 0 16384 := by
  apply join 8192
  all_goals apply join 4096
  all_goals apply join 2048
  all_goals apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem ok336801 : Known ar 313304 336801 14034 (bankValue p336801 r336801) ∧ CoveredBand p336801 := by
  apply GoldbachCreditRangeSeal.certify ar p336801 r336801 (bankValue p313304 r313304) 291446 13055 14034 4 GoldbachThirdCreditBounds524287.segments3 ok313304.1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    GoldbachThirdCreditBounds524287.cover3 GoldbachThirdCreditBounds524287.valid3 _ (by decide +kernel) (by decide +kernel) (unwrap (by decide) small336801 rows336801) (by decide +kernel) _
  · intro i; change GoldbachPrimeCredits.thresholdTest 256 1000000000 GoldbachThirdBandParameters524287.band3.B (GoldbachMaskCodes.mask i) 4 ((adapt GoldbachThirdBandParameters524287.band3).t i) GoldbachThirdCreditBounds524287.segments3=true
    rw [thresholdEq]; exact GoldbachThirdCreditBounds524287.large3 i
  · intro i; fin_cases i <;> decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def p362061 := adapt GoldbachThirdBandParameters524287.band4
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def r362061 := eval% makePrefix ar p362061 (bankValue p336801 r336801) 14034 15086
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g362061e1 := eval% GoldbachEarlyRows.make w p362061 (bankValue p336801 r336801) 14034 1
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c362061e1 : Covered (GoldbachEarlyRows.checks w p362061 14034 1 g362061e1) 0 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked362061e1 : test ar p362061 r362061 (bankValue p336801 r336801) 14034 1=true := by
  apply GoldbachEarlyRows.checked ar p362061 r362061 (bankValue p336801 r336801) 14034 1 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p362061 r362061 (bankValue p336801 r336801) 14034 1 g362061e1 (by decide +kernel)
  have h : GoldbachEarlyRows.total p362061 14034 1≤128 := by decide +kernel
  intro k hk; exact c362061e1 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem small362061 (e : ℕ) (h : (2:ℕ).testBit e=true) : test ar p362061 r362061 (bankValue p336801 r336801) 14034 e=true := by
  have bit : (2:ℕ)=2^1 := by decide
  rw [bit,Nat.testBit_two_pow] at h
  have eq : 1=e := by simpa using h
  simpa only [←eq] using checked362061e1
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem rows362061 : Covered (guard p362061 r362061 (bankValue p336801 r336801) 14034 15086 2) 0 16384 := by
  apply join 8192
  all_goals apply join 4096
  all_goals apply join 2048
  all_goals apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem ok362061 : Known ar 336801 362061 15086 (bankValue p362061 r362061) ∧ CoveredBand p362061 := by
  apply GoldbachCreditRangeSeal.certify ar p362061 r362061 (bankValue p336801 r336801) 313304 14034 15086 4 GoldbachThirdCreditBounds524287.segments4 ok336801.1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    GoldbachThirdCreditBounds524287.cover4 GoldbachThirdCreditBounds524287.valid4 _ (by decide +kernel) (by decide +kernel) (unwrap (by decide) small362061 rows362061) (by decide +kernel) _
  · intro i; change GoldbachPrimeCredits.thresholdTest 256 1000000000 GoldbachThirdBandParameters524287.band4.B (GoldbachMaskCodes.mask i) 4 ((adapt GoldbachThirdBandParameters524287.band4).t i) GoldbachThirdCreditBounds524287.segments4=true
    rw [thresholdEq]; exact GoldbachThirdCreditBounds524287.large4 i
  · intro i; fin_cases i <;> decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def p389215 := adapt GoldbachThirdBandParameters524287.band5
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def r389215 := eval% makePrefix ar p389215 (bankValue p362061 r362061) 15086 16218
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g389215e1 := eval% GoldbachEarlyRows.make w p389215 (bankValue p362061 r362061) 15086 1
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c389215e1 : Covered (GoldbachEarlyRows.checks w p389215 15086 1 g389215e1) 0 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked389215e1 : test ar p389215 r389215 (bankValue p362061 r362061) 15086 1=true := by
  apply GoldbachEarlyRows.checked ar p389215 r389215 (bankValue p362061 r362061) 15086 1 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p389215 r389215 (bankValue p362061 r362061) 15086 1 g389215e1 (by decide +kernel)
  have h : GoldbachEarlyRows.total p389215 15086 1≤128 := by decide +kernel
  intro k hk; exact c389215e1 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem small389215 (e : ℕ) (h : (2:ℕ).testBit e=true) : test ar p389215 r389215 (bankValue p362061 r362061) 15086 e=true := by
  have bit : (2:ℕ)=2^1 := by decide
  rw [bit,Nat.testBit_two_pow] at h
  have eq : 1=e := by simpa using h
  simpa only [←eq] using checked389215e1
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem rows389215 : Covered (guard p389215 r389215 (bankValue p362061 r362061) 15086 16218 2) 0 16384 := by
  apply join 8192
  all_goals apply join 4096
  all_goals apply join 2048
  all_goals apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem ok389215 : Known ar 362061 389215 16218 (bankValue p389215 r389215) ∧ CoveredBand p389215 := by
  apply GoldbachCreditRangeSeal.certify ar p389215 r389215 (bankValue p362061 r362061) 336801 15086 16218 4 GoldbachThirdCreditBounds524287.segments5 ok362061.1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    GoldbachThirdCreditBounds524287.cover5 GoldbachThirdCreditBounds524287.valid5 _ (by decide +kernel) (by decide +kernel) (unwrap (by decide) small389215 rows389215) (by decide +kernel) _
  · intro i; change GoldbachPrimeCredits.thresholdTest 256 1000000000 GoldbachThirdBandParameters524287.band5.B (GoldbachMaskCodes.mask i) 4 ((adapt GoldbachThirdBandParameters524287.band5).t i) GoldbachThirdCreditBounds524287.segments5=true
    rw [thresholdEq]; exact GoldbachThirdCreditBounds524287.large5 i
  · intro i; fin_cases i <;> decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def p418405 := adapt GoldbachThirdBandParameters524287.band6
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def r418405 := eval% makePrefix ar p418405 (bankValue p389215 r389215) 16218 17434
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g418405e1 := eval% GoldbachEarlyRows.make w p418405 (bankValue p389215 r389215) 16218 1
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c418405e1 : Covered (GoldbachEarlyRows.checks w p418405 16218 1 g418405e1) 0 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked418405e1 : test ar p418405 r418405 (bankValue p389215 r389215) 16218 1=true := by
  apply GoldbachEarlyRows.checked ar p418405 r418405 (bankValue p389215 r389215) 16218 1 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p418405 r418405 (bankValue p389215 r389215) 16218 1 g418405e1 (by decide +kernel)
  have h : GoldbachEarlyRows.total p418405 16218 1≤128 := by decide +kernel
  intro k hk; exact c418405e1 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem small418405 (e : ℕ) (h : (2:ℕ).testBit e=true) : test ar p418405 r418405 (bankValue p389215 r389215) 16218 e=true := by
  have bit : (2:ℕ)=2^1 := by decide
  rw [bit,Nat.testBit_two_pow] at h
  have eq : 1=e := by simpa using h
  simpa only [←eq] using checked418405e1
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem rows418405 : Covered (guard p418405 r418405 (bankValue p389215 r389215) 16218 17434 2) 0 32768 := by
  apply join 16384
  all_goals apply join 8192
  all_goals apply join 4096
  all_goals apply join 2048
  all_goals apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem ok418405 : Known ar 389215 418405 17434 (bankValue p418405 r418405) ∧ CoveredBand p418405 := by
  apply GoldbachCreditRangeSeal.certify ar p418405 r418405 (bankValue p389215 r389215) 362061 16218 17434 4 GoldbachThirdCreditBounds524287.segments6 ok389215.1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    GoldbachThirdCreditBounds524287.cover6 GoldbachThirdCreditBounds524287.valid6 _ (by decide +kernel) (by decide +kernel) (unwrap (by decide) small418405 rows418405) (by decide +kernel) _
  · intro i; change GoldbachPrimeCredits.thresholdTest 256 1000000000 GoldbachThirdBandParameters524287.band6.B (GoldbachMaskCodes.mask i) 4 ((adapt GoldbachThirdBandParameters524287.band6).t i) GoldbachThirdCreditBounds524287.segments6=true
    rw [thresholdEq]; exact GoldbachThirdCreditBounds524287.large6 i
  · intro i; fin_cases i <;> decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def p449785 := adapt GoldbachThirdBandParameters524287.band7
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def r449785 := eval% makePrefix ar p449785 (bankValue p418405 r418405) 17434 18742
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g449785e1 := eval% GoldbachEarlyRows.make w p449785 (bankValue p418405 r418405) 17434 1
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c449785e1 : Covered (GoldbachEarlyRows.checks w p449785 17434 1 g449785e1) 0 128 := by
  apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked449785e1 : test ar p449785 r449785 (bankValue p418405 r418405) 17434 1=true := by
  apply GoldbachEarlyRows.checked ar p449785 r449785 (bankValue p418405 r418405) 17434 1 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p449785 r449785 (bankValue p418405 r418405) 17434 1 g449785e1 (by decide +kernel)
  have h : GoldbachEarlyRows.total p449785 17434 1≤128 := by decide +kernel
  intro k hk; exact c449785e1 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem small449785 (e : ℕ) (h : (2:ℕ).testBit e=true) : test ar p449785 r449785 (bankValue p418405 r418405) 17434 e=true := by
  have bit : (2:ℕ)=2^1 := by decide
  rw [bit,Nat.testBit_two_pow] at h
  have eq : 1=e := by simpa using h
  simpa only [←eq] using checked449785e1
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem rows449785 : Covered (guard p449785 r449785 (bankValue p418405 r418405) 17434 18742 2) 0 32768 := by
  apply join 16384
  all_goals apply join 8192
  all_goals apply join 4096
  all_goals apply join 2048
  all_goals apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem ok449785 : Known ar 418405 449785 18742 (bankValue p449785 r449785) ∧ CoveredBand p449785 := by
  apply GoldbachCreditRangeSeal.certify ar p449785 r449785 (bankValue p418405 r418405) 389215 17434 18742 4 GoldbachThirdCreditBounds524287.segments7 ok418405.1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    GoldbachThirdCreditBounds524287.cover7 GoldbachThirdCreditBounds524287.valid7 _ (by decide +kernel) (by decide +kernel) (unwrap (by decide) small449785 rows449785) (by decide +kernel) _
  · intro i; change GoldbachPrimeCredits.thresholdTest 256 1000000000 GoldbachThirdBandParameters524287.band7.B (GoldbachMaskCodes.mask i) 4 ((adapt GoldbachThirdBandParameters524287.band7).t i) GoldbachThirdCreditBounds524287.segments7=true
    rw [thresholdEq]; exact GoldbachThirdCreditBounds524287.large7 i
  · intro i; fin_cases i <;> decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def p483518 := adapt GoldbachThirdBandParameters524287.band8
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def r483518 := eval% makePrefix ar p483518 (bankValue p449785 r449785) 18742 16118
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g483518e1 := eval% GoldbachEarlyRows.make w p483518 (bankValue p449785 r449785) 18742 1
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c483518e1 : Covered (GoldbachEarlyRows.checks w p483518 18742 1 g483518e1) 0 256 := by
  apply join 128
  all_goals apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked483518e1 : test ar p483518 r483518 (bankValue p449785 r449785) 18742 1=true := by
  apply GoldbachEarlyRows.checked ar p483518 r483518 (bankValue p449785 r449785) 18742 1 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p483518 r483518 (bankValue p449785 r449785) 18742 1 g483518e1 (by decide +kernel)
  have h : GoldbachEarlyRows.total p483518 18742 1≤256 := by decide +kernel
  intro k hk; exact c483518e1 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem small483518 (e : ℕ) (h : (2:ℕ).testBit e=true) : test ar p483518 r483518 (bankValue p449785 r449785) 18742 e=true := by
  have bit : (2:ℕ)=2^1 := by decide
  rw [bit,Nat.testBit_two_pow] at h
  have eq : 1=e := by simpa using h
  simpa only [←eq] using checked483518e1
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem rows483518 : Covered (guard p483518 r483518 (bankValue p449785 r449785) 18742 16118 2) 0 16384 := by
  apply join 8192
  all_goals apply join 4096
  all_goals apply join 2048
  all_goals apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem ok483518 : Known ar 449785 483518 16118 (bankValue p483518 r483518) ∧ CoveredBand p483518 := by
  apply GoldbachCreditRangeSeal.certify ar p483518 r483518 (bankValue p449785 r449785) 418405 18742 16118 4 GoldbachThirdCreditBounds524287.segments8 ok449785.1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    GoldbachThirdCreditBounds524287.cover8 GoldbachThirdCreditBounds524287.valid8 _ (by decide +kernel) (by decide +kernel) (unwrap (by decide) small483518 rows483518) (by decide +kernel) _
  · intro i; change GoldbachPrimeCredits.thresholdTest 256 1000000000 GoldbachThirdBandParameters524287.band8.B (GoldbachMaskCodes.mask i) 4 ((adapt GoldbachThirdBandParameters524287.band8).t i) GoldbachThirdCreditBounds524287.segments8=true
    rw [thresholdEq]; exact GoldbachThirdCreditBounds524287.large8 i
  · intro i; fin_cases i <;> decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def p524287 := adapt GoldbachThirdBandParameters524287.band9
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def r524287 := eval% makePrefix ar p524287 (bankValue p483518 r483518) 16118 26215
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private def g524287e1 := eval% GoldbachEarlyRows.make w p524287 (bankValue p483518 r483518) 16118 1
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem c524287e1 : Covered (GoldbachEarlyRows.checks w p524287 16118 1 g524287e1) 0 256 := by
  apply join 128
  all_goals apply join 64
  all_goals apply join 32
  all_goals apply join 16
  all_goals apply join 8
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem checked524287e1 : test ar p524287 r524287 (bankValue p483518 r483518) 16118 1=true := by
  apply GoldbachEarlyRows.checked ar p524287 r524287 (bankValue p483518 r483518) 16118 1 _ (by decide +kernel)
  apply GoldbachEarlyRows.computed ar fast correct p524287 r524287 (bankValue p483518 r483518) 16118 1 g524287e1 (by decide +kernel)
  have h : GoldbachEarlyRows.total p524287 16118 1≤256 := by decide +kernel
  intro k hk; exact c524287e1 k (by omega) (by omega)
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem small524287 (e : ℕ) (h : (2:ℕ).testBit e=true) : test ar p524287 r524287 (bankValue p483518 r483518) 16118 e=true := by
  have bit : (2:ℕ)=2^1 := by decide
  rw [bit,Nat.testBit_two_pow] at h
  have eq : 1=e := by simpa using h
  simpa only [←eq] using checked524287e1
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem rows524287 : Covered (guard p524287 r524287 (bankValue p483518 r483518) 16118 26215 2) 0 32768 := by
  apply join 16384
  all_goals apply join 8192
  all_goals apply join 4096
  all_goals apply join 2048
  all_goals apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate62
namespace GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem ok524287 : Known ar 483518 524287 26215 (bankValue p524287 r524287) ∧ CoveredBand p524287 := by
  apply GoldbachCreditRangeSeal.certify ar p524287 r524287 (bankValue p483518 r483518) 449785 16118 26215 4 GoldbachThirdCreditBounds524287.segments9 ok483518.1 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    GoldbachThirdCreditBounds524287.cover9 GoldbachThirdCreditBounds524287.valid9 _ (by decide +kernel) (by decide +kernel) (unwrap (by decide) small524287 rows524287) (by decide +kernel) _
  · intro i; change GoldbachPrimeCredits.thresholdTest 256 1000000000 GoldbachThirdBandParameters524287.band9.B (GoldbachMaskCodes.mask i) 4 ((adapt GoldbachThirdBandParameters524287.band9).t i) GoldbachThirdCreditBounds524287.segments9=true
    rw [thresholdEq]; exact GoldbachThirdCreditBounds524287.large9 i
  · intro i; fin_cases i <;> decide +kernel
end GoldbachBundlePrivate62
set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem band (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 252199≤cutoff n) (hi : cutoff n≤524287) : 1<GoldbachMiddle.mainTerm n := by
  by_cases h271113 : cutoff n≤271113
  · exact ok271113.2 n hn he (by change 252199≤_;omega) h271113
  by_cases h291446 : cutoff n≤291446
  · exact ok291446.2 n hn he (by change 271113≤_;omega) h291446
  by_cases h313304 : cutoff n≤313304
  · exact ok313304.2 n hn he (by change 291446≤_;omega) h313304
  by_cases h336801 : cutoff n≤336801
  · exact ok336801.2 n hn he (by change 313304≤_;omega) h336801
  by_cases h362061 : cutoff n≤362061
  · exact ok362061.2 n hn he (by change 336801≤_;omega) h362061
  by_cases h389215 : cutoff n≤389215
  · exact ok389215.2 n hn he (by change 362061≤_;omega) h389215
  by_cases h418405 : cutoff n≤418405
  · exact ok418405.2 n hn he (by change 389215≤_;omega) h418405
  by_cases h449785 : cutoff n≤449785
  · exact ok449785.2 n hn he (by change 418405≤_;omega) h449785
  by_cases h483518 : cutoff n≤483518
  · exact ok483518.2 n hn he (by change 449785≤_;omega) h483518
  exact ok524287.2 n hn he (by change 483518≤_;omega) hi
end GoldbachThirdThrough524287
end

section
theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H1_R1_H3_R1.H3 := by
  intro n hn he
  dsimp only
  intro lo hi
  exact GoldbachThirdThrough524287.band n hn he (Nat.le_of_lt lo) hi
end
