import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H1_R1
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
namespace GoldbachMaskCodes
open Finset ArithmeticFunction GoldbachClasses GoldbachPackedMasks
def radix : ℤ := 2^64
def offset : ℤ := 2^63-1
def mask (i : ℕ) : ℕ := (#[2, 6, 10, 14, 22, 26, 30, 42, 66, 70, 78, 110, 130, 154, 182, 210, 286, 330, 390, 462, 546, 770, 858, 910, 1430, 2002, 2310, 2730, 4290, 6006, 10010, 30030] : Array ℕ)[i]?.getD 2
theorem covers {f : ℕ} (hf : f ∈ smallMasks) : ∃ i : Fin 32, mask i = f := by
  have table : ∀ f ∈ smallMasks, ∃ i : Fin 32, mask i = f := by decide +kernel
  exact table f hf
namespace GoldbachBundlePrivate8
private theorem mask_divides (i : ℕ) : mask i ∣ 30030 := by
  by_cases h : i<32
  · have test : ∀ j : Fin 32, mask j ∣ 30030 := by decide +kernel
    exact test ⟨i,h⟩
  · have eq : mask i = 2 := by unfold mask; rw [Array.getElem?_eq_none (by simpa using Nat.le_of_not_gt h)]; rfl
    rw [eq]; decide
end GoldbachBundlePrivate8
open GoldbachBundlePrivate8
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
namespace GoldbachBundlePrivate9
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
end GoldbachBundlePrivate9
open GoldbachBundlePrivate9
namespace GoldbachBundlePrivate9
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
end GoldbachBundlePrivate9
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
namespace GoldbachBundlePrivate10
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
end GoldbachBundlePrivate10
open GoldbachBundlePrivate10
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
namespace GoldbachBundlePrivate10
private theorem build_size (factors : Array ℕ) (k : ℕ) : (build factors k).size = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [build,ih]
end GoldbachBundlePrivate10
namespace GoldbachBundlePrivate10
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
end GoldbachBundlePrivate10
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
namespace GoldbachBundlePrivate11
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
end GoldbachBundlePrivate11
open GoldbachBundlePrivate11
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
namespace GoldbachBundlePrivate11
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
end GoldbachBundlePrivate11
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
namespace GoldbachSmallInitial
open Finset ArithmeticFunction GoldbachFiniteRows GoldbachIntegerWeights GoldbachLossBudget GoldbachClasses GoldbachMaskCodes GoldbachCutoff
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private def base (d : ℕ) := GoldbachIntegerWeights.weight 256 1000000 d d (moebius d,d.totient)
end GoldbachBundlePrivate12
open GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private def weights : Array ℤ := eval% (Array.range 87).map base
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem weights_spec : ∀ i : Fin 87, weights[i.val]?.getD 0 = base i := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private def weight (a d : ℕ) := if d<87 then
  if d≤a then weights[d]?.getD 0 else min 0 (weights[d]?.getD 0)
  else integerWeight 256 1000000 a d
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem weight_eq (a : ℕ) : weight a=integerWeight 256 1000000 a := by
  funext d
  unfold weight
  split
  · rename_i hi
    rw [weights_spec ⟨d,hi⟩,show base d=integerWeight 256 1000000 d d from weight_spec _ _ _ _ _ rfl]
    exact (optional_weight 256 1000000 a d).symm
  · rfl
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private structure Entry where
  count : ℕ
  limit : ℕ
  first : ℕ
  second : ℕ
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private def Entry.t (p : Entry) (j : ℕ) : ℤ :=
  if j=1 then p.first else if j=2 then p.second else 0
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private def good (a b f : ℕ) (r : Entry) : Prop :=
  1≤r.limit ∧ nBound b ≤ f*(firstPrimes r.limit).prod id ∧
    (firstPrimes r.limit).card-1=r.count ∧
    1000001+cost b f r.count (weight a) r.t ≤ classWeight b f (weight a) 1
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private instance (a b f : ℕ) (r : Entry) : Decidable (good a b f r) := by unfold good; infer_instance
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem certifyRows {a b : ℕ} (rows : Fin 32→Entry) (hb : 1≤b)
    (checked : ∀i : Fin 32, good a b (mask i) (rows i))
    (n : ℕ) (hn : 50000<n) (he : Even n) (lo : a≤cutoff n) (hi : cutoff n≤b) :
    1<GoldbachMiddle.mainTerm n := by
  obtain ⟨i,hf⟩ := covers (mask_mem n he)
  obtain ⟨hp,budget,card,num⟩ := checked i
  rw [hf] at budget num
  have count := cardinalBudget (n:=n) (by omega) hi hp budget
  rw [card] at count
  have nonneg (j : ℕ) : 0≤(rows i).t j := by unfold Entry.t; split_ifs <;> positivity
  apply certifyDyadicBand n a b _ _ 256 1000000 (rows i).t (by omega) hb lo hi (by decide) (by decide) (fun j _=>nonneg j) count
  rw [weight_eq] at num
  exact num
end GoldbachBundlePrivate12
namespace B57
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private def data : Array Entry := #[⟨3,29,100256,0⟩,⟨3,29,120198,0⟩,⟨3,29,100256,0⟩,⟨2,23,114441,0⟩,⟨2,23,114441,0⟩,⟨2,23,114441,0⟩,⟨2,23,142518,0⟩,⟨2,23,142518,0⟩,⟨2,23,142518,0⟩,⟨2,23,114441,0⟩,⟨2,23,142518,0⟩,⟨2,23,114441,0⟩,⟨2,23,114441,0⟩,⟨2,23,114441,0⟩,⟨2,23,114441,0⟩,⟨2,23,142518,0⟩,⟨1,19,120198,0⟩,⟨1,19,163509,0⟩,⟨1,19,163509,0⟩,⟨1,19,163509,0⟩,⟨1,19,163509,0⟩,⟨1,19,120198,0⟩,⟨1,19,163509,0⟩,⟨1,19,120198,0⟩,⟨1,19,120198,0⟩,⟨1,19,120198,0⟩,⟨1,19,163509,0⟩,⟨1,19,163509,0⟩,⟨1,19,163509,0⟩,⟨0,17,0,0⟩,⟨0,17,0,0⟩,⟨0,17,0,0⟩]
end GoldbachBundlePrivate12
open GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private def entries (i : Fin 32) := data[i.val]?.getD ⟨0,0,0,0⟩
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c0 : good 57 68 (mask 0) (entries 0) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c1 : good 57 68 (mask 1) (entries 1) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c2 : good 57 68 (mask 2) (entries 2) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c3 : good 57 68 (mask 3) (entries 3) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c4 : good 57 68 (mask 4) (entries 4) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c5 : good 57 68 (mask 5) (entries 5) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c6 : good 57 68 (mask 6) (entries 6) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c7 : good 57 68 (mask 7) (entries 7) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c8 : good 57 68 (mask 8) (entries 8) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c9 : good 57 68 (mask 9) (entries 9) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c10 : good 57 68 (mask 10) (entries 10) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c11 : good 57 68 (mask 11) (entries 11) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c12 : good 57 68 (mask 12) (entries 12) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c13 : good 57 68 (mask 13) (entries 13) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c14 : good 57 68 (mask 14) (entries 14) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c15 : good 57 68 (mask 15) (entries 15) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c16 : good 57 68 (mask 16) (entries 16) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c17 : good 57 68 (mask 17) (entries 17) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c18 : good 57 68 (mask 18) (entries 18) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c19 : good 57 68 (mask 19) (entries 19) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c20 : good 57 68 (mask 20) (entries 20) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c21 : good 57 68 (mask 21) (entries 21) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c22 : good 57 68 (mask 22) (entries 22) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c23 : good 57 68 (mask 23) (entries 23) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c24 : good 57 68 (mask 24) (entries 24) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c25 : good 57 68 (mask 25) (entries 25) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c26 : good 57 68 (mask 26) (entries 26) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c27 : good 57 68 (mask 27) (entries 27) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c28 : good 57 68 (mask 28) (entries 28) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c29 : good 57 68 (mask 29) (entries 29) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c30 : good 57 68 (mask 30) (entries 30) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c31 : good 57 68 (mask 31) (entries 31) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem cells (i : Fin 32) : good 57 68 (mask i) (entries i) := by
  fin_cases i
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29
  · exact c30
  · exact c31
end GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
theorem band (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 57≤cutoff n) (hi : cutoff n≤68) : 1<GoldbachMiddle.mainTerm n := certifyRows entries (by decide) cells n hn he lo hi
end B57
namespace B69
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private def data : Array Entry := #[⟨3,29,92803,0⟩,⟨3,29,114441,0⟩,⟨3,29,92803,0⟩,⟨3,29,92803,0⟩,⟨2,23,100256,0⟩,⟨2,23,100256,0⟩,⟨2,23,142518,0⟩,⟨2,23,120198,0⟩,⟨2,23,120198,0⟩,⟨2,23,100256,0⟩,⟨2,23,120198,0⟩,⟨2,23,100256,0⟩,⟨2,23,100256,0⟩,⟨2,23,100256,0⟩,⟨2,23,100256,0⟩,⟨2,23,142518,0⟩,⟨2,23,100256,0⟩,⟨2,23,142518,0⟩,⟨2,23,142518,0⟩,⟨1,19,142518,0⟩,⟨1,19,142518,0⟩,⟨1,19,114441,0⟩,⟨1,19,142518,0⟩,⟨1,19,114441,0⟩,⟨1,19,114441,0⟩,⟨1,19,114441,0⟩,⟨1,19,163509,0⟩,⟨1,19,163509,0⟩,⟨1,19,163509,0⟩,⟨1,19,142518,0⟩,⟨0,17,0,0⟩,⟨0,17,0,0⟩]
end GoldbachBundlePrivate12
open GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private def entries (i : Fin 32) := data[i.val]?.getD ⟨0,0,0,0⟩
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c0 : good 69 86 (mask 0) (entries 0) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c1 : good 69 86 (mask 1) (entries 1) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c2 : good 69 86 (mask 2) (entries 2) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c3 : good 69 86 (mask 3) (entries 3) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c4 : good 69 86 (mask 4) (entries 4) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c5 : good 69 86 (mask 5) (entries 5) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c6 : good 69 86 (mask 6) (entries 6) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c7 : good 69 86 (mask 7) (entries 7) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c8 : good 69 86 (mask 8) (entries 8) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c9 : good 69 86 (mask 9) (entries 9) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c10 : good 69 86 (mask 10) (entries 10) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c11 : good 69 86 (mask 11) (entries 11) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c12 : good 69 86 (mask 12) (entries 12) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c13 : good 69 86 (mask 13) (entries 13) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c14 : good 69 86 (mask 14) (entries 14) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c15 : good 69 86 (mask 15) (entries 15) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c16 : good 69 86 (mask 16) (entries 16) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c17 : good 69 86 (mask 17) (entries 17) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c18 : good 69 86 (mask 18) (entries 18) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c19 : good 69 86 (mask 19) (entries 19) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c20 : good 69 86 (mask 20) (entries 20) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c21 : good 69 86 (mask 21) (entries 21) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c22 : good 69 86 (mask 22) (entries 22) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c23 : good 69 86 (mask 23) (entries 23) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c24 : good 69 86 (mask 24) (entries 24) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c25 : good 69 86 (mask 25) (entries 25) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c26 : good 69 86 (mask 26) (entries 26) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c27 : good 69 86 (mask 27) (entries 27) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c28 : good 69 86 (mask 28) (entries 28) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c29 : good 69 86 (mask 29) (entries 29) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c30 : good 69 86 (mask 30) (entries 30) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem c31 : good 69 86 (mask 31) (entries 31) := by decide +kernel
end GoldbachBundlePrivate12
namespace GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
private theorem cells (i : Fin 32) : good 69 86 (mask i) (entries i) := by
  fin_cases i
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29
  · exact c30
  · exact c31
end GoldbachBundlePrivate12
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
theorem band (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 69≤cutoff n) (hi : cutoff n≤86) : 1<GoldbachMiddle.mainTerm n := certifyRows entries (by decide) cells n hn he lo hi
end B69
set_option maxRecDepth 160000 in
set_option maxHeartbeats 0 in
theorem band (n : ℕ) (hn : 50000<n) (he : Even n) (hi : cutoff n≤78) : 1<GoldbachMiddle.mainTerm n := by
  have lo := min_cutoff hn
  by_cases h : cutoff n≤68
  · exact B57.band n hn he (by omega) h
  · exact B69.band n hn he (by omega) (by omega)
end GoldbachSmallInitial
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
namespace GoldbachLaneGuard
open GoldbachPackedMasks GoldbachMaskCodes
def markers : ℕ := 0x80000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000800000000000000080000000000000008000000000000000
def midpoint : ℤ := 2^63
def full (z : ℤ) := (z.toNat &&& markers) == markers
namespace GoldbachBundlePrivate17
private theorem marker : ∀ i : Fin 32, markers.testBit (63+64*(i:ℕ)) = true := by decide +kernel
end GoldbachBundlePrivate17
open GoldbachBundlePrivate17
namespace GoldbachBundlePrivate17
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
end GoldbachBundlePrivate17
namespace GoldbachBundlePrivate17
private theorem pack_nonnegative (v : ℕ → ℤ) (n : ℕ) (h : ∀ j<n, 0 ≤ v j) :
    0 ≤ pack radix n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [pack]
    exact add_nonneg (h 0 (by omega)) (mul_nonneg (by decide) (ih _ (fun j hj => h _ (by omega))))
end GoldbachBundlePrivate17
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
namespace GoldbachBundlePrivate18
private theorem scan_last (f : ℕ→ℤ) (n : ℕ) :
    scan f (n+1) 0 0 = scan f n 0 0 + f (n+1) := by
  rw [scan_add f n 1]; simp [scan]
end GoldbachBundlePrivate18
open GoldbachBundlePrivate18
namespace GoldbachBundlePrivate18
private theorem even_scan (f : ℕ→ℤ) (h : ∀k, f (2*k)=0) (k : ℕ) :
    scan f (2*k) 0 0 = scan (fun j => f (2*j-1)) k 0 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,scan_last,scan_last,ih,
      show 2*k+1+1=2*(k+1) by omega,h,add_zero,scan_last]
    congr 2
end GoldbachBundlePrivate18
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
namespace GoldbachBundlePrivate18
private theorem scan_interval (f : ℕ→ℤ) (len start : ℕ) (z : ℤ) :
    scan f len start z = z + scan f (start+len) 0 0 - scan f start 0 0 := by
  have eq := scan_add f start len 0 0
  simp only [Nat.zero_add] at eq
  rw [scan_eq f len start] at eq
  rw [scan_eq f len start z]
  omega
end GoldbachBundlePrivate18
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
namespace GoldbachBundlePrivate30
set_option maxRecDepth 30000 in
private theorem valid : tree.valid=true := by decide +kernel
end GoldbachBundlePrivate30
open GoldbachBundlePrivate30
namespace GoldbachBundlePrivate30
private def checkPrime (d : ℕ) := if primeOK d then tree.product % d == 0 else true
end GoldbachBundlePrivate30
namespace GoldbachBundlePrivate30
private theorem cover0 : ∀ j<0, checkPrime j=true := by omega
end GoldbachBundlePrivate30
namespace GoldbachBundlePrivate30
private theorem cover64 : ∀ j<64, checkPrime j=true :=
  append_range checkPrime 0 64 cover0 (by decide +kernel)
end GoldbachBundlePrivate30
namespace GoldbachBundlePrivate30
private theorem cover128 : ∀ j<128, checkPrime j=true :=
  append_range checkPrime 64 64 cover64 (by decide +kernel)
end GoldbachBundlePrivate30
namespace GoldbachBundlePrivate30
private theorem cover192 : ∀ j<192, checkPrime j=true :=
  append_range checkPrime 128 64 cover128 (by decide +kernel)
end GoldbachBundlePrivate30
namespace GoldbachBundlePrivate30
private theorem cover256 : ∀ j<256, checkPrime j=true :=
  append_range checkPrime 192 64 cover192 (by decide +kernel)
end GoldbachBundlePrivate30
namespace GoldbachBundlePrivate30
private theorem cover320 : ∀ j<320, checkPrime j=true :=
  append_range checkPrime 256 64 cover256 (by decide +kernel)
end GoldbachBundlePrivate30
namespace GoldbachBundlePrivate30
private theorem cover384 : ∀ j<384, checkPrime j=true :=
  append_range checkPrime 320 64 cover320 (by decide +kernel)
end GoldbachBundlePrivate30
namespace GoldbachBundlePrivate30
private theorem cover448 : ∀ j<448, checkPrime j=true :=
  append_range checkPrime 384 64 cover384 (by decide +kernel)
end GoldbachBundlePrivate30
namespace GoldbachBundlePrivate30
private theorem cover512 : ∀ j<512, checkPrime j=true :=
  append_range checkPrime 448 64 cover448 (by decide +kernel)
end GoldbachBundlePrivate30
namespace GoldbachBundlePrivate30
private theorem cover576 : ∀ j<576, checkPrime j=true :=
  append_range checkPrime 512 64 cover512 (by decide +kernel)
end GoldbachBundlePrivate30
namespace GoldbachBundlePrivate30
private theorem cover640 : ∀ j<640, checkPrime j=true :=
  append_range checkPrime 576 64 cover576 (by decide +kernel)
end GoldbachBundlePrivate30
namespace GoldbachBundlePrivate30
private theorem cover704 : ∀ j<704, checkPrime j=true :=
  append_range checkPrime 640 64 cover640 (by decide +kernel)
end GoldbachBundlePrivate30
namespace GoldbachBundlePrivate30
private theorem cover768 : ∀ j<768, checkPrime j=true :=
  append_range checkPrime 704 64 cover704 (by decide +kernel)
end GoldbachBundlePrivate30
namespace GoldbachBundlePrivate30
private theorem cover832 : ∀ j<832, checkPrime j=true :=
  append_range checkPrime 768 64 cover768 (by decide +kernel)
end GoldbachBundlePrivate30
namespace GoldbachBundlePrivate30
private theorem cover896 : ∀ j<896, checkPrime j=true :=
  append_range checkPrime 832 64 cover832 (by decide +kernel)
end GoldbachBundlePrivate30
namespace GoldbachBundlePrivate30
private theorem cover960 : ∀ j<960, checkPrime j=true :=
  append_range checkPrime 896 64 cover896 (by decide +kernel)
end GoldbachBundlePrivate30
namespace GoldbachBundlePrivate30
private theorem cover1024 : ∀ j<1024, checkPrime j=true :=
  append_range checkPrime 960 64 cover960 (by decide +kernel)
end GoldbachBundlePrivate30
namespace GoldbachBundlePrivate30
private theorem cover1088 : ∀ j<1088, checkPrime j=true :=
  append_range checkPrime 1024 64 cover1024 (by decide +kernel)
end GoldbachBundlePrivate30
namespace GoldbachBundlePrivate30
private theorem cover1152 : ∀ j<1152, checkPrime j=true :=
  append_range checkPrime 1088 64 cover1088 (by decide +kernel)
end GoldbachBundlePrivate30
namespace GoldbachBundlePrivate30
private theorem cover1216 : ∀ j<1216, checkPrime j=true :=
  append_range checkPrime 1152 64 cover1152 (by decide +kernel)
end GoldbachBundlePrivate30
namespace GoldbachBundlePrivate30
private theorem cover1280 : ∀ j<1280, checkPrime j=true :=
  append_range checkPrime 1216 64 cover1216 (by decide +kernel)
end GoldbachBundlePrivate30
namespace GoldbachBundlePrivate30
private theorem cover1344 : ∀ j<1344, checkPrime j=true :=
  append_range checkPrime 1280 64 cover1280 (by decide +kernel)
end GoldbachBundlePrivate30
namespace GoldbachBundlePrivate30
private theorem cover1380 : ∀ j<1380, checkPrime j=true :=
  append_range checkPrime 1344 36 cover1344 (by decide +kernel)
end GoldbachBundlePrivate30
namespace GoldbachBundlePrivate30
private theorem full : ∀ p≤1379, p.Prime → p∣tree.product := by
  intro p hp prime
  have h := cover1380 p (by omega)
  apply Nat.dvd_iff_mod_eq_zero.mpr
  simpa only [checkPrime,(primeOK_iff p).mpr prime,if_true,beq_iff_eq] using h
end GoldbachBundlePrivate30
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
namespace GoldbachBundlePrivate33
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
end GoldbachBundlePrivate33
open GoldbachBundlePrivate33
namespace GoldbachBundlePrivate33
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
end GoldbachBundlePrivate33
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
namespace GoldbachBundlePrivate34
private theorem log_bound {d : ℕ} (hd : d ≤ 1900000) (pos : d ≠ 0) :
    Nat.log2 (d ^ 256) < 5377 := by
  have hpow : d^256 ≤ (2^21)^256 := Nat.pow_le_pow_left (by omega : d ≤ 2^21) 256
  apply (Nat.log2_lt (pow_ne_zero _ pos)).mpr
  apply hpow.trans_lt
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (a := 2) (m := 21*256) (n := 5377) (by decide) (by decide)
end GoldbachBundlePrivate34
open GoldbachBundlePrivate34
namespace GoldbachBundlePrivate34
private theorem quotient_abs {a z : ℤ} (hz : 0 < z)
    (lo : -16000000000 * z ≤ a) (hi : a ≤ 16000000000 * z) :
    |a / z| ≤ 16000000000 :=
  abs_le.mpr ⟨(Int.le_ediv_iff_mul_le hz).mpr lo, Int.ediv_le_of_le_mul hz hi⟩
end GoldbachBundlePrivate34
namespace GoldbachBundlePrivate34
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
end GoldbachBundlePrivate34
namespace GoldbachBundlePrivate34
private theorem raw_abs {d : ℕ} (hd : d ≤ 1900000) :
    |raw 256 1000000000 d (moebius d) d.totient| ≤ 16000000000 := by
  rcases eq_or_ne d 0 with rfl | pos
  · simp [raw]
  exact signed_abs _ _ _ (log_bound hd pos) (Nat.totient_pos.mpr (Nat.pos_of_ne_zero pos))
    (moebius_eq_or d)
end GoldbachBundlePrivate34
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
namespace GoldbachBundlePrivate39
private theorem flag_bit (n : ℕ) :
    (flagWord (n/64)).testBit (n%64) = GoldbachSquarefree1048575.bits.testBit n := by
  rw [flagWord, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [show n%64<64 by omega, show n/64*64+n%64=n by omega]
end GoldbachBundlePrivate39
open GoldbachBundlePrivate39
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
namespace GoldbachSelectedArithmetic16383
open GoldbachPackedFacts GoldbachPackedCheck
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
def bank : GoldbachBitPages.Pages := eval% generate 64 8 0
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
def data := slot 64 8 bank
namespace GoldbachBundlePrivate42
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private def page (j : ℕ) := GoldbachSquarefreePacked.pageTest 8 j bank
end GoldbachBundlePrivate42
open GoldbachBundlePrivate42
namespace GoldbachBundlePrivate42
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
end GoldbachBundlePrivate42
namespace GoldbachBundlePrivate42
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
end GoldbachBundlePrivate42
namespace GoldbachBundlePrivate42
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
private theorem b0len256 : Covered page 0 256 := join 128 block0 block128
end GoldbachBundlePrivate42
set_option maxRecDepth 150000 in
set_option maxHeartbeats 0 in
theorem facts {d : ℕ} (hd : d ≤ 16383) (odd : Odd d) :
    (pair (data d)).1 = ArithmeticFunction.moebius d ∧
    weight (data d) = GoldbachIntegerWeights.raw 256 1000000000 d (ArithmeticFunction.moebius d) d.totient ∧
    (Squarefree d → (pair (data d)).2 = d.totient ∧ degree (data d) = d.primeFactors.card) :=
  GoldbachSquarefreePacked.data (pages:=256) (height:=8) bank (by decide) b0len256 (by omega) odd
end GoldbachSelectedArithmetic16383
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
namespace GoldbachBundlePrivate44
private theorem fresh (w : ℕ → ℤ) (e A : ℕ) (ep : 0<e) (hc : e.Coprime 30030) :
    (step w e (count A e) 0 (0,0)).1 = full w lookup A e := by
  have seed : full w lookup 0 e = 0 := by simp [full,GoldbachPackedMasks.scan]
  have h := step_spec w (A:=0) (B:=A) (by omega) ep hc seed
  simpa [count] using congrArg Prod.fst h
end GoldbachBundlePrivate44
open GoldbachBundlePrivate44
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
namespace GoldbachBundlePrivate46
private theorem odd_of_coprime {e : ℕ} (h : e.Coprime 30030) : Odd e :=
  Nat.coprime_two_right.mp (h.coprime_dvd_right (by decide : 2 ∣ 30030))
end GoldbachBundlePrivate46
open GoldbachBundlePrivate46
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
namespace GoldbachLowBandSeal
open Finset GoldbachSparseOracle GoldbachReflectedRowBank GoldbachMaskCodes GoldbachPackedMasks GoldbachCutoff
open GoldbachFastRowChecks GoldbachLaneGuard
abbrev data := GoldbachSelectedArithmetic16383.data
abbrev w := GoldbachSelectedOracle.base data
namespace GoldbachBundlePrivate48
private theorem facts : GoldbachSelectedOracle.Correct 16383 data := fun _ hd => GoldbachSelectedArithmetic16383.facts hd
end GoldbachBundlePrivate48
open GoldbachBundlePrivate48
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
def Params.o (p : Params) := selected data p.A
def initial (_ : ℕ) : ℤ×ℤ := (0,0)
def fullBias := pack radix 32 (fun _=>midpoint)
def baseTerm (p : Params) (j : ℕ) := let m:=2*j-1; p.o.weight m * lookup m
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
def build (p : Params) : Witness := Id.run do
  let rows := create (fun e => if active data e then compute w initial p.A p.B 0 e else (0,0)) p.height 0
  let states := GoldbachChunkedScan.build (baseTerm p) p.half (GoldbachChunkedScan.blocks p.half)
  let prelim : Witness := ⟨GoldbachFlaggedRows.bitmap p.keys,Array.ofFn (fun j : Fin 8 => pack radix 32 (fun i => p.t i j)),rows,states,[]⟩
  return { prelim with scores := p.keys.map (GoldbachReflectedScore.read p.o (cached p prelim)) }
def rowTest (p : Params) (r : Witness) (e : ℕ) : Bool :=
  (if active data e then bankValue p r e == compute w initial p.A p.B 0 e else true) &&
    GoldbachFlaggedRows.cell data (bankValue p r) (flag r) (cached p r) (column r) fullBias e
theorem certify (p : Params) (r : Witness) (range : p.A≤p.B ∧ 1≤p.B ∧ p.B≤16383 ∧ 1≤p.L)
    (budget : GoldbachFiniteRows.nBound p.B ≤ 2*(GoldbachFiniteRows.firstPrimes p.L).prod id)
    (card : (GoldbachFiniteRows.firstPrimes p.L).card-1=p.k)
    (bits : r.bits=GoldbachFlaggedRows.bitmap p.keys) (first : flag r 1=true)
    (keysIn : ∀ e∈p.keys.toFinset, e≤p.B)
    (columns : ∀ j : Fin 8, column r j=pack radix 32 (fun i => p.t i j))
    (zero : GoldbachChunkedScan.value r.states 0=0)
    (baseChecks : ∀j<GoldbachChunkedScan.blocks p.half, GoldbachChunkedScan.test (baseTerm p) p.half r.states j=true)
    (rowChecks : ∀e≤p.B, rowTest p r e=true)
    (records : r.scores=p.keys.map (GoldbachReflectedScore.read p.o (cached p r)))
    (scores : ∀i : Fin 32, GoldbachReflectedScore.checked 1000000000 p.k r.scores (cached p r 1) p.t i=true)
    (n : ℕ) (hn : 50000<n) (he : Even n) (lo : p.A≤cutoff n) (hi : cutoff n≤p.B) :
    1<GoldbachMiddle.mainTerm n := by
  have marked (e : ℕ) : flag r e=true ↔ e∈p.keys.toFinset := by simp only [flag,bits,GoldbachFlaggedRows.bitmap_iff]
  have cells (e : ℕ) (bound : e≤p.B) := by
    have tmp := rowChecks e bound
    simp only [rowTest,Bool.and_eq_true] at tmp
    have fast := GoldbachFlaggedRows.checked data w initial (bankValue p r) p.A p.B 0 p.keys.toFinset
      (flag r) (cached p r) (column r) fullBias e (marked e).mp
      (fun yes => by simpa [yes] using tmp.1) tmp.2
    exact rowCheck_spec (by decide) data facts w initial (bankValue p r) p.A p.B 0 p.keys.toFinset
      (flag r) (cached p r) (column r) fullBias (bound.trans range.2.2.1) fast
  have valid : Valid w (GoldbachCompactRowCert.live p.o) p.A p.B (p.B+1) (bankValue p r) :=
    promote w _ initial _ (prior:=0) range.1 (GoldbachCompactRowCert.live_domain p.o)
      (by intro e bad;omega) (fun e h => (cells e (by omega)).1)
  apply p.o.certify_even (bits:=256) (scale:=1000000000) (L:=p.L) p.keys.toFinset (flag r) (cached p r)
    (column r) p.t fullBias range.2.1 range.2.2.2 (by decide) (by decide)
    (fun _ h => GoldbachSelectedOracle.optional_spec (by decide) data facts (h.trans range.2.2.1))
    (fun _ h => (GoldbachSelectedOracle.fields (by decide) data facts (h.trans range.2.2.1)).1)
    (fun _ h => (GoldbachSelectedOracle.fields (by decide) data facts (h.trans range.2.2.1)).2.1)
    _ budget card _ columns rfl (fun e h => ⟨(marked e).mpr h,keysIn e h⟩) first _
    (fun e h => GoldbachCompactRowCert.cells p.o w _ _ (bankValue p r) _ _ _ _ _ rfl valid
      (fun j hj => (cells j hj).2) h)
    (fun i => GoldbachReflectedScore.score p.o _ _ p.keys _ p.t records i (scores i)) n hn he lo hi
  · intro e ep
    apply (mass_le p.B e ep _ (C:=16000000000) (by decide) _).trans
    · have h : (p.B:ℤ)≤16383 := by exact_mod_cast range.2.2.1
      omega
    · intro d hd
      have h := GoldbachOracleWeights1900k.abs_optional (A:=p.A) (d:=d) (by omega)
      rw [GoldbachOracleWeights1900k.optional_spec (by omega)] at h
      rw [show p.o.weight d=GoldbachLossBudget.integerWeight 256 1000000000 p.A d from
        GoldbachSelectedOracle.optional_spec (by decide) data facts (hd.trans range.2.2.1)]
      exact h
  · intro i j
    exact ⟨Int.natCast_nonneg _,Int.ofNat_le.mpr (Nat.le_of_lt (Nat.mod_lt _ (by decide)))⟩
  · rw [p.o.multiples_eq_odd (by decide : (1:ℕ).Coprime 30030),Data.oddMultiples,cached,if_pos rfl]
    simp only [Nat.div_one,Nat.mul_one]
    exact GoldbachChunkedScan.sound _ _ _ zero baseChecks
end GoldbachLowBandSeal
end

section
namespace GoldbachSealAll14999
open Finset GoldbachLowBandSeal GoldbachPackedCheck GoldbachCutoff
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def readT (xs : Array ℕ) (i j : ℕ) := (((xs[j]?).getD 0) >>> (32*i)) % 4294967296
end GoldbachBundlePrivate49
open GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem group {test : ℕ→Bool} {n k : ℕ} (ok : GoldbachIntegerWeights.allRange test n k=true) : Covered test k n := fun d lo hi => GoldbachIntegerWeights.allRange_sound test n k d lo hi ok
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def guard (p : Params) (r : Witness) (e : ℕ) := if e≤p.B then rowTest p r e else true
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem certifyAt (p : Params) (r : Witness) (count : ℕ) (cover : p.B<count) (rows : Covered (guard p r) 0 count)
    (range : p.A≤p.B ∧ 1≤p.B ∧ p.B≤16383 ∧ 1≤p.L) (budget : GoldbachFiniteRows.nBound p.B ≤ 2*(GoldbachFiniteRows.firstPrimes p.L).prod id)
    (card : (GoldbachFiniteRows.firstPrimes p.L).card-1=p.k) (bits : r.bits=GoldbachFlaggedRows.bitmap p.keys) (first : flag r 1=true)
    (keysIn : p.keys.all (fun e => decide (e≤p.B))=true) (cols : ∀j : Fin 8, column r j=GoldbachPackedMasks.pack GoldbachMaskCodes.radix 32 (fun i => p.t i j))
    (zero : GoldbachChunkedScan.value r.states 0=0) (baseCheck : GoldbachIntegerWeights.allRange (GoldbachChunkedScan.test (baseTerm p) p.half r.states) (GoldbachChunkedScan.blocks p.half) 0=true)
    (recs : r.scores=p.keys.map (GoldbachReflectedScore.read p.o (cached p r)))
    (score : ∀i : Fin 32, GoldbachReflectedScore.checked 1000000000 p.k r.scores (cached p r 1) p.t i=true)
    (n : ℕ) (hn : 50000<n) (he : Even n) (lo : p.A≤cutoff n) (hi : cutoff n≤p.B) : 1<GoldbachMiddle.mainTerm n := by
  apply GoldbachLowBandSeal.certify p r range budget card bits first _ cols zero _ _ recs score n hn he lo hi
  · intro e h; exact of_decide_eq_true (List.all_eq_true.mp keysIn e (List.mem_toFinset.mp h))
  · intro j hj; exact GoldbachIntegerWeights.allRange_sound _ _ _ _ (by omega) (by simpa using hj) baseCheck
  · intro e h; simpa [guard,h] using rows e (by omega) (by omega)
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p94 : Params := ⟨79,94,3,29,[1,17,19,23,29,37,41,43],readT #[0x0,0x72a14e604fc448e06d23d0f072a14e6072a14e6072a14e604fc448e04fc448e04fc448e06d23d0f04fc448e06d23d0f06d23d0f072a14e6072a14e604fc448e072a14e604fc448e04fc448e04fc448e04fc448e06d23d0f04fc448e06d23d0f06d23d0f072a14e604fc448e04fc448e04fc448e04fc448e06d23d0f04fc448e,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r94 : Witness := eval% build p94
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows94 : Covered (guard p94 r94) 0 128 := by
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band94 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 79≤cutoff n) (hi : cutoff n≤94) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p94 r94 128 (by decide) rows94 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p114 : Params := ⟨94,114,3,29,[1,17,19,23,29,31,41,43,47],readT #[0x0,0x72a14e6048cc26206699e0e072a14e6072a14e6072a14e6048cc262048cc262048cc26206699e0e048cc26206699e0e06699e0e072a14e6072a14e6048cc262072a14e6048cc262048cc262048cc262048cc26206699e0e048cc26206699e0e06699e0e072a14e6048cc262048cc262048cc262048cc26206699e0e048cc262,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r114 : Witness := eval% build p114
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows114 : Covered (guard p114 r114) 0 128 := by
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band114 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 94≤cutoff n) (hi : cutoff n≤114) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p114 r114 128 (by decide) rows114 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p144 : Params := ⟨114,144,4,31,[1,17,19,23,29,31,37,41,53,59,61,67],readT #[0x0,0x6d23d0f03a0fe1a05f9cb7f06d23d0f06d23d0f06d23d0f03a0fe1a03a0fe1a03a0fe1a055656d403a0fe1a05f9cb7f05f9cb7f06d23d0f06d23d0f03a0fe1a06d23d0f03a0fe1a03a0fe1a03a0fe1a03a0fe1a055656d403a0fe1a055656d405f9cb7f06d23d0f03a0fe1a03a0fe1a03a0fe1a03a0fe1a055656d403a0fe1a,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r144 : Witness := eval% build p144
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows144 : Covered (guard p144 r144) 0 256 := by
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band144 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 114≤cutoff n) (hi : cutoff n≤144) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p144 r144 256 (by decide) rows144 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p176 : Params := ⟨144,176,4,31,[1,17,19,23,29,31,37,41,43,47,59,61,67,71],readT #[0x0,0x6d23d0f038cece7055656d406332d3306d23d0f06d23d0f038cece7038cece7038cece7048cc262038cece7055656d4055656d406332d3306332d33038cece706d23d0f038cece7038cece7038cece7038cece7048cc262038cece7048cc262055656d406332d33038cece7038cece7038cece7038cece7048cc262038cece7,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r176 : Witness := eval% build p176
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows176 : Covered (guard p176 r176) 0 256 := by
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band176 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 144≤cutoff n) (hi : cutoff n≤176) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p176 r176 256 (by decide) rows176 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p212 : Params := ⟨176,212,4,31,[1,17,19,23,29,31,37,43,47,53,71,73,79,83],readT #[0x0,0x6d23d0f033643de04fc448e05f9cb7f06d23d0f06d23d0f0309f0510309f0510309f05104300c2f033643de0483b51f04fc448e0588108105f9cb7f0309f05106d23d0f0309f0510309f0510309f0510309f05104300c2f0309f05104300c2f0483b51f058810810309f0510309f0510309f0510309f05104300c2f0309f051,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r212 : Witness := eval% build p212
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows212 : Covered (guard p212 r212) 0 256 := by
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band212 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 176≤cutoff n) (hi : cutoff n≤212) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p212 r212 256 (by decide) rows212 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p252 : Params := ⟨212,252,4,31,[1,17,19,23,29,31,37,41,43,53,59,61,89,97,101,103],readT #[0x0,0x6d23d0f02c21b7a0483b51f0588108106d23d0f06d23d0f02a056fa02a056fa02b5090e03cb860902b5090e0450d38d04748e56055656d40586753002a056fa0674a14002a056fa02a056fa02a056fa02a056fa03cb860902b5090e03cb860904300c2f0547568502a056fa02a056fa02a056fa02a056fa03cb860902a056fa,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r252 : Witness := eval% build p252
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows252 : Covered (guard p252 r252) 0 256 := by
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band252 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 212≤cutoff n) (hi : cutoff n≤252) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p252 r252 256 (by decide) rows252 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p300 : Params := ⟨252,300,4,31,[1,17,19,23,29,31,37,43,47,61,67,71,73,101,103,107,109],readT #[0x0,0x6d23d0f02b5090e0450d38d0547568506d23d0f06d23d0f0283b2ff0283b2ff0283b2ff037198ee0283b2ff041543a4041543a4050a2b4b050a2b4b0283b2ff05f9cb7f0283b2ff0283b2ff0283b2ff0283b2ff036e6e600283b2ff036e6e6003cb8609048cc2620283b2ff0283b2ff0283b2ff0283b2ff036e6e600283b2ff,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r300 : Witness := eval% build p300
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows300 : Covered (guard p300 r300) 0 512 := by
  apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band300 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 252≤cutoff n) (hi : cutoff n≤300) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p300 r300 512 (by decide) rows300 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p364 : Params := ⟨300,364,4,31,[1,17,19,23,29,31,37,41,43,53,59,73,79,83,89,127,131,137,139,323],readT #[0x0,0x6d23d0f023c0d0b0450d38d050a2b4b05efcb4b06d23d0f0203e0670203e06702135aa702fc2ac90227fa4e036e6e60038cece704300c2f048cc2620203e06705a9992a0203e0670203e0670203e0670203e06702f362a502135aa702f362a503565e63041543a40203e0670203e0670203e0670203e06702f362a50203e067,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r364 : Witness := eval% build p364
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows364 : Covered (guard p364 r364) 0 512 := by
  apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band364 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 300≤cutoff n) (hi : cutoff n≤364) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p364 r364 512 (by decide) rows364 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p416 : Params := ⟨364,416,4,31,[1,17,19,23,29,31,37,41,43,47,61,67,89,97,101,103,139,149,151,157,323,391],readT #[0x0,0x6d23d0f0203e0670434ae95050a2b4b05a9992a05f9cb7f01dfb5ec01dfb5ec01ee740b02a9859b01f1d7dd03282fa8035282c803fcbcd7041543a401dfb5ec04fb053601dfb5ec01dfb5ec01dfb5ec01dfb5ec02a9859b01ee740b02a9859b02f362a503bbc75d01dfb5ec01dfb5ec01dfb5ec01dfb5ec02a9859b01dfb5ec,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r416 : Witness := eval% build p416
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows416 : Covered (guard p416 r416) 0 512 := by
  apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band416 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 364≤cutoff n) (hi : cutoff n≤416) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p416 r416 512 (by decide) rows416 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p470 : Params := ⟨416,470,4,31,[1,17,19,29,31,37,41,43,47,53,71,73,97,101,103,107,157,163,167,173,323,391,437],readT #[0x0,0x69187bf01ee740b03d0594d04711cf5055656d405d3ec4a01bc7b6f01bc7b6f01c91adc02a056fa01dfb5ec02f362a5035282c803a0fe1a03fcbcd701bc7b6f04b7d03901bc7b6f01bc7b6f01bc7b6f01bc7b6f0296911c01c91adc0296911c02d19304037256ac01bc7b6f01bc7b6f01bc7b6f01bc7b6f0296911c01bc7b6f,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r470 : Witness := eval% build p470
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows470 : Covered (guard p470 r470) 0 512 := by
  apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band470 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 416≤cutoff n) (hi : cutoff n≤470) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p470 r470 512 (by decide) rows470 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p534 : Params := ⟨470,534,5,37,[1,17,19,23,29,31,37,41,43,47,53,59,61,79,83,107,109,113,127,131,179,181,191,193,197,323,391,437,493,527],readT #[0x0,0x5f9cb7f01b8762a036e6e6004201bfe04ca5986051069a70197b9050197b905019b4034023c0d0b01a4b22002a056fa02b9e640033643de0366a7650197b9050420dfda0197b9050197b9050197b9050197b9050231dacc019b40340231dacc028ea487031489e80197b9050197b9050197b9050197b9050231dacc0197b905,0x0,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r534 : Witness := eval% build p534
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows534 : Covered (guard p534 r534) 0 1024 := by
  apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band534 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 470≤cutoff n) (hi : cutoff n≤534) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p534 r534 1024 (by decide) rows534 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p572 : Params := ⟨534,572,5,37,[1,17,19,23,31,37,41,43,47,53,59,61,67,83,89,127,131,137,139,191,193,197,199,211,323,391,437,493,527,551],readT #[0x0,0x597a43c01a4b2200337607803fcbcd7049ed7ac04fc448e0173a5a30173a5a3018710db022179990197b905028ea48702aedbc0031cf2fe033d2a370173a5a303e406660173a5a30173a5a30173a5a30173a5a30203e067018710db0203e0670260f35402ec7c7d0173a5a30173a5a30173a5a30173a5a30203e0670173a5a3,0x0,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r572 : Witness := eval% build p572
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows572 : Covered (guard p572 r572) 0 1024 := by
  apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band572 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 534≤cutoff n) (hi : cutoff n≤572) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p572 r572 1024 (by decide) rows572 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p622 : Params := ⟨572,622,5,37,[1,17,19,23,29,37,41,43,47,53,59,61,67,71,73,89,97,127,131,137,139,149,211,223,227,229,233,323,391,437,493,527,551,589],readT #[0x0,0x5881081018710db02f362a503bbc75d0469fe790496c434015f008b015f008b016b7f6802217999016e2a82027b5f1402a9859b0309f051031489e8015f008b03cb8609015f008b015f008b015f008b015f008b02018027016b7f6802018027024a9abd02c00109015f008b015f008b015f008b015f008b02018027015f008b,0x0,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r622 : Witness := eval% build p622
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows622 : Covered (guard p622 r622) 0 1024 := by
  apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band622 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 572≤cutoff n) (hi : cutoff n≤622) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p622 r622 1024 (by decide) rows622 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p684 : Params := ⟨622,684,5,37,[1,17,19,23,31,37,41,43,47,53,59,61,67,71,73,79,101,103,137,139,149,151,157,229,233,239,241,251,323,391,437,493,527,551,589,629,667],readT #[0x0,0x55656d4017e819002d5504c038ea80a042e15e90474dde8014aae01014aae010158636601fe601901665fdf025432040285fe1f02c00109030a6504014aae01038cece7014aae01014aae01014aae01014aae0101dfb5ec0158636601dfb5ec0227fa4e02b06bc2014aae01014aae01014aae01014aae0101dfb5ec014aae01,0x0,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r684 : Witness := eval% build p684
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows684 : Covered (guard p684 r684) 0 1024 := by
  apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band684 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 622≤cutoff n) (hi : cutoff n≤684) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p684 r684 1024 (by decide) rows684 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p752 : Params := ⟨684,752,5,37,[1,19,23,29,37,41,43,47,53,59,61,67,71,73,79,83,109,113,151,157,163,167,173,251,257,263,269,271,323,391,437,493,527,551,589,629,667,697],readT #[0x0,0x4e0d7e30158636602a9859b0327e4e403cf92d9040eec9d0136e8a50136e8a5013f652601d1eabd015120f2021dc0b6025432040296911c02bf55ca0136e8a503565e630136e8a50136e8a50136e8a50136e8a501bc7b6f013f652601bc7b6f0203fcbf027d81960136e8a50136e8a50136e8a50136e8a501bc7b6f0136e8a5,0x9a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r752 : Witness := eval% build p752
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows752 : Covered (guard p752 r752) 0 1024 := by
  apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band752 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 684≤cutoff n) (hi : cutoff n≤752) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p752 r752 1024 (by decide) rows752 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p806 : Params := ⟨752,806,5,37,[1,19,23,29,31,37,43,47,53,59,61,67,71,73,79,83,89,97,127,163,167,173,179,181,269,271,277,281,283,323,391,437,493,527,551,589,629,667,697],readT #[0x0,0x4b497a40151b0e7028b2572031489e803a2614103cb86090128b3d40128b3d40133347901b8762a013c97fd0201802702283aaa026f010c0296394e0128b3d4030fccf40128b3d40128b3d40128b3d40128b3d401a5a0d90133347901a5a0d901dfb5ec023c0d0b0128b3d40128b3d40128b3d40128b3d401a5a0d90128b3d4,0x9a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r806 : Witness := eval% build p806
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows806 : Covered (guard p806 r806) 0 1024 := by
  apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band806 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 752≤cutoff n) (hi : cutoff n≤806) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p806 r806 1024 (by decide) rows806 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p870 : Params := ⟨806,870,5,37,[1,19,23,29,31,47,53,59,61,67,71,73,79,83,89,97,101,127,131,179,181,191,193,197,293,307,311,313,317,323,391,437,493,527,551,589,629,667,697],readT #[0x0,0x471ac210151b0e70263285b02f6dba70375975503a0fe1a010c2ba9010c2ba90118fe5901a5a0d90128b3d401e2b1c802283aaa024ff1a5028869a6010c2ba902ff22a5010c2ba9010c2ba9010c2ba9010c2ba90197b9050118fe590197b90501cfc22e022e24a4010c2ba9010c2ba9010c2ba9010c2ba90197b905010c2ba9,0x9a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r870 : Witness := eval% build p870
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows870 : Covered (guard p870 r870) 0 1024 := by
  apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band870 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 806≤cutoff n) (hi : cutoff n≤870) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p870 r870 1024 (by decide) rows870 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p922 : Params := ⟨870,922,5,37,[1,23,29,31,41,43,53,59,61,67,71,73,79,83,89,97,101,103,137,191,193,197,199,211,311,313,317,323,331,337,391,437,493,527,551,589,629,667,697],readT #[0x0,0x43298c8013f65260260f35402de7c34035519cb0387c2d40101eb3e0101eb3e010c2ba90197b905011a681601d28c1a021c04cb022e24a40270d81e0101eb3e02d6e1d20101eb3e0101eb3e0101eb3e0101eb3e0173a5a3010c2ba9017f4b0401c667c2022179990101eb3e0101eb3e0101eb3e0101eb3e0173a5a30101eb3e,0x9a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r922 : Witness := eval% build p922
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows922 : Covered (guard p922 r922) 0 1024 := by
  apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band922 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 870≤cutoff n) (hi : cutoff n≤922) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p922 r922 1024 (by decide) rows922 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p992 : Params := ⟨922,992,5,37,[1,29,31,37,53,59,61,67,71,73,79,83,89,97,101,103,107,109,149,199,211,223,227,229,323,331,337,347,349,353,391,437,493,527,551,589,629,667,697],readT #[0x0,0x40ff883013f65260254320402b3f1100332d8bd03565e6300faa89000faa8900101eb3e017f4b04010bed2901cfc22e01f8e808022a1773024ff1a500faa89002b7660100faa89000faa89000faa89000faa89001667a1f0101eb3e01667a1f01ad6f7b020182fc00faa89000faa89000faa89000faa89001667a1f00faa890,0x9a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0009a6ba0,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r992 : Witness := eval% build p992
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows992 : Covered (guard p992 r992) 0 1024 := by
  apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band992 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 922≤cutoff n) (hi : cutoff n≤992) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p992 r992 1024 (by decide) rows992 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p1078 : Params := ⟨992,1078,5,37,[1,23,29,31,41,47,59,61,67,71,73,79,83,89,97,101,103,107,109,113,223,227,229,233,239,323,367,373,379,383,389,391,437,493,527,551,589,629,667,697,703],readT #[0x0,0x3cb860901256dcc0231dacc02a62696030157760324f32800e691e600e691e600f6320d016b7f680100da6f01be2e2401db1ebd020bd893022a177300e691e60296911c00e691e600e691e600e691e600e691e6015c97f300f6320d015c97f3019ee2d901ee740b00e691e600e691e600e691e600e691e6015c97f300e691e6,0x9a6ba00097ecff009a6ba0009a6ba0009a6ba0009a6ba00097ecff0097ecff0097ecff009a6ba00097ecff009a6ba0009a6ba0009a6ba0009a6ba00097ecff009a6ba00097ecff0097ecff0097ecff0097ecff009a6ba00097ecff009a6ba0009a6ba0009a6ba00097ecff0097ecff0097ecff0097ecff009a6ba00097ecff,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r1078 : Witness := eval% build p1078
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows1078 : Covered (guard p1078 r1078) 0 2048 := by
  apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band1078 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 992≤cutoff n) (hi : cutoff n≤1078) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p1078 r1078 2048 (by decide) rows1078 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p1166 : Params := ⟨1078,1166,5,37,[1,29,31,41,43,53,67,71,73,79,83,89,97,101,103,107,109,113,127,131,167,173,239,241,251,257,263,323,389,391,397,401,409,419,437,493,527,551,589,629,667,697,703],readT #[0x0,0x39f3ce40113dcbf0205dd270278c35d02d709bc02ff686a00db75d200db75d200e492f7015854f600f6c83701abcf9b01c0c4c701f1fa410210ec8000db75d20268055000db75d200db75d200db75d200db75d2013e7e6e00e492f7013e7e6e017248a801c18b5400db75d200db75d200db75d200db75d2013e7e6e00db75d2,0x9a6ba00097ecff009a6ba0009a6ba0009a6ba0009a6ba00097ecff0097ecff0097ecff009a6ba00097ecff009a6ba0009a6ba0009a6ba0009a6ba00097ecff009a6ba00097ecff0097ecff0097ecff0097ecff009a6ba00097ecff009a6ba0009a6ba0009a6ba00097ecff0097ecff0097ecff0097ecff009a6ba00097ecff,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r1166 : Witness := eval% build p1166
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows1166 : Covered (guard p1166 r1166) 0 2048 := by
  apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band1166 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 1078≤cutoff n) (hi : cutoff n≤1166) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p1166 r1166 2048 (by decide) rows1166 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p1256 : Params := ⟨1166,1256,5,37,[1,31,41,43,47,67,71,73,79,83,89,97,101,103,107,109,127,131,137,139,181,257,263,269,271,277,323,391,419,421,431,433,437,439,493,527,551,589,629,667,697,703],readT #[0x0,0x36564ff0108173301f5d6a2024ff1a502af1dda02c9f09200d2501700d2501700d66a86013e7e6e00f6c837017cf8f101b7ed0f01c46ecc020182fc00d25017024aa8da00d2501700d2501700d2501700d250170133347900d66a8601345acb0167802a01a7b14f00d2501700d2501700d2501700d250170133347900d25017,0x9a6ba00097ecff009a6ba0009a6ba0009a6ba0009a6ba00097ecff0097ecff0097ecff009a6ba00097ecff009a6ba0009a6ba0009a6ba0009a6ba00097ecff009a6ba00097ecff0097ecff0097ecff0097ecff009a6ba00097ecff009a6ba0009a6ba0009a6ba00097ecff0097ecff0097ecff0097ecff009a6ba00097ecff,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r1256 : Witness := eval% build p1256
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows1256 : Covered (guard p1256 r1256) 0 2048 := by
  apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band1256 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 1166≤cutoff n) (hi : cutoff n≤1256) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p1256 r1256 2048 (by decide) rows1256 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p1362 : Params := ⟨1256,1362,5,37,[1,29,37,47,53,61,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,277,281,283,293,307,323,391,437,457,461,463,467,479,493,527,551,589,629,667,697,703,713],readT #[0x0,0x33643de0100da6f01d7715f023052200285915702a09b9500c23f5d00c23f5d00cb6e310131773b00d6520a0170cb9601872dce01b6928801d925c700c23f5d022c8b6e00c23f5d00c23f5d00c23f5d00c23f5d011a681600cb6e31011d8ee001585fd5019b403400c23f5d00c23f5d00c23f5d00c23f5d011a681600c23f5d,0x9a6ba00095c421009a6ba0009a6ba0009a6ba0009a6ba00095c4210095c4210095c421009a6ba00095c421009a6ba0009a6ba0009a6ba0009a6ba00095c421009a6ba00095c4210095c4210095c4210095c421009a6ba00095c421009a6ba0009a6ba0009a6ba00095c4210095c4210095c4210095c421009a6ba00095c421,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r1362 : Witness := eval% build p1362
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows1362 : Covered (guard p1362 r1362) 0 2048 := by
  apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band1362 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 1256≤cutoff n) (hi : cutoff n≤1362) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p1362 r1362 2048 (by decide) rows1362 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p1468 : Params := ⟨1362,1468,5,37,[1,37,41,43,53,67,79,89,97,101,103,107,113,127,131,137,139,149,151,157,307,311,313,317,323,331,391,437,491,493,499,503,509,521,527,551,589,629,667,697,703,713,731],readT #[0x0,0x309f05100fd6f8501c96428021c7b9002669eb60283b2ff00b7887300b6e8b200c0ea2f011d8ee000c9451f0162317c01773dd801a793ee01bdc95e00b6e8b20208c58700b6e8b200b6e8b200b6e8b200b6e8b201083e1500c0ea2f010c2ba9014ab8a00184c0a400b6e8b200b6e8b200b6e8b200b6e8b201083e1500b6e8b2,0x9a6ba0008d28ac009a6ba0009a6ba0009a6ba0009a6ba0008d28ac008d28ac008d28ac009a6ba0008d28ac009a6ba0009a6ba0009a6ba0009a6ba0008d28ac009a6ba0008d28ac008d28ac008d28ac008d28ac009a6ba0008d28ac009a6ba0009a6ba0009a6ba0008d28ac008d28ac008d28ac008d28ac009a6ba0008d28ac,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r1468 : Witness := eval% build p1468
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows1468 : Covered (guard p1468 r1468) 0 2048 := by
  apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band1468 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 1362≤cutoff n) (hi : cutoff n≤1468) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p1468 r1468 2048 (by decide) rows1468 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p1588 : Params := ⟨1468,1588,5,37,[1,37,43,53,59,61,71,97,101,103,107,109,127,131,137,139,149,151,157,163,167,227,323,331,337,347,349,353,391,437,493,527,541,547,551,557,563,569,589,629,667,697,703,713,731],readT #[0x0,0x2e905dc00f6c83701b220c902009247024b910d0260480800aa59cc00a9e5e400b3abd90114430c00c746660155cf9f0170cb96018c71f701aaa8de00a9e5e401f204cc00a9e5e400a9e5e400a9e5e400a9e5e400faa89000b3abd900fe1e650133193d016b7f6800a9e5e400a9e5e400a9e5e400a9e5e400faa89000a9e5e4,0x9a6ba0008d28ac009a6ba0009a6ba0009a6ba0009a6ba0008d28ac008d28ac008d28ac009a6ba0008d28ac009a6ba0009a6ba0009a6ba0009a6ba0008d28ac009a6ba0008d28ac008d28ac008d28ac008d28ac009a6ba0008d28ac009a6ba0009a6ba0009a6ba0008d28ac008d28ac008d28ac008d28ac009a6ba0008d28ac,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r1588 : Witness := eval% build p1588
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows1588 : Covered (guard p1588 r1588) 0 2048 := by
  apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band1588 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 1468≤cutoff n) (hi : cutoff n≤1588) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p1588 r1588 2048 (by decide) rows1588 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p1764 : Params := ⟨1588,1764,5,37,[1,53,59,61,67,79,97,101,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,323,353,359,367,373,379,391,437,493,527,551,589,593,599,601,607,613,629,667,697,703,713,731,779,799],readT #[0x0,0x2a056fa00d6520a018a409e01e07fe702229c040230e29b009f16b9009f16b900a6905700faa89000bbf4f00133193d0158ff37016a2b09018c71f7009f16b901d05f4c009f16b9009f16b9009f16b9009f16b900ed818700a6905700ef9502011eae9e01538214009f16b9009f16b9009f16b9009f16b900ed8187009f16b9,0x9a6ba000875db6009a6ba0009a6ba0009a6ba0009a6ba000875db600875db600875db6009a6ba000875db6009a6ba0009a6ba0009a6ba0009a6ba000875db6009a6ba000875db600875db600875db600875db6009a6ba000875db6009a6ba0009a6ba0009a6ba000875db600875db600875db600875db6009a6ba000875db6,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r1764 : Witness := eval% build p1764
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows1764 : Covered (guard p1764 r1764) 0 2048 := by
  apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band1764 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 1588≤cutoff n) (hi : cutoff n≤1764) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p1764 r1764 2048 (by decide) rows1764 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p1918 : Params := ⟨1764,1918,6,41,[1,41,47,53,67,71,73,101,103,107,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,323,389,391,397,401,409,419,421,437,493,527,551,589,629,641,643,647,653,659,661,667,697,703,713,731,779,799,817,851,893,899,901,943],readT #[0x0,0x288981300c746660175757c01bdf60401fb8193020cfc9800961c430093cc7a009a571a00e691e600af01f1011eae9e013bc59d01568c9301714b0a0093cc7a01ac2c670093cc7a0093cc7a0093cc7a0093cc7a00d738a3009a571a00dc5007010d1003013cddb70093cc7a0093cc7a0093cc7a0093cc7a00d738a30093cc7a,0x875db60076c7b000875db600875db600875db600875db60071edbe0076c7b00076c7b000875db60076c7b000875db600875db600875db600875db60071edbe00875db60071edbe0071edbe0076c7b00076c7b000875db60076c7b000875db600875db600875db60071edbe0071edbe0071edbe0076c7b000875db60071edbe,0x0,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r1918 : Witness := eval% build p1918
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows1918 : Covered (guard p1918 r1918) 0 2048 := by
  apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band1918 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 1764≤cutoff n) (hi : cutoff n≤1918) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p1918 r1918 2048 (by decide) rows1918 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p2046 : Params := ⟨1918,2046,6,41,[1,53,59,67,71,73,79,89,109,113,127,131,137,139,149,151,163,167,173,179,181,191,193,197,199,211,223,323,391,419,421,431,433,437,439,443,493,527,551,589,629,667,683,691,697,701,703,709,713,719,727,731,779,799,817,851,893,899,901,943,989,1003],readT #[0x0,0x26c06f300c154ff016a815d01abc1d501e6a80d01faf0ee008a74ad00897d7e0091febd00dc500700a5425801151547012ac7230145436c016022f300897d7e019924d900897d7e00897d7e00897d7e00897d7e00cff50f0091febd00d2501700fb0d700128b3d400897d7e00897d7e00897d7e00897d7e00cff50f00897d7e,0x875db60071a90300875db600875db600875db600875db60070bb9f0071a9030071a90300875db60071a90300875db600875db600875db600875db60070bb9f00875db60070bb9f0070bb9f0071a9030071a90300875db60071a90300875db600875db600875db60070bb9f0070bb9f0070bb9f0071a90300875db60070bb9f,0x0,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r2046 : Witness := eval% build p2046
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows2046 : Covered (guard p2046 r2046) 0 2048 := by
  apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band2046 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 1918≤cutoff n) (hi : cutoff n≤2046) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p2046 r2046 2048 (by decide) rows2046 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p2176 : Params := ⟨2046,2176,6,41,[1,59,61,71,73,79,83,97,101,131,137,139,149,151,157,173,179,181,191,193,197,199,211,223,227,229,233,311,323,391,437,439,443,449,457,461,463,493,527,551,589,629,667,697,703,713,727,731,733,739,743,751,757,779,799,817,851,893,899,901,943,989,1003,1007],readT #[0x0,0x24adef100bbf4f0014d0f3b01906d9c01d05f4c01e1fb060085c7fe00852f93008c2cd700d3f35600a1662001064023011bd25d013353c9014b66fc00852f93017d6ff700852f9300852f9300852f9300852f9300c94124008c2cd700ca215400f01b2e01192b8c00852f9300852f9300852f9300852f9300c9412400852f93,0x875db60070bb9f00875db600875db600875db600875db6006e63520070bb9f0070bb9f00875db60070bb9f00875db600875db600875db600875db6006e635200875db6006e6352006e63520070bb9f0070bb9f00875db60070bb9f00875db600875db600875db6006e6352006e6352006e63520070bb9f00875db6006e6352,0x0,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r2176 : Witness := eval% build p2176
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows2176 : Covered (guard p2176 r2176) 0 4096 := by
  apply join 2048
  all_goals apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band2176 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 2046≤cutoff n) (hi : cutoff n≤2176) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p2176 r2176 4096 (by decide) rows2176 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p2352 : Params := ⟨2176,2352,6,41,[1,59,61,67,79,83,89,103,107,127,139,149,151,157,163,167,181,191,193,197,199,211,223,227,229,233,239,241,323,391,437,479,487,491,493,499,503,509,527,551,589,629,667,697,703,713,731,779,787,797,799,809,811,817,821,823,851,893,899,901,943,989,1003,1007,1037,1073,1081],readT #[0x0,0x2302eca00b3abd9014537050181073601b78e4d01c4e052007c9907007c182c0086ef2100ca215400940b6f00f762d2011515470128a0d6013e231a007c182c016dfc52007c182c007c182c007c182c007c182c00b788730086ef2100bb74f000e7bdd5010dd654007c182c007c182c007c182c007c182c00b78873007c182c,0x875db60069a26900875db600875db600875db600875db60066a7600069a2690069a26900875db60069a26900875db600875db600875db600875db60066a76000875db60066a7600066a7600069a2690069a26900875db60069a26900875db600875db600875db60066a7600066a7600066a7600069a26900875db60066a760,0x0,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r2352 : Witness := eval% build p2352
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows2352 : Covered (guard p2352 r2352) 0 4096 := by
  apply join 2048
  all_goals apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band2352 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 2176≤cutoff n) (hi : cutoff n≤2352) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p2352 r2352 4096 (by decide) rows2352 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p2558 : Params := ⟨2352,2558,6,41,[1,67,71,73,83,89,97,113,137,139,151,157,163,167,173,179,197,199,211,223,227,229,233,239,241,251,257,263,323,391,437,493,521,523,527,541,547,551,557,563,589,629,667,697,703,713,731,779,799,817,851,853,857,859,863,877,881,893,899,901,943,989,1003,1007,1037,1073,1081,1121,1139],readT #[0x0,0x2093a4f00ad85a90133193d016cf41b019f7cae01b0539d00758f32007556f1007fe01c00c33179008f168b00ed62ee0100e929011bd9ce012c5a1a007556f1015c97f3007556f1007556f1007556f1007556f100aa59cc007fe01c00add99900d9483500ff72fe007556f1007556f1007556f1007556f100aa59cc007556f1,0x875db60066a76000875db600875db600875db600875db60063b0ea0065b8d70066a76000875db60066a76000875db600875db600875db600875db60063b0ea00875db60063b0ea0063b0ea0065b8d70065b8d700875db60066a76000875db600875db600875db60063b0ea0063b0ea0063b0ea0065b8d700875db60063b0ea,0x0,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r2558 : Witness := eval% build p2558
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows2558 : Covered (guard p2558 r2558) 0 4096 := by
  apply join 2048
  all_goals apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band2558 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 2352≤cutoff n) (hi : cutoff n≤2558) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p2558 r2558 4096 (by decide) rows2558 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p2814 : Params := ⟨2558,2814,6,41,[1,71,73,79,83,101,103,107,127,149,151,167,173,179,181,191,193,223,227,229,233,239,241,257,263,269,271,277,281,323,391,437,493,527,551,563,569,571,577,587,589,593,629,667,697,703,713,731,779,799,893,899,901,941,943,947,953,967,971,977,989,1003,1007,1037,1073,1081,1121,1139,1147,1159,1207],readT #[0x0,0x1ecc31100a2d5c7011bd25d0156628501845d4e01907119006b9ace006b0809007afdf900b7481b0086ef2100dc9d5100f25e430107d02401192b8c006b080901413314006b0809006b0809006b0809006b080900a31e0f007afdf900a48fb000cf4e7500ecff99006b0809006b0809006b0809006b080900a31e0f006b0809,0x875db6006389be00875db600875db600875db600875db600607fe30060af1a006389be00875db6006389be00875db600875db600875db600875db600607fe300875db600607fe300607fe30060af1a0060af1a00875db6006389be00875db600875db600875db600607fe300607fe300607fe30060af1a00875db600607fe3,0x0,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r2814 : Witness := eval% build p2814
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows2814 : Covered (guard p2814 r2814) 0 4096 := by
  apply join 2048
  all_goals apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band2814 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 2558≤cutoff n) (hi : cutoff n≤2814) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p2814 r2814 4096 (by decide) rows2814 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p3094 : Params := ⟨2814,3094,6,41,[1,79,89,101,103,107,109,113,137,163,167,191,193,197,199,211,223,239,241,251,257,263,269,283,293,307,311,313,317,323,391,437,493,527,551,589,619,629,631,641,643,647,653,667,697,703,713,731,779,799,817,943,989,1003,1007,1033,1037,1039,1049,1051,1061,1063,1073,1081,1121,1139,1147,1159,1189,1207,1219,1241],readT #[0x0,0x1d094c60091e1a5010a9a3b01402c37016a49fd017648c600639caa00639caa006c9b9900a4aa01007f3bf700cc9c3600e0392000f406b00106677700639caa012c811c00639caa00639caa00639caa00639caa009680fe006c9b990098da1800bae37f00da4b0500639caa00639caa00639caa00639caa009680fe00639caa,0x875db60060093a0083383500875db600875db600875db6005c8067005e5b620060093a0081fedc0060093a008338350083383500875db600875db6005c806700875db6005c8067005c8067005e5b62005e5b620081fedc0060093a0081fedc0083383500875db6005c8067005c8067005c8067005e5b620081fedc005c8067,0x0,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r3094 : Witness := eval% build p3094
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows3094 : Covered (guard p3094 r3094) 0 4096 := by
  apply join 2048
  all_goals apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band3094 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 2814≤cutoff n) (hi : cutoff n≤3094) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p3094 r3094 4096 (by decide) rows3094 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p3352 : Params := ⟨3094,3352,6,41,[1,79,83,89,97,109,113,127,149,151,179,181,199,211,223,227,229,233,263,269,271,277,281,283,307,311,313,317,323,331,337,391,437,493,527,551,589,629,667,673,677,683,691,697,701,703,709,713,731,779,799,817,851,893,1037,1073,1081,1121,1123,1129,1139,1147,1151,1153,1159,1163,1171,1189,1207,1219,1241,1247,1271,1273,1343],readT #[0x0,0x1b02373008c2cd700f762d20127140a01505aa0015d0e88005c20e2005b73e60068a8ff009e0e1b00778ee600bff27a00d0748a00e4bf5700f216a1005b73e60116a2fd005b73e6005b73e6005b73e6005b73e6008bc4ae0068a8ff008f94e600afad6a00ccf881005b73e6005b73e6005b73e6005b73e6008bc4ae005b73e6,0x875db6005bd86e0081fedc00875db600875db600875db60057492400574924005bd86e007cc9df005bd86e0081fedc0081fedc00875db600875db60057492400875db600574924005749240057492400574924007cc9df005bd86e007cc9df0081fedc00875db600574924005749240057492400574924007cc9df00574924,0x0,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r3352 : Witness := eval% build p3352
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows3352 : Covered (guard p3352 r3352) 0 4096 := by
  apply join 2048
  all_goals apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band3352 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 3094≤cutoff n) (hi : cutoff n≤3352) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p3352 r3352 4096 (by decide) rows3352 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p3652 : Params := ⟨3352,3652,6,41,[1,101,103,107,127,131,137,139,163,193,197,223,227,229,233,239,241,281,283,293,307,311,313,323,337,347,349,353,359,367,391,437,493,527,551,589,629,667,697,703,713,731,733,739,743,751,757,761,779,799,817,851,893,901,1121,1139,1147,1159,1189,1207,1219,1223,1229,1231,1237,1241,1247,1249,1259,1271,1273,1333,1343,1349,1357],readT #[0x0,0x1977a7c0086ef2100ed62ee01187630013f1a0d014ad9ec00569211005582e10062e66a0098342400705fa500b4639a00c66d3d00dbb56700e686bb005582e10107938f005582e1005582e1005582e1005582e10084037f0062e66a0086afac00a5a5db00c178ad005582e1005582e1005582e1005582e10084037f005582e1,0x875db600574924007cc9df00875db600875db600875db6005584390056418700574924007b8d0800574924007cc9df007cc9df00875db600875db60055843900875db600558439005584390056418700564187007b8d0800574924007b8d08007cc9df00875db600558439005584390055843900564187007b8d0800558439,0x0,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r3652 : Witness := eval% build p3652
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows3652 : Covered (guard p3652 r3652) 0 4096 := by
  apply join 2048
  all_goals apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band3652 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 3352≤cutoff n) (hi : cutoff n≤3652) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p3652 r3652 4096 (by decide) rows3652 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p4044 : Params := ⟨3652,4044,6,41,[1,101,103,107,113,131,149,151,179,239,241,251,257,263,269,313,317,323,331,337,347,349,373,379,383,389,391,397,401,437,493,527,551,589,629,667,697,703,713,731,779,799,809,811,817,821,823,827,829,851,893,899,901,943,989,1219,1241,1247,1271,1273,1333,1343,1349,1357,1361,1363,1367,1373,1381,1387,1399,1403,1409,1411,1457,1501],readT #[0x0,0x179bdde007f3bf700d7f06b010296bc0129ba2d0131ee27004f0dbf004de4ce005be520008f94e600673a7000a9779600b6794100c8465300d3e201004de4ce00f1296e004de4ce004de4ce004de4ce004de4ce007a905d005be520007c182c00999d3300b23586004de4ce004de4ce004de4ce004de4ce007a905d004de4ce,0x875db600545c8e0076c7b000875db600875db600875db6004f5f5e004f82a80053c9a40071edbe00545c8e0076c7b00076c7b000875db600875db6004f5f5e00875db6004f5f5e004f5f5e004f82a8004f82a80071a9030053c9a40071edbe0076c7b000875db6004f5f5e004f5f5e004f5f5e004f82a80071a903004f5f5e,0x0,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r4044 : Witness := eval% build p4044
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows4044 : Covered (guard p4044 r4044) 0 4096 := by
  apply join 2048
  all_goals apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band4044 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 3652≤cutoff n) (hi : cutoff n≤4044) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p4044 r4044 4096 (by decide) rows4044 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p4484 : Params := ⟨4044,4484,6,41,[1,113,127,131,149,157,163,167,197,239,269,271,277,281,283,293,323,347,349,353,359,367,373,391,409,419,421,431,433,437,439,493,527,551,589,629,667,697,703,713,731,779,799,817,851,893,899,901,907,911,919,929,937,941,943,989,1003,1007,1037,1349,1357,1363,1387,1403,1411,1457,1499,1501,1511,1513,1517,1523,1531,1537,1541,1543,1549,1577,1591,1649],readT #[0x0,0x15d30f200735ef100cb4e7c00f0d0090112045f011afc8b0048618600483895005622810082500600618c7e00999d3300ab32b900bbdd7700c7a6090048389500e10b4a00483895004838950048389500483895006e896600562281007169c4008fd4a300a43b7400483895004838950048389500483895006e896600483895,0x875db6004da32c0071a90300875db600875db600875db6004952020049978c004da32c006cbcfe004da32c0071a9030071a90300875db600875db60049520200875db600495202004952020049978c0049978c006b7ba8004da32c006cbcfe0071a90300875db60049520200495202004952020049978c006b7ba800495202,0x0,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r4484 : Witness := eval% build p4484
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows4484 : Covered (guard p4484 r4484) 0 8192 := by
  apply join 4096
  all_goals apply join 2048
  all_goals apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band4484 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 4044≤cutoff n) (hi : cutoff n≤4484) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p4484 r4484 8192 (by decide) rows4484 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p4938 : Params := ⟨4484,4938,6,41,[1,127,137,139,163,173,179,181,263,293,307,311,313,317,323,331,383,389,391,397,401,409,419,437,449,457,461,463,467,479,493,527,551,589,629,667,697,703,713,731,779,799,817,899,901,943,989,991,997,1003,1007,1009,1013,1019,1021,1037,1073,1081,1501,1513,1517,1537,1541,1577,1591,1633,1643,1649,1657,1663,1667,1669,1679,1691,1693,1697,1711,1717,1751],readT #[0x0,0x1474559006b194700bcfd3000dc1a4200fe7b6d010651420042e4970042d6a6004fd301007918830059b64d008ec13a009d2ba800ab6fbb00b670e30042d6a600cff50f0042d6a60042d6a60042d6a60042d6a60066c3f9004fd3010068ae3700850a580098236e0042d6a60042d6a60042d6a60042d6a60066c3f90042d6a6,0x875db600495202006e63520085bf4100875db600875db60045d8650044c21900486eee0068aa0600495202006e6352006e63520085bf410085bf410044c21900875db60044c2190044c2190044c2190044c2190066a76000479f6c0067466a006e63520085bf410044c2190044c2190044c2190044c2190066a7600044c219,0x0,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r4938 : Witness := eval% build p4938
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows4938 : Covered (guard p4938 r4938) 0 8192 := by
  apply join 4096
  all_goals apply join 2048
  all_goals apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band4938 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 4484≤cutoff n) (hi : cutoff n≤4938) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p4938 r4938 8192 (by decide) rows4938 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p5446 : Params := ⟨4938,5446,6,41,[1,137,139,149,151,191,193,197,199,239,293,323,331,337,347,349,353,359,391,419,421,431,433,437,439,443,493,499,503,509,521,523,527,541,551,589,629,667,697,703,713,731,779,799,817,851,989,1003,1007,1037,1073,1081,1091,1093,1097,1103,1109,1117,1121,1139,1147,1159,1207,1649,1679,1691,1711,1717,1739,1751,1763,1769,1817,1819,1823,1829,1831,1843,1847,1853,1861,1867,1871,1921],readT #[0x0,0x13531fd00642ec600ae137e00cefe5800ef19da00f8bdb9003d6ba1003d6ba10048ade100714bbb0055363500853c0b0090ee91009fbb3400a7d242003d6ba100c200ef003d6ba1003d6ba1003d6ba1003d6ba1005f84770048ade10061c3610078dc63008c6871003d6ba1003d6ba1003d6ba1003d6ba1005f8477003d6ba1,0x875db60043ec6a0069aa0b007d3de000875db600875db60040649b004015770043e61e00628d920043ec6a0069aa0b0069aa0b007d3de0007d3de00040157700875db6004015770040157700401577004015770060af1a00438cf800628d920069aa0b007d3de00040157700401577004015770040157700607fe300401577,0x0,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r5446 : Witness := eval% build p5446
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows5446 : Covered (guard p5446 r5446) 0 8192 := by
  apply join 4096
  all_goals apply join 2048
  all_goals apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band5446 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 4938≤cutoff n) (hi : cutoff n≤5446) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p5446 r5446 8192 (by decide) rows5446 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p6044 : Params := ⟨5446,6044,6,41,[1,149,151,157,167,173,197,211,223,227,263,323,359,367,373,379,383,389,391,437,467,479,487,491,493,499,503,527,551,557,563,569,571,577,587,589,629,667,697,703,713,731,779,799,817,851,893,901,1121,1139,1147,1159,1189,1207,1213,1217,1219,1223,1229,1231,1237,1241,1247,1271,1273,1817,1819,1829,1843,1853,1891,1909,1919,1921,1927,1943,1957,1961,2017,2021,2027,2029,2033,2039,2053,2063],readT #[0x0,0x11a50a8005e1b1c00a19e3600bdeea300dca48400e5f098003876530038518000441d13006a7a4c004d0496007d1b8e0085ab50009356b4009aaa0b0038518000b151fa0038518000385180003851800038518000572a3900441d130058bfc100710a380081b76b0038518000385180003851800038518000572a3900385180,0x875db60040649b0063b0ea007b8d0800875db600875db6003ceece003c182100401577005d26e70040649b0063b0ea0063b0ea007b8d08007b8d08003c182100875db6003c1821003c1821003c1821003c1821005ae47e003feb39005c80670063b0ea007b8d08003c1821003c1821003c1821003c18210059c00a003c1821,0x0,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r6044 : Witness := eval% build p6044
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows6044 : Covered (guard p6044 r6044) 0 8192 := by
  apply join 4096
  all_goals apply join 2048
  all_goals apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band6044 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 5446≤cutoff n) (hi : cutoff n≤6044) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p6044 r6044 8192 (by decide) rows6044 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p6756 : Params := ⟨6044,6756,6,41,[1,167,173,191,193,233,239,241,251,323,391,401,409,419,421,431,433,437,493,521,523,527,541,547,551,557,563,589,617,619,629,631,641,643,647,667,697,703,713,731,779,799,893,899,901,1219,1241,1247,1271,1273,1333,1343,1349,1357,1361,1363,1367,1373,1381,1387,1399,1409,2021,2033,2047,2059,2071,2077,2117,2147,2159,2173,2183,2201,2227,2231,2263,2267,2269,2273,2281,2287,2293],readT #[0x0,0x104d5f60056d3bb009409ad00ad501c00cad99b00d3500700337fd100336d74003eec3400624dac00465f930073612a0079f96900888190008eed2e00336d7400a2f0f500336d7400336d7400336d7400336d74004de4ce003eec340050a226006848f50076d94f00336d7400336d7400336d7400336d74004de4ce00336d74,0x875db6003c1821005eccd50076c7b000875db600875db60037eeb0003691e9003b668b00564187003c1821005eccd5005eccd50076c7b00076c7b000368d0300875db600368d0300368d0300368d0300368d0300553636003a1e93005637a3005eccd50076c7b000368d0300368d0300368d0300368d030054a1af00368d03,0x0,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r6756 : Witness := eval% build p6756
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows6756 : Covered (guard p6756 r6756) 0 8192 := by
  apply join 4096
  all_goals apply join 2048
  all_goals apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band6756 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 6044≤cutoff n) (hi : cutoff n≤6756) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p6756 r6756 8192 (by decide) rows6756 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p7446 : Params := ⟨6756,7446,7,43,[1,127,191,193,211,241,257,263,269,271,277,323,391,437,439,443,449,457,461,463,467,493,527,551,577,587,589,593,599,601,607,613,629,667,677,683,691,697,701,703,709,713,719,727,731,779,799,817,851,893,899,901,943,989,1003,1007,1037,1073,1357,1363,1387,1403,1411,1457,1493,1499,1501,1511,1513,1517,1523,1531,1537,1541,1543,1549,1577,1591,1649,2257,2263,2279,2291,2323,2329,2363,2369,2407,2413,2419,2449,2461,2479,2489,2491,2501,2503,2507,2521,2531,2533,2537,2539,2543,2549,2551,2567],readT #[0x0,0xf074aa0050e6a3008a910c00a23b3300bad15b00c1bd7f002f0d53002ed3a000394654005bad1b0041e54e006b83760071fc5d007e69d8008501bd002ed3a000982f68002ed3a0002ed3a0002ed3a0002ed3a00048389500394265004ac294005eb8d8006d918e002ed3a0002ed3a0002ed3a0002ed3a000483895002ed3a0,0x71edbe003606ec00555bfc00695e7a0071edbe0071edbe0031ec0b00311dcf0035aedc004ce5d2003606ec00555bfc00555bfc00695e7a00695e7a00311dcf0071edbe0031070f0031070f00311dcf00311dcf004a67a700346899004c666d00555bfc00695e7a0031070f0031070f0031070f0031070f004952020031070f,0x0,0x0,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r7446 : Witness := eval% build p7446
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows7446 : Covered (guard p7446 r7446) 0 8192 := by
  apply join 4096
  all_goals apply join 2048
  all_goals apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band7446 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 6756≤cutoff n) (hi : cutoff n≤7446) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p7446 r7446 8192 (by decide) rows7446 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p8150 : Params := ⟨7446,8150,7,43,[1,191,199,211,223,227,229,263,283,293,307,323,359,391,431,437,487,491,493,499,503,509,521,523,527,551,589,629,631,641,643,647,653,659,661,667,697,703,713,731,743,751,757,761,769,773,779,787,799,817,851,893,899,901,943,1073,1081,1121,1139,1501,1513,1517,1537,1541,1577,1591,1633,1637,1643,1649,1657,1663,1667,1669,1679,1691,1693,1697,1717,2489,2491,2501,2507,2533,2537,2567,2573,2581,2599,2603,2623,2627,2641,2669,2701,2719,2729,2731,2741,2747,2749,2753,2759,2767,2771,2831,2839,7429],readT #[0x0,0xe3ddea00495570007f62a00096a4f700b03dbd00b7ece4002be977002b93b5003575c8005328a4003d635b00616a370069af220075a541007a42dc002b93b5008be9a0002b93b5002b93b5002b93b5002b93b50042d6a6003575c80045ad7e0058501e006588ec002b93b5002b93b5002b93b5002b93b50042d6a6002b93b5,0x71edbe0032826a004f82a80063b0ea0071edbe0071edbe002dce64002d887b0031d6800048f97900324513004f82a8004f82a80063b0ea0063b0ea002d574a0071edbe002d574a002d574a002d574a002d574a00467dce0030b8a300478b64004f5f5e0063b0ea002d574a002d574a002d574a002d574a0045f5dd002d574a,0x0,0x0,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r8150 : Witness := eval% build p8150
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows8150 : Covered (guard p8150 r8150) 0 8192 := by
  apply join 4096
  all_goals apply join 2048
  all_goals apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band8150 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 7446≤cutoff n) (hi : cutoff n≤8150) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p8150 r8150 8192 (by decide) rows8150 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p8946 : Params := ⟨8150,8946,7,43,[1,211,223,227,229,251,257,293,311,313,317,323,331,337,389,391,437,493,527,541,547,551,557,563,569,571,577,589,629,667,691,697,701,703,709,713,719,727,731,733,739,779,799,817,821,823,827,829,839,851,853,857,893,899,901,943,989,1003,1007,1037,1189,1207,1219,1633,1643,1649,1679,1691,1711,1717,1739,1751,1763,1769,1801,1811,1817,1819,1823,1829,1831,1843,1847,1853,1861,1867,2747,2759,2771,2773,2813,2831,2839,2867,2869,2881,2911,2921,2923,2929,2941,2983,2987,2999,3001,3007,3011,3013,3019,3023,3037,3041,3043,3077,7429],readT #[0x0,0xd34f6d0044a27c007606c8008b493500a3930e00aa1acd002841360028262a00324b92004ddd5e0038a07a005b22c00060fa1c006cdeeb007194530028262a008275aa0028262a0028262a0028262a0028262a003d76cb00324b92004051ec0052f14b005e58be0028262a0028262a0028262a0028262a003d76cb0028262a,0x71edbe002feead004ed15d00607fe30071edbe0071edbe002b5fe9002a9017002dc6610044c219002fd094004ed15d004ed15d00607fe300607fe3002a6b5e0071edbe002a6b5e002a6b5e002a6b5e002a6b5e0041cedc002cec5300433e81004e667c005f3387002a6b5e002a6b5e002a6b5e002a6b5e00417127002a6b5e,0x0,0x0,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r8946 : Witness := eval% build p8946
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows8946 : Covered (guard p8946 r8946) 0 16384 := by
  apply join 8192
  all_goals apply join 4096
  all_goals apply join 2048
  all_goals apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band8946 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 8150≤cutoff n) (hi : cutoff n≤8946) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p8946 r8946 16384 (by decide) rows8946 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p9964 : Params := ⟨8946,9964,7,43,[1,233,251,257,271,277,281,283,323,347,349,353,359,367,391,437,493,527,551,587,589,593,599,601,607,613,617,629,667,697,703,713,731,769,773,779,787,797,799,809,811,817,821,851,893,899,901,907,911,919,929,937,941,943,947,989,1003,1007,1037,1073,1081,1121,1139,1333,1343,1349,1817,1819,1829,1843,1853,1891,1909,1919,1921,1927,1943,1957,1961,1993,1997,1999,2003,2011,2017,2021,2027,2033,2047,2983,2987,2993,3007,3013,3043,3053,3071,3077,3097,3103,3127,3131,3139,3149,3151,3161,3173,3193,3197,3247,3323,3329,3331,3343,3347,3359,3361,7429],readT #[0x0,0xc2f0a60041c863006ea41100818dbb00980882009e87e10024e2b40024c75b002e21c7004a9fbd0034121900574ae2005ac301006673880069f6d20024c75b00799ee50024c75b0024c75b0024c75b0024c75b0039495d002e21c7003b2ec3004bfd5c0056e7bf0024c75b0024c75b0024c75b0024c75b0039495d0024c75b,0x71edbe002feead004ed15d005998ee0071edbe0071edbe0028f16600289832002b7a4700404ef7002fd094004e2c86004ed15d005998ee005998ee002839b70071edbe002839b7002839b7002839b7002839b7003ceece002a8f7f003f9290004ccd89005963a6002839b7002839b7002839b7002839b7003bf406002839b7,0x0,0x0,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r9964 : Witness := eval% build p9964
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows9964 : Covered (guard p9964 r9964) 0 16384 := by
  apply join 8192
  all_goals apply join 4096
  all_goals apply join 2048
  all_goals apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band9964 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 8946≤cutoff n) (hi : cutoff n≤9964) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p9964 r9964 16384 (by decide) rows9964 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p11164 : Params := ⟨9964,11164,7,43,[1,191,211,277,281,283,307,311,313,323,389,391,397,401,409,419,437,487,493,527,551,589,629,659,661,667,673,677,683,691,697,701,703,713,731,779,799,817,851,859,863,877,881,883,887,893,899,901,907,943,989,1003,1007,1019,1021,1031,1033,1037,1039,1049,1051,1073,1081,1121,1139,1147,1159,1189,1207,1219,1241,1247,1273,1457,1501,1513,2021,2033,2047,2059,2071,2077,2117,2147,2159,2173,2183,2201,2227,2231,2237,2239,2243,2251,2257,2263,2267,2269,2273,3337,3349,3379,3383,3397,3401,3403,3427,3431,3439,3473,3503,3551,3569,3587,3589,3599,3611,3629,3667,3727,3733,3739,3743,3761,3767,3769,3779,7429,9367],readT #[0x0,0xb4843a003ae1200064360a007609dc008b37290091598d002157ef0021277c002a3b100042d702002fe00d004e17af005294e6005c5f06005fda5b0021277c006e630d0021277c0021277c0021277c0021277c0033bbed002a3b1000366ba500456aa8004f91890021277c0021277c0021277c0021277c0033bbed0021277c,0x71edbe002feead004ed15d005998ee006e63520071edbe0025b58a0024409e0029e92b003bb07d002db10500492c00004ed15d00547896005998ee0023969e006e635200239048002390480023d20f0023969e003745330026bc610039f9d9004598100052178800239048002390480023904800239048003660a800239048,0x0,0x0,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r11164 : Witness := eval% build p11164
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows11164 : Covered (guard p11164 r11164) 0 16384 := by
  apply join 8192
  all_goals apply join 4096
  all_goals apply join 2048
  all_goals apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band11164 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 9964≤cutoff n) (hi : cutoff n≤11164) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p11164 r11164 16384 (by decide) rows11164 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p12368 : Params := ⟨11164,12368,7,43,[1,211,307,311,313,317,323,337,347,349,391,431,433,437,439,443,449,457,493,527,551,589,629,667,697,703,713,731,733,739,743,751,757,761,769,779,799,817,851,893,899,901,943,953,967,971,977,983,989,991,997,1003,1007,1037,1073,1081,1121,1129,1139,1147,1151,1153,1159,1163,1171,1181,1187,1189,1207,1219,1241,1247,1271,1273,1333,1343,1349,1357,1363,1387,1411,1633,1643,1649,2257,2263,2279,2291,2323,2329,2363,2369,2407,2413,2419,2449,2461,2477,2489,2503,2521,2531,2533,2539,2543,2549,3737,3743,3749,3763,3781,3791,3799,3811,3827,3841,3859,3869,3893,3901,3937,3959,3961,3973,3979,4009,4063,4127,4129,4133,4139,4153,4157,4159,7429,9367,10013],readT #[0x0,0xa57b890036dabf005cbf11006d7f91008148dd00867d27001e9e30001e7634002670dc003e4c37002bffda0048bb4f004bc1d800556deb00591248001e763400661ea7001e7634001e7634001e7634001e7634002eefd40026483300320c64003ed8ec0048536f001e7634001e7634001e7634001e7634002eefd4001e7634,0x71edbe002feead004ed15d005998ee0069aa0b0071edbe00228fb900217ffe0027ccc9003691e9002ab39800467dce004dfeb400512cb6005963a6002110070066bf4100211007002110070021100700211007003322f00023969e0035c3fd004257b6004e7f85002110070021100700211007002110070032451300211007,0x0,0x0,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r12368 : Witness := eval% build p12368
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows12368 : Covered (guard p12368 r12368) 0 16384 := by
  apply join 8192
  all_goals apply join 4096
  all_goals apply join 2048
  all_goals apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band12368 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 11164≤cutoff n) (hi : cutoff n≤12368) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p12368 r12368 16384 (by decide) rows12368 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p13682 : Params := ⟨12368,13682,7,43,[1,233,263,323,337,347,349,373,379,383,391,437,479,487,491,493,499,503,527,551,589,629,667,697,703,713,731,779,799,809,811,817,821,823,827,829,839,851,893,899,901,943,989,1003,1007,1037,1061,1063,1069,1073,1081,1087,1091,1093,1097,1121,1139,1147,1159,1189,1207,1219,1241,1247,1249,1259,1271,1273,1277,1279,1283,1289,1291,1333,1343,1349,1357,1363,1387,1403,1411,1457,1501,1513,1769,1819,2479,2489,2491,2501,2507,2533,2537,2567,2573,2581,2599,2603,2623,2627,2641,2669,2741,2749,2753,2767,2777,2789,2791,4141,4163,4171,4181,4183,4187,4189,4223,4237,4247,4267,4307,4309,4313,4321,4351,4369,4379,4393,4427,4471,4561,4567,4583,4591,4597,4603,4621,7429,9367,10013,11339,11951,12121],readT #[0x0,0x999f9f00328d6b00558a4500654adb0076cc93007bbd67001c077c001bc7220023b4420039755a0028dd690043084200458443004ec58000521ca5001bc722005e0d4c001bc722001bc722001bc722001bc722002b4f420023b442002e8041003a8b930042dbc8001bc722001bc722001bc722001bc722002b4f42001bc722,0x71edbe002feead004ed15d005998ee0065b8d7006e7882001f6224001f28410024924600367c8d002754230044f90700492c00004e7f85005406d6001e6f6c00618da2001e6f6c001e6f6c001e6f6c001e6f6c002fca54002105ee00311dcf003cd3f900497b7e001e6f6c001e6f6c001e6f6c001e6f6c002eaba1001e6f6c,0x0,0x0,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r13682 : Witness := eval% build p13682
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows13682 : Covered (guard p13682 r13682) 0 16384 := by
  apply join 8192
  all_goals apply join 4096
  all_goals apply join 2048
  all_goals apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band13682 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 12368≤cutoff n) (hi : cutoff n≤13682) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p13682 r13682 16384 (by decide) rows13682 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def p14999 : Params := ⟨13682,14999,7,43,[1,257,263,323,349,367,373,379,391,409,419,421,437,493,521,523,527,541,547,551,557,589,629,667,697,703,713,731,779,799,817,851,883,887,893,899,901,907,911,919,929,937,943,989,1003,1007,1037,1073,1081,1121,1139,1147,1159,1163,1171,1181,1187,1189,1193,1201,1207,1213,1219,1241,1247,1271,1273,1333,1343,1349,1357,1363,1367,1373,1381,1387,1399,1403,1409,1411,1423,1427,1457,1501,1513,1517,1537,1541,1577,1591,1633,1649,1957,1961,2747,2759,2771,2773,2813,2831,2839,2867,2869,2881,2911,2921,2923,2929,2941,2983,3001,3011,3019,3023,3037,3041,3049,4573,4577,4579,4601,4607,4619,4633,4661,4681,4687,4699,4709,4717,4727,4747,4757,4769,4777,4811,4853,4883,5003,5009,5011,5021,5023,5039,5051,7429,9367,10013,11339,11951,12121,12673,13243,13547],readT #[0x0,0x8ef38a002e9c69004e8bcc005e0367006e8329007388270019e6610019b8c0002108cd0034fdc80025a537003dc63e00403adb00491fde004b6cb90019b8c00057882f0019b8c00019b8c00019b8c00019b8c0002804c50020f062002ad8b50035ea26003d707b0019b8c00019b8c00019b8c00019b8c0002804c50019b8c0,0x71edbe002e2650004ed15d005998ee0062954c00695e7a001cba41001c7e330021d9990035ec9000253352003f78eb00451668004a1670005017d3001bdb76005b797e001bdb76001bdb76001bdb76001bdb76002b836a001eda8c002d574a0038dc5600440160001bdb76001bdb76001bdb76001bdb76002afbaa001bdb76,0x0,0x0,0x0,0x0,0x0]⟩
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private def r14999 : Witness := eval% build p14999
end GoldbachBundlePrivate49
namespace GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem rows14999 : Covered (guard p14999 r14999) 0 16384 := by
  apply join 8192
  all_goals apply join 4096
  all_goals apply join 2048
  all_goals apply join 1024
  all_goals apply join 512
  all_goals apply join 256
  all_goals apply group
  all_goals decide +kernel
end GoldbachBundlePrivate49
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem band14999 (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 13682≤cutoff n) (hi : cutoff n≤14999) : 1<GoldbachMiddle.mainTerm n := by
  apply certifyAt p14999 r14999 16384 (by decide) rows14999 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) _ n hn he lo hi
  intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem covered (n : ℕ) (hn : 50000<n) (he : Even n) (lo : 79≤cutoff n) (hi : cutoff n≤14999) :
    1<GoldbachMiddle.mainTerm n := by
  by_cases h94 : cutoff n≤94
  · exact band94 n hn he (by omega) h94
  by_cases h114 : cutoff n≤114
  · exact band114 n hn he (by omega) h114
  by_cases h144 : cutoff n≤144
  · exact band144 n hn he (by omega) h144
  by_cases h176 : cutoff n≤176
  · exact band176 n hn he (by omega) h176
  by_cases h212 : cutoff n≤212
  · exact band212 n hn he (by omega) h212
  by_cases h252 : cutoff n≤252
  · exact band252 n hn he (by omega) h252
  by_cases h300 : cutoff n≤300
  · exact band300 n hn he (by omega) h300
  by_cases h364 : cutoff n≤364
  · exact band364 n hn he (by omega) h364
  by_cases h416 : cutoff n≤416
  · exact band416 n hn he (by omega) h416
  by_cases h470 : cutoff n≤470
  · exact band470 n hn he (by omega) h470
  by_cases h534 : cutoff n≤534
  · exact band534 n hn he (by omega) h534
  by_cases h572 : cutoff n≤572
  · exact band572 n hn he (by omega) h572
  by_cases h622 : cutoff n≤622
  · exact band622 n hn he (by omega) h622
  by_cases h684 : cutoff n≤684
  · exact band684 n hn he (by omega) h684
  by_cases h752 : cutoff n≤752
  · exact band752 n hn he (by omega) h752
  by_cases h806 : cutoff n≤806
  · exact band806 n hn he (by omega) h806
  by_cases h870 : cutoff n≤870
  · exact band870 n hn he (by omega) h870
  by_cases h922 : cutoff n≤922
  · exact band922 n hn he (by omega) h922
  by_cases h992 : cutoff n≤992
  · exact band992 n hn he (by omega) h992
  by_cases h1078 : cutoff n≤1078
  · exact band1078 n hn he (by omega) h1078
  by_cases h1166 : cutoff n≤1166
  · exact band1166 n hn he (by omega) h1166
  by_cases h1256 : cutoff n≤1256
  · exact band1256 n hn he (by omega) h1256
  by_cases h1362 : cutoff n≤1362
  · exact band1362 n hn he (by omega) h1362
  by_cases h1468 : cutoff n≤1468
  · exact band1468 n hn he (by omega) h1468
  by_cases h1588 : cutoff n≤1588
  · exact band1588 n hn he (by omega) h1588
  by_cases h1764 : cutoff n≤1764
  · exact band1764 n hn he (by omega) h1764
  by_cases h1918 : cutoff n≤1918
  · exact band1918 n hn he (by omega) h1918
  by_cases h2046 : cutoff n≤2046
  · exact band2046 n hn he (by omega) h2046
  by_cases h2176 : cutoff n≤2176
  · exact band2176 n hn he (by omega) h2176
  by_cases h2352 : cutoff n≤2352
  · exact band2352 n hn he (by omega) h2352
  by_cases h2558 : cutoff n≤2558
  · exact band2558 n hn he (by omega) h2558
  by_cases h2814 : cutoff n≤2814
  · exact band2814 n hn he (by omega) h2814
  by_cases h3094 : cutoff n≤3094
  · exact band3094 n hn he (by omega) h3094
  by_cases h3352 : cutoff n≤3352
  · exact band3352 n hn he (by omega) h3352
  by_cases h3652 : cutoff n≤3652
  · exact band3652 n hn he (by omega) h3652
  by_cases h4044 : cutoff n≤4044
  · exact band4044 n hn he (by omega) h4044
  by_cases h4484 : cutoff n≤4484
  · exact band4484 n hn he (by omega) h4484
  by_cases h4938 : cutoff n≤4938
  · exact band4938 n hn he (by omega) h4938
  by_cases h5446 : cutoff n≤5446
  · exact band5446 n hn he (by omega) h5446
  by_cases h6044 : cutoff n≤6044
  · exact band6044 n hn he (by omega) h6044
  by_cases h6756 : cutoff n≤6756
  · exact band6756 n hn he (by omega) h6756
  by_cases h7446 : cutoff n≤7446
  · exact band7446 n hn he (by omega) h7446
  by_cases h8150 : cutoff n≤8150
  · exact band8150 n hn he (by omega) h8150
  by_cases h8946 : cutoff n≤8946
  · exact band8946 n hn he (by omega) h8946
  by_cases h9964 : cutoff n≤9964
  · exact band9964 n hn he (by omega) h9964
  by_cases h11164 : cutoff n≤11164
  · exact band11164 n hn he (by omega) h11164
  by_cases h12368 : cutoff n≤12368
  · exact band12368 n hn he (by omega) h12368
  by_cases h13682 : cutoff n≤13682
  · exact band13682 n hn he (by omega) h13682
  exact band14999 n hn he (by omega) hi
end GoldbachSealAll14999
end

section
theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H1_R1.H1 := by
  intro n hn he
  dsimp only
  intro hi
  change GoldbachCutoff.cutoff n < 15000 at hi
  by_cases h : GoldbachCutoff.cutoff n ≤ 78
  · exact GoldbachSmallInitial.band n hn he h
  · exact GoldbachSealAll14999.covered n hn he (by omega) (by omega)
end
