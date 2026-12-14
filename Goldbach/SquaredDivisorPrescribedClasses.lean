module
public import Goldbach.SquaredDivisorPrescribedPairs
public import Goldbach.DivisorProductRounding
public import Goldbach.PairWeightClassTransfer
@[expose] public section

/-! # Fixed-class means of the squared cutoff on prescribed intervals -/

namespace Goldbach

open Finset Filter PrimeShifts GoldbachEvenClasses
open scoped Topology ContDiff

private theorem integerTupleDensity_constant_pair (d : Fin 2 → ℕ) (hd : ∀ i, 0 < d i) :
    (integerTupleDensity (fun _ => (1:ℤ)) d : ℝ) = 1/((d 0).lcm (d 1) : ℝ) := by
  let Q := correlationModulus d
  have hQ : 0 < Q := Nat.pos_of_dvd_of_pos (correlation_modulus_dvd_prod d) (prod_pos fun i _ => hd i)
  have he : ∃ a : ℕ, a < Q ∧ correlationCompatible (fun _ => (1:ℤ)) d a := by
    refine ⟨Q-1,by omega,?_⟩
    intro i
    have hEq : ((Q-1:ℕ):ℤ)+1 = (Q:ℤ) := by omega
    rw [hEq,Int.natCast_dvd_natCast]
    exact correlation_dvd_modulus d i
  have hq : Q = (d 0).lcm (d 1) := by
    have h : (univ : Finset (Fin 2)) = {0,1} := by ext i; fin_cases i <;> simp
    unfold Q correlationModulus
    simp [h,lcm_eq_nat_lcm]
  rw [integerTupleDensity,ite_eq_left he]
  push_cast
  rw [← hq]

private theorem finite_cutoff_density_reduced_class (χ : ℝ → ℝ) (R : ℝ)
    (D W v : ℕ) (hv : v.Coprime W) :
    divisorProductDensity D D W v (logarithmicDivisorCoeff χ R) (logarithmicDivisorCoeff χ R) =
      truncatedDivisorTupleDensity (fun _ : Fin 2 => (1:ℤ)) D
        (coprimeLogarithmicDivisorCoeff χ R W) / (W:ℝ) := by
  classical
  let a := logarithmicDivisorCoeff χ R
  let b := coprimeLogarithmicDivisorCoeff χ R W
  let T := Fintype.piFinset (fun _ : Fin 2 => Icc 1 D)
  have hTerm (d e : ℕ) : a d * a e * divisorClassDensity (d.lcm e) W v =
      (b d*b e*(1/(d.lcm e:ℝ)))/(W:ℝ) := by
    have he : (d.lcm e).gcd W ∣ v ↔ (d.lcm e).Coprime W := by
      refine ⟨fun hc => Nat.eq_one_of_dvd_coprimes hv hc (Nat.gcd_dvd_right _ _), ?_⟩
      exact fun hc => hc.gcd_eq_one ▸ one_dvd v
    have hC : (d.lcm e).Coprime W ↔ d.Coprime W ∧ e.Coprime W := by
      refine ⟨fun hc => ⟨hc.of_dvd_left (Nat.dvd_lcm_left _ _),hc.of_dvd_left (Nat.dvd_lcm_right _ _)⟩, ?_⟩
      rintro ⟨hd,he⟩
      exact (Nat.coprime_mul_iff_left.mpr ⟨hd,he⟩).of_dvd_left (Nat.lcm_dvd_mul d e)
    unfold divisorClassDensity
    by_cases hc : (d.lcm e).Coprime W
    · obtain ⟨hd,he⟩ := hC.mp hc
      have hGcd : (d.lcm e).gcd W ∣ v := hc.gcd_eq_one ▸ one_dvd v
      rw [ite_eq_left hGcd,hc.lcm_eq_mul,Nat.cast_mul]
      have hd' : b d = a d := by unfold b a coprimeLogarithmicDivisorCoeff; rw [ite_eq_left hd]
      have he' : b e = a e := by unfold b a coprimeLogarithmicDivisorCoeff; rw [ite_eq_left he]
      rw [hd',he']
      change a d * a e * (1/((d.lcm e:ℝ)*(W:ℝ))) = _
      rw [div_mul_eq_div_div, mul_div_assoc]
    · rw [ite_eq_right (fun hg => hc (he.mp hg))]
      by_cases hd : d.Coprime W
      · have he : ¬ e.Coprime W := fun he => hc (hC.mpr ⟨hd,he⟩)
        simp [b,coprimeLogarithmicDivisorCoeff,he]
      · simp [b,coprimeLogarithmicDivisorCoeff,hd]
  unfold divisorProductDensity truncatedDivisorTupleDensity
  change (∑ d ∈ Icc 1 D, ∑ e ∈ Icc 1 D, a d*a e*divisorClassDensity (d.lcm e) W v) = _
  simp_rw [hTerm,← sum_div]
  congr 1
  rw [← sum_product (f := fun de : ℕ × ℕ => b de.1*b de.2*(1/(de.1.lcm de.2:ℝ)))]
  apply sum_nbij' (fun de : ℕ × ℕ => ![de.1,de.2]) (fun d : Fin 2 → ℕ => (d 0,d 1))
  · rintro ⟨d,e⟩ hd
    refine Fintype.mem_piFinset.mpr fun i => ?_
    have he := mem_product.mp hd
    fin_cases i
    · exact he.1
    · exact he.2
  · exact fun d hd => mem_product.mpr ⟨Fintype.mem_piFinset.mp hd 0,Fintype.mem_piFinset.mp hd 1⟩
  · rintro ⟨d,e⟩ _
    rfl
  · intro d _
    ext i
    fin_cases i <;> rfl
  · rintro ⟨d,e⟩ hd
    have hh (i : Fin 2) : 0 < (![d,e] : Fin 2 → ℕ) i := by
      obtain ⟨hd,he⟩ := mem_product.mp hd
      fin_cases i
      · exact (mem_Icc.mp hd).1
      · exact (mem_Icc.mp he).1
    rw [integerTupleDensity_constant_pair _ hh,Fin.prod_univ_two]
    rfl

/-- Exact reduced-class rounding, including the unrestricted period one. -/
theorem squaredDivisorWeight_reducedClass_rounding (χ : ℝ → ℝ) {x Y R S : ℝ}
    (hx : 0 ≤ x) (hY : 0 < Y) (hS : 0 ≤ S) (hχ : ∀ t, |χ t| ≤ 1)
    (W v : ℕ) (hW : 0 < W) (hv : v < W) (hvW : v.Coprime W) :
    |(1/Y) * (∑ n ∈ (intBlock x Y).filter (fun n => n % W = v),
        squaredDivisorWeight S ⌊R⌋₊ (logarithmicDivisorCoeff χ R) n) -
      S/(W:ℝ) * truncatedDivisorTupleDensity (fun _ : Fin 2 => (1:ℤ)) ⌊R⌋₊
        (coprimeLogarithmicDivisorCoeff χ R W)| ≤ S*(R^2)/Y := by
  let D := ⌊R⌋₊
  let a := logarithmicDivisorCoeff χ R
  let E := (intBlock x Y).filter (fun n => n % W = v)
  let F := truncatedDivisorTupleDensity (fun _ : Fin 2 => (1:ℤ)) D (coprimeLogarithmicDivisorCoeff χ R W)
  have hW₀ : (W:ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  have h := divisorProduct_interval_rounding hx hY.le D D W v hW a a
  rw [finite_cutoff_density_reduced_class χ R D W v hvW] at h
  simp only [Nat.ModEq,Nat.mod_eq_of_lt hv,← pow_two] at h
  have hmass : (∑ d ∈ Icc 1 D, |a d|) ≤ (D:ℝ) :=
    (sum_le_sum fun d _ => logarithmicDivisorCoeff_abs_le χ R 1 hχ d).trans (by simp)
  have hD : (D:ℝ) ≤ |R| := by
    by_cases hR : 0 ≤ R
    · simpa only [abs_of_nonneg hR] using Nat.floor_le hR
    · simp [D,Nat.floor_eq_zero.mpr (by linarith : R < 1)]
  have heq : (1/Y)*(∑ n ∈ E,squaredDivisorWeight S D a n)-S/(W:ℝ)*F =
      (S/Y)*((∑ n ∈ E, (roughDivisorSum D a n)^2)-Y*(F/(W:ℝ))) := by
    simp_rw [squaredDivisorWeight,← mul_sum]
    field_simp [hY.ne',hW₀] <;> ring
  change |(1/Y)*(∑ n ∈ E,squaredDivisorWeight S D a n)-S/(W:ℝ)*F| ≤ _
  rw [heq,abs_mul,abs_of_nonneg (div_nonneg hS hY.le)]
  have hMassBound : (∑ d ∈ Icc 1 D, |a d|)^2 ≤ R^2 := by
    rw [← sq_abs R]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (hmass.trans hD) 2
  exact (mul_le_mul_of_nonneg_left (h.trans hMassBound) (div_nonneg hS hY.le)).trans_eq (by ring)

private theorem squaredDivisor_reducedClass_mean (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hSupp : ∀ t, 1 < |t| → χ t = 0) (hBound : ∀ t, |χ t| ≤ 1)
    (hcχ : 0 < squaredCutoffEnergy χ) {σ θ : ℝ} (hσ : 0 < σ) (hθ : 4*σ < θ)
    (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ x ≥ 0, ∀ v < _root_.primorial K, v.Coprime (_root_.primorial K) →
      |(1/X^θ) * ∑ n ∈ (intBlock x (X^θ)).filter (fun n => n % _root_.primorial K = v),
        logarithmicSquaredDivisorWeight χ (squaredCutoffEnergy χ) σ X n -
        1/((_root_.primorial K).totient:ℝ)| ≤ ε := by
  let cχ := squaredCutoffEnergy χ
  let W := _root_.primorial K
  have hHalf : 0 < ε/2 := by positivity
  have hComplete := (squaredDivisorCompleteDensity_reducedClass χ hχ hSupp hcχ K).comp
    (tendsto_rpow_atTop hσ)
  have hLimit := (Metric.tendsto_nhds.mp hComplete) (ε/2) hHalf
  have hRound := (squaredDivisorPowerRounding_tendsto hσ hcχ hθ).eventually (eventually_lt_nhds hHalf)
  filter_upwards [hLimit,hRound,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (cχ/σ)] with X hLimit hRound hX hL x hx v hv hvW
  let R := X^σ
  let S := Real.log R/cχ
  have hS : 1 ≤ S := by
    dsimp [S,R]
    rw [Real.log_rpow (by linarith : 0<X)]
    exact (le_div_iff₀ hcχ).mpr (by simpa [mul_comm] using (div_le_iff₀ hσ).mp hL)
  have hR : 1 ≤ R := Real.one_le_rpow hX hσ.le
  have hY : 0 < X^θ := Real.rpow_pos_of_pos (by linarith) _
  have hFinite := squaredDivisorWeight_reducedClass_rounding (R := R) χ hx hY (zero_le_one.trans hS) hBound
    W v (_root_.primorial_pos K) hv hvW
  have hRounding : S*R^2/(X^θ) ≤ S^2*R^4/(X^θ) := by
    apply div_le_div_of_nonneg_right _ hY.le
    have hS₂ : S ≤ S^2 := by
      simpa only [pow_two] using le_mul_of_one_le_right (zero_le_one.trans hS) hS
    have hR₂ : 1 ≤ R^2 := one_le_pow₀ hR
    have hR₄ : R^2 ≤ R^4 := calc
      _ ≤ R^2*R^2 := le_mul_of_one_le_right (sq_nonneg R) hR₂
      _ = _ := by ring
    exact mul_le_mul hS₂ hR₄ (sq_nonneg _) (sq_nonneg _)
  rw [Real.dist_eq] at hLimit
  let mid := S/(W:ℝ) * truncatedDivisorTupleDensity (fun _ : Fin 2 => (1:ℤ)) ⌊R⌋₊
    (coprimeLogarithmicDivisorCoeff χ R W)
  unfold logarithmicSquaredDivisorWeight
  exact (abs_sub_le _ mid _).trans
    ((add_le_add ((hFinite.trans hRounding).trans hRound.le) hLimit.le).trans_eq (by ring))

/-- The reduced classes account for all mass. Positivity then
gives the vanishing mass of the nonreduced fixed classes. -/
theorem logarithmicSquaredDivisorWeight_class_means (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hSupp : ∀ t, 1 < |t| → χ t = 0) (hBound : ∀ t, |χ t| ≤ 1)
    (hcχ : 0 < squaredCutoffEnergy χ) {σ θ : ℝ} (hσ : 0 < σ) (hθ : 4*σ < θ)
    (w : ℕ) (hw : 1 ≤ w) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ x ≥ 0, ∀ b ∈ range (Goldbach.primorial w),
      |(1 / X^θ) * ∑ n ∈ (intBlock x (X^θ)).filter (fun n => n % Goldbach.primorial w = b),
        logarithmicSquaredDivisorWeight χ (squaredCutoffEnergy χ) σ X n -
        reducedClassMass (Goldbach.primorial w) b| ≤ ε := by
  let W := Goldbach.primorial w
  let φ := W.totient
  let δ := ε/(2*(φ+1))
  have hW : 0 < W := Goldbach.primorial_pos w
  have hφ : 0 < φ := Nat.totient_pos.mpr hW
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ ε := (div_le_iff₀ (by positivity)).mpr (by
    nlinarith [mul_nonneg hε.le (show (0:ℝ) ≤ φ by positivity)])
  have hPeriod : _root_.primorial (w-1) = W := by
    have he : w-1+1 = w := by omega
    simp [W,_root_.primorial,Goldbach.primorial,he]
  have hReduced := squaredDivisor_reducedClass_mean χ hχ hSupp hBound hcχ hσ hθ (w-1) δ hδ
  simp only [hPeriod] at hReduced
  have hTotal := squaredDivisor_reducedClass_mean χ hχ hSupp hBound hcχ hσ hθ 1 (ε/2) (by positivity)
  filter_upwards [hReduced,hTotal,eventually_ge_atTop (1:ℝ)] with X hReduced hTotal hX x hx b hb
  let ν := logarithmicSquaredDivisorWeight χ (squaredCutoffEnergy χ) σ X
  let Y := X^θ
  let I := intBlock x Y
  let mass (c : ℕ) := (1/Y)*∑ n ∈ I.filter (fun n => n%W = c), ν n
  let total := (1/Y)*∑ n ∈ I, ν n
  have hY : 0 < Y := Real.rpow_pos_of_pos (by linarith) _
  have hNonneg (c : ℕ) : 0 ≤ mass c := mul_nonneg (one_div_nonneg.mpr hY.le)
    (sum_nonneg fun n _ => logarithmicSquaredDivisorWeight_nonneg χ hcχ hσ.le hX n)
  have hTotal' : |total-1| ≤ ε/2 := by
    have hh := hTotal x hx 0 (by decide) (by decide)
    simpa [total,Y,I,ν,Nat.mod_one,show _root_.primorial 1=1 by decide] using hh
  have hMain (c : ℕ) (hc : c < W) (hcW : c.Coprime W) :
      |mass c - 1/(φ:ℝ)| ≤ δ := hReduced x hx c hc hcW
  change |mass b - reducedClassMass W b| ≤ ε
  by_cases hbW : b.Coprime W
  · rw [reducedClassMass,ite_eq_left hbW]
    exact (hMain b (mem_range.mp hb) hbW).trans hδ₁
  rw [reducedClassMass,ite_eq_right hbW,sub_zero,abs_of_nonneg (hNonneg b)]
  let G := (range W).filter (fun a => a.Coprime W)
  have hG : G.card = φ := by
    change G.card = W.totient
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext a
    simp [G,Nat.coprime_comm (m := a)]
  have hbG : b ∉ G := fun hh => hbW (mem_filter.mp hh).2
  have hInsert : insert b G ⊆ range W := by
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact hb
    · exact (mem_filter.mp ha).1
  have hSum : (∑ a ∈ range W, mass a) = total := by
    unfold mass total
    rw [← mul_sum,sum_fiberwise_of_maps_to (fun n _ => mem_range.mpr (Nat.mod_lt n hW))]
  have hUp := sum_le_sum_of_subset_of_nonneg hInsert (fun a _ _ => hNonneg a)
  rw [sum_insert hbG,hSum] at hUp
  have hLow : 1-(φ:ℝ)*δ ≤ ∑ a ∈ G, mass a := by
    have hh := sum_le_sum (s := G) (fun a ha => show 1/(φ:ℝ)-δ ≤ mass a by
      have h := (abs_le.mp (hMain a (mem_range.mp (mem_filter.mp ha).1) (mem_filter.mp ha).2)).1
      linarith)
    rw [sum_const,nsmul_eq_mul,hG,mul_sub] at hh
    have hf : (φ:ℝ)*(1/(φ:ℝ))=1 := by field_simp
    linarith
  have hRemain : (φ:ℝ)*δ ≤ ε/2 := by
    dsimp [δ]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  linarith [(abs_le.mp hTotal').2]

end Goldbach
