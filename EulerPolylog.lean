module
public import EulerDensityFourierBox
@[expose] public section

namespace PrimeShifts

/-- Turn an exponential in log z into an ordinary integer power. -/
private theorem exp_bound_log_pow (z r a : ℝ) (N : ℕ)
    (hz : 1 ≤ z) (hN : a ≤ N) :
    Real.exp (a * (Real.log z + r)) ≤ Real.exp (a * r) * z ^ N := by
  have hzpos : 0 < z := by linarith
  have heq : Real.exp (a * (Real.log z + r)) =
      Real.exp (a * r) * z ^ a := by
    rw [Real.rpow_def_of_pos hzpos]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  simpa only [Real.rpow_natCast] using
    Real.rpow_le_rpow_of_exponent_le hz hN

/-- Algebraic absorption of the explicit product bound into a single
inverse-square-root times a logarithmic power. -/
theorem product_error_polylog (A B C J M U a δ Klog R W T z r w : ℝ) (N : ℕ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 0 ≤ a) (hJ : 0 ≤ J) (hM : 0 ≤ M) (hU : 0 ≤ U)
    (hδ : 0 ≤ δ) (hT : 1 ≤ T) (hz : 1 ≤ z) (hw : 0 ≤ w)
    (hδT : δ ≤ 2 / T) (hK : 0 ≤ Klog) (hKz : Klog ≤ 2*z)
    (hR : R ≤ Real.log z + r) (hW : W ≤ w*z^2)
    (hNa : a ≤ N) (hN : M ≤ N) :
    ((A * δ * (Klog * (1 + Klog)) + B / T) * Real.exp (2*C)) *
        Real.exp (a * R) + U * ((J * δ * W) * Real.exp (M * R)) ≤
      ((A*12+B)*Real.exp (2*C)*Real.exp (a*r) + U*J*2*w*Real.exp (M*r)) *
        z^(N+2) / T := by
  have hTpos : 0 < T := by linarith
  have hz0 : 0 ≤ z := by linarith
  have hz2 : 1 ≤ z^2 := one_le_pow₀ hz
  have hzpow : 1 ≤ z^N := one_le_pow₀ hz
  have hpow : z^2 ≤ z^(N+2) := by
    rw [pow_add]
    nlinarith [mul_nonneg (sub_nonneg.mpr hzpow) (sq_nonneg z)]
  have hexpa : Real.exp (a*R) ≤ Real.exp (a*r)*z^N := by
    calc
      _ ≤ Real.exp (a*(Real.log z+r)) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hR ha)
      _ ≤ _ := exp_bound_log_pow z r a N hz hNa
  have hexp : Real.exp (M*R) ≤ Real.exp (M*r)*z^N := by
    calc
      _ ≤ Real.exp (M*(Real.log z+r)) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hR hM)
      _ ≤ _ := exp_bound_log_pow z r M N hz hN
  have hlog : Klog * (1+Klog) ≤ 6*z^2 := by nlinarith [sq_nonneg (2*z-Klog), mul_nonneg hK (sub_nonneg.mpr hKz)]
  have hsmall : 1/T ≤ z^2/T := by
    exact div_le_div_of_nonneg_right hz2 hTpos.le
  have hdel : δ * (Klog*(1+Klog)) ≤ (12*z^2)/T := by
    calc
      _ ≤ (2/T)*(6*z^2) := mul_le_mul hδT hlog (by positivity) (by positivity)
      _ = _ := by ring
  have hWbound : δ*W ≤ (2*w*z^2)/T := by
    calc
      _ ≤ δ*(w*z^2) := mul_le_mul_of_nonneg_left hW hδ
      _ ≤ (2/T)*(w*z^2) := mul_le_mul_of_nonneg_right hδT (by positivity)
      _ = _ := by ring
  have hbase : A*δ*(Klog*(1+Klog))+B/T ≤ (A*12+B)*z^2/T := by
    calc
      _ = A * (δ*(Klog*(1+Klog))) + B*(1/T) := by ring
      _ ≤ A*((12*z^2)/T) + B*(z^2/T) :=
        add_le_add (mul_le_mul_of_nonneg_left hdel hA) (mul_le_mul_of_nonneg_left hsmall hB)
      _ = _ := by ring
  have hmain := mul_le_mul hbase hexpa (Real.exp_pos _).le (by positivity : 0 ≤ (A*12+B)*z^2/T)
  have hwmain := mul_le_mul hWbound hexp (Real.exp_pos _).le (by positivity : 0 ≤ (2*w*z^2)/T)
  have hc : 0 ≤ Real.exp (2*C) := (Real.exp_pos _).le
  have hmain' := mul_le_mul_of_nonneg_right hmain hc
  have hwmain' := mul_le_mul_of_nonneg_left hwmain (mul_nonneg hU hJ)
  have hh := add_le_add hmain' hwmain'
  convert hh using 1 <;> (try rw [pow_add]) <;> ring

/-- Uniform logarithmic-power form of the retained-box Euler evaluation.
The shift radius is at most exp L, as in the paper. -/
theorem paperDensity_fourierBox_polylog (m : ℕ) :
    ∃ C Kζ : ℝ, ∃ N : ℕ, 0 ≤ C ∧ 0 ≤ Kζ ∧
      ∀ᶠ L : ℝ in Filter.atTop,
      ∀ (h : Fin m → ℤ) (y : Fin m → ℝ) (D : ℤ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L →
      (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      (∀ i, |y i| ≤ Real.sqrt L) →
      ∃ eH eV : ℂ,
        (∏' p : ℕ, paperDensityFactor m h
          (fun i => (1 + Complex.I * (y i : ℂ)) / (L : ℂ)) p) =
          ((∏' p : ℕ, singularPrimeFactor m h p) + eH) *
            (((L : ℂ)^(-((shiftValues h).card : ℤ)) *
              ∏ V ∈ shiftSubsetFamily h,
                (∑ i ∈ V, (1 + Complex.I * (y i : ℂ))) ^ (-((-1 : ℤ)^V.card))) *
                  (1 + eV)) ∧
        ‖eH‖ ≤ C * (Real.log L)^N / Real.sqrt L ∧
        ‖eV‖ ≤ Kζ / Real.sqrt L := by
  classical
  obtain ⟨A, B, C₁, J, M, U, C₀, Kζ, hA, hB, hC₁, hJ, hM, hU, hC₀, hKζ, hbox⟩ :=
    paperDensity_fourierBox_explicit m
  let a : ℝ := 6 * (2 : ℝ)^m
  let b : ℝ := (((m+1)^2 : ℕ) : ℝ)
  let r : ℝ := 1 + C₀ + 2*b
  let w : ℝ := 2*(1+C₀)+2*b
  let N : ℕ := ⌈a+M⌉₊
  let C : ℝ := (A*12+B)*Real.exp (2*C₁)*Real.exp (a*r) + U*J*2*w*Real.exp (M*r)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hna : a ≤ N := by
    have hh := Nat.le_ceil (a+M)
    dsimp [N]
    linarith
  have hnm : M ≤ N := by
    have hh := Nat.le_ceil (a+M)
    dsimp [N]
    linarith
  refine ⟨C, Kζ, N+2, ?_, hKζ, ?_⟩
  · dsimp [C]; positivity
  filter_upwards [hbox, Filter.eventually_ge_atTop (max 4 (Real.exp 1))] with L hboxL hlarge
  intro h y D hD hDexp hshift hshiftD hy
  have hL : 4 ≤ L := le_trans (le_max_left _ _) hlarge
  have hLpos : 0 < L := by linarith
  have hDpos : 0 < (D : ℝ) := by exact_mod_cast (show (0 : ℤ) < D by omega)
  have hDlog : Real.log (2 * (D : ℝ)) ≤ 2*L := by
    have hh := Real.log_le_log hDpos hDexp
    rw [Real.log_exp] at hh
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (ne_of_gt hDpos)]
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have hlogL : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (le_trans (le_max_right _ _) hlarge)
  let K : ℕ := ⌈L⌉₊
  have hLK : L ≤ (K : ℝ) := Nat.le_ceil L
  have hKupper : (K : ℝ) ≤ 2*L := by
    have hh := Nat.ceil_lt_add_one hLpos.le
    change (K : ℝ) < L+1 at hh
    linarith
  have hK2 : 2 ≤ K := by exact_mod_cast (show (2:ℝ) ≤ K by linarith)
  have hlogK : 1 ≤ Real.log K := hlogL.trans (Real.log_le_log hLpos hLK)
  have hlogKupper : Real.log K ≤ 2 * Real.log L := by
    have hh := Real.log_le_log (by positivity : (0:ℝ)<K) hKupper
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (ne_of_gt hLpos)] at hh
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have hT : 1 ≤ Real.sqrt L := by
    have hs := Real.sq_sqrt hLpos.le
    have ht := Real.sqrt_nonneg L
    nlinarith
  have hTpos : 0 < Real.sqrt L := by linarith
  have hsqrtle : Real.sqrt L ≤ L := by
    have hs := Real.sq_sqrt hLpos.le
    nlinarith
  have hKsqrt : Real.sqrt L ≤ (K:ℝ) := hsqrtle.trans hLK
  have hinv : 1 / (K : ℝ) ≤ 1 / Real.sqrt L := by
    exact one_div_le_one_div_of_le hTpos hKsqrt
  have hdelta : (1 + Real.sqrt L) / L ≤ 2 / Real.sqrt L := by
    have hs := Real.sq_sqrt hLpos.le
    apply (div_le_div_iff₀ hLpos hTpos).2
    nlinarith
  let Tail : ℝ := b * Real.log (2 * (D:ℝ)) / K
  let R : ℝ := Real.log (Real.log K) + C₀ + Tail / Real.log K
  let W : ℝ := Real.log K * (Real.log (Real.log K) + C₀) + Tail
  have htail : Tail ≤ 2*b := by
    dsimp [Tail]
    apply (div_le_iff₀ (by positivity : (0:ℝ)<K)).2
    nlinarith [mul_le_mul_of_nonneg_left hDlog hb, mul_le_mul_of_nonneg_left hLK hb]
  have hloglog : Real.log (Real.log K) ≤ Real.log (Real.log L)+1 := by
    have hh := Real.log_le_log (by linarith : (0:ℝ) < Real.log K) hlogKupper
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by linarith : Real.log L ≠ 0)] at hh
    have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith
  have htaildiv : Tail / Real.log K ≤ 2*b := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log K)).2
    nlinarith
  have hR : R ≤ Real.log (Real.log L) + r := by dsimp [R, r]; linarith
  have hW : W ≤ w*(Real.log L)^2 := by
    have hloglogL := Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log L)
    have hz2 : 1 ≤ (Real.log L)^2 := one_le_pow₀ hlogL
    have hterm : Real.log (Real.log K) + C₀ ≤ (1+C₀)*Real.log L := by
      nlinarith [mul_nonneg hC₀ (sub_nonneg.mpr hlogL)]
    have hp := mul_le_mul hlogKupper hterm (add_nonneg (Real.log_nonneg hlogK) hC₀)
      (by linarith : 0 ≤ 2 * Real.log L)
    dsimp [W, w]
    nlinarith [mul_nonneg hb (sub_nonneg.mpr hz2)]
  obtain ⟨eH, eV, heq, heH, heV⟩ := hboxL h y D K hD hK2 hshift hshiftD hy
  refine ⟨eH, eV, heq, ?_, heV⟩
  apply heH.trans
  change ((A * ((1 + Real.sqrt L) / L) * (Real.log K * (1 + Real.log K)) + B / K) *
    Real.exp (2*C₁)) * Real.exp (a*R) +
      U * ((J * ((1+Real.sqrt L)/L) * W) * Real.exp (M*R)) ≤ _
  have hreplace : B / (K:ℝ) ≤ B / Real.sqrt L := by
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv hB
  calc
    _ ≤ ((A * ((1 + Real.sqrt L) / L) * (Real.log K * (1 + Real.log K)) + B / Real.sqrt L) *
        Real.exp (2*C₁)) * Real.exp (a*R) +
          U * ((J * ((1+Real.sqrt L)/L) * W) * Real.exp (M*R)) := by gcongr
    _ ≤ C * (Real.log L)^(N+2) / Real.sqrt L := by
      exact product_error_polylog A B C₁ J M U a ((1+Real.sqrt L)/L)
        (Real.log K) R W (Real.sqrt L) (Real.log L) r w N
        hA hB ha hJ hM hU.le (by positivity) hT hlogL hw hdelta (by linarith) hlogKupper hR hW hna hnm

#print axioms paperDensity_fourierBox_polylog
end PrimeShifts
