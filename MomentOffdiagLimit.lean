module
public import MomentProgressionAggregate
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- A fixed logarithmic power is negligible against the square root. -/
theorem moment_log_pow_div_sqrt_tendsto (b : ℕ) :
    Tendsto (fun L : ℝ => (Real.log L)^b / Real.sqrt L) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (b:ℝ) (show (0:ℝ) < (1/2:ℝ) by norm_num)).tendsto_div_nhds_zero
  simpa only [Real.rpow_natCast, Real.sqrt_eq_rpow] using h

/-- The explicit fixed-dimension error is bounded by one inverse power and
one logarithm-over-square-root term when the list has O(L) shifts. -/
theorem offdiagonal_fixed_dimension_envelope
    (n b : ℕ) (L K z C D C₀ : ℝ)
    (hL : 1 ≤ L) (hK : 0 ≤ K) (hz : L ≤ z)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hC₀ : 0 ≤ C₀) (hKL : K ≤ C₀*L) :
    K^n * (D / z^(n+1)) + (C * (Real.log L)^b / Real.sqrt L) *
        ∑ t ∈ Finset.range (n+1), (4*K/L)^t ≤
      (C₀^n * D) / L +
        (C * ∑ t ∈ Finset.range (n+1), (4*C₀)^t) * ((Real.log L)^b / Real.sqrt L) := by
  have hL0 : 0 < L := by linarith
  have hz0 : 0 < z := lt_of_lt_of_le hL0 hz
  have hkpow : K^n ≤ (C₀*L)^n := pow_le_pow_left₀ hK hKL n
  have hden : L^(n+1) ≤ z^(n+1) := pow_le_pow_left₀ hL0.le hz _
  have hr : K^n / z^(n+1) ≤ C₀^n / L := by
    calc
      _ ≤ (C₀*L)^n / L^(n+1) := by gcongr
      _ = C₀^n / L := by rw [mul_pow, pow_succ]; field_simp
  have hbase : 4*K/L ≤ 4*C₀ := by
    apply (div_le_iff₀ hL0).2
    nlinarith
  have hbase0 : 0 ≤ 4*K/L := by positivity
  have hgeom : (∑ t ∈ Finset.range (n+1), (4*K/L)^t) ≤
      ∑ t ∈ Finset.range (n+1), (4*C₀)^t := by
    apply Finset.sum_le_sum
    intro t ht
    exact pow_le_pow_left₀ hbase0 hbase t
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hfactor : 0 ≤ C * (Real.log L)^b / Real.sqrt L := by positivity
  have hfirst := mul_le_mul_of_nonneg_right hr hD
  have hsecond := mul_le_mul_of_nonneg_left hgeom hfactor
  have hh := add_le_add hfirst hsecond
  convert hh using 1 <;> ring

/-- The majorant used above vanishes for fixed dimension and constants. -/
theorem offdiagonal_fixed_envelope_tendsto (n b : ℕ) (C D C₀ : ℝ) :
    Tendsto (fun L : ℝ => (C₀^n * D) / L +
      (C * ∑ t ∈ Finset.range (n+1), (4*C₀)^t) * ((Real.log L)^b / Real.sqrt L))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun L : ℝ => (C₀^n * D) / L) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0))
  have h2 : Tendsto (fun L : ℝ =>
      (C * ∑ t ∈ Finset.range (n+1), (4*C₀)^t) * ((Real.log L)^b / Real.sqrt L)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (moment_log_pow_div_sqrt_tendsto b)
  simpa using h1.add h2


theorem fixed_dimension_offdiagonal_vanishing_envelope
    (M j k : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C B Cd : ℝ, ∃ b : ℕ, 0 ≤ C ∧ 0 ≤ B ∧ 0 ≤ Cd ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (J : Finset ℤ) (Q : Finset (Finset ℤ × Finset ℤ))
      (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y A z : ℝ) (E : ℕ → ℝ) (R : ℕ),
      Q ⊆ J.powerset.product J.powerset →
      (∀ p ∈ Q, p.1.card = j ∧ p.2.card = k ∧ p.1 ≠ p.2) →
      (J.card : ℝ) ≤ C₀*L → L ≤ z →
      1 ≤ D → (D : ℝ) ≤ Real.exp L → Real.exp ((ρ+ρ)*L) ≤ N →
      2 ≤ N → 1 ≤ Real.log N → 0 < Y → 1 ≤ z → Real.log N ≤ z →
      0 ≤ A → A ≤ Y*z^R → (∀ q, 0 ≤ E q) →
      (∀ q ∈ squarefreeCorrelationModuli N, E q ≤ A/q) →
      (∑ q ∈ squarefreeCorrelationModuli N, E q) ≤
        Y / z^(2*(j+k+1)+R+⌈((2:ℝ)^(j+k))^2⌉₊) →
      (∀ p ∈ P, p.Prime ∧ N < p) →
      (∀ q ∈ squarefreeCorrelationModuli N, ∀ a < q, a.Coprime q →
        |logPrimeResidue P q a - Y / q.totient| ≤ E q) →
      (∀ (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = k), (S,T) ∈ Q →
        (∀ i, (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i ≠ 0) ∧
        (∀ i, |(Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i| ≤ D)) →
      |∑ p ∈ Q, fixedDimensionCorrelation M j k w χ L N P Y p| ≤
        (C₀^(j+k) * (B * Real.sqrt Cd)) / L +
        (C * ∑ t ∈ Finset.range (j+k+1), (4*C₀)^t) * ((Real.log L)^b / Real.sqrt L) := by
  obtain ⟨C,B,Cd,b,hC,hB,hCd,hcorr⟩ := fixed_dimension_offdiagonal_unweighted_saving
    M j k w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  refine ⟨C,B,Cd,b,hC,hB,hCd,?_⟩
  filter_upwards [hcorr, eventually_ge_atTop (1:ℝ)] with L hL hLone
  intro J Q D N P Y A z E R hQ hdim hKL hLz hD hDexp hN hN2 hlog hY hz hlogz hA hAbound hE hpoint hsum hP hAP hshift
  have hb := hL J Q D N P Y A z E (j+k+1) R hQ hdim hD hDexp hN hN2 hlog hY hz hlogz hA hAbound hE hpoint hsum hP hAP hshift
  have he := offdiagonal_fixed_dimension_envelope (j+k) b L (J.card : ℝ) z C (B*Real.sqrt Cd) C₀
    hLone (by positivity) hLz hC (by positivity) hC₀ hKL
  apply hb.trans
  convert he using 1 <;> ring

/-- Any actual fixed-dimension off-diagonal sum satisfying the verified
envelope eventually tends to zero. -/
theorem offdiagonal_of_eventual_envelope_tendsto (n b : ℕ) (C D C₀ : ℝ)
    (f : ℝ → ℝ)
    (hf : ∀ᶠ L : ℝ in atTop, |f L| ≤ (C₀^n * D) / L +
      (C * ∑ t ∈ Finset.range (n+1), (4*C₀)^t) * ((Real.log L)^b / Real.sqrt L)) :
    Tendsto f atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (offdiagonal_fixed_envelope_tendsto n b C D C₀)
  simpa only [Real.norm_eq_abs] using hf

#print axioms offdiagonal_of_eventual_envelope_tendsto

#print axioms fixed_dimension_offdiagonal_vanishing_envelope

#print axioms offdiagonal_fixed_dimension_envelope
#print axioms offdiagonal_fixed_envelope_tendsto
end PrimeShifts
