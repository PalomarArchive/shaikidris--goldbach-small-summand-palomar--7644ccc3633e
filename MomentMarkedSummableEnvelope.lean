module
public import MomentMarkedSaving
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- Retaining the marked 1/L factor and one extra power in the progression
saving gives an envelope that remains negligible after O(L) markers. -/
theorem marked_fixed_dimension_envelope
    (n b : ℕ) (L K z C D C₀ : ℝ)
    (hL : 1 ≤ L) (hK : 0 ≤ K) (hz : L ≤ z)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hC₀ : 0 ≤ C₀) (hKL : K ≤ C₀*L) :
    K^n * (D / z^(n+2)) + (C * (Real.log L)^b / Real.sqrt L) * L⁻¹ *
        ∑ t ∈ Finset.range (n+1), (4*K/L)^t ≤
      (C₀^n * D) / L^2 +
        (C * ∑ t ∈ Finset.range (n+1), (4*C₀)^t) * ((Real.log L)^b / (L * Real.sqrt L)) := by
  have hL0 : 0 < L := by linarith
  have hkpow : K^n ≤ (C₀*L)^n := pow_le_pow_left₀ hK hKL n
  have hden : L^(n+2) ≤ z^(n+2) := pow_le_pow_left₀ hL0.le hz _
  have hr : K^n / z^(n+2) ≤ C₀^n / L^2 := by
    calc
      _ ≤ (C₀*L)^n / L^(n+2) := by gcongr
      _ = C₀^n / L^2 := by rw [mul_pow, pow_add]; field_simp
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
  have hfactor : 0 ≤ (C * (Real.log L)^b / Real.sqrt L) * L⁻¹ := by positivity
  have hfirst := mul_le_mul_of_nonneg_right hr hD
  have hsecond := mul_le_mul_of_nonneg_left hgeom hfactor
  have hh := add_le_add hfirst hsecond
  convert hh using 1 <;> ring

/-- Multiplying the marked envelope by L still tends to zero, making it
suitable for a family of O(L) marked shifts. -/
theorem marked_envelope_times_linear_tendsto (n b : ℕ) (C D C₀ : ℝ) :
    Tendsto (fun L : ℝ => L * ((C₀^n * D) / L^2 +
      (C * ∑ t ∈ Finset.range (n+1), (4*C₀)^t) * ((Real.log L)^b / (L * Real.sqrt L))))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun L : ℝ => (C₀^n * D) / L) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0))
  have h2 : Tendsto (fun L : ℝ =>
      (C * ∑ t ∈ Finset.range (n+1), (4*C₀)^t) * ((Real.log L)^b / Real.sqrt L)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (moment_log_pow_div_sqrt_tendsto b)
  have hsum : Tendsto (fun L : ℝ => (C₀^n * D) / L +
      (C * ∑ t ∈ Finset.range (n+1), (4*C₀)^t) * ((Real.log L)^b / Real.sqrt L)) atTop (𝓝 0) := by
    simpa using h1.add h2
  apply hsum.congr'
  filter_upwards [eventually_ne_atTop (0:ℝ)] with L hL
  field_simp

theorem marked_offdiagonal_summable_envelope
    (M j k : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C B Cd : ℝ, ∃ b : ℕ, 0 ≤ C ∧ 0 ≤ B ∧ 0 ≤ Cd ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (J : Finset ℤ) (Q : Finset (Finset ℤ × Finset ℤ)) (a : ℤ)
      (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y A z : ℝ) (E : ℕ → ℝ) (R : ℕ),
      a ∉ J → Q ⊆ J.powerset.product J.powerset →
      (∀ p ∈ Q, p.1.card = j ∧ p.2.card = k ∧ a ∉ p.1 ∧ a ∉ p.2 ∧ p.1 ≠ p.2) →
      (J.card : ℝ) ≤ C₀*L → L ≤ z →
      1 ≤ D → (D : ℝ) ≤ Real.exp L →
      (∀ p ∈ Q, (∀ t, markedPairShift j k a p t ≠ 0) ∧ (∀ t, |markedPairShift j k a p t| ≤ D)) →
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ ((N^4 : ℕ) : ℝ) →
      2 ≤ N^4 → 1 ≤ Real.log ((N^4 : ℕ) : ℝ) → 0 < Y → 1 ≤ z → Real.log ((N^4 : ℕ) : ℝ) ≤ z →
      0 ≤ A → A ≤ Y*z^R → (∀ q, 0 ≤ E q) →
      (∀ q ∈ squarefreeCorrelationModuli (N^4), E q ≤ A/q) →
      (∑ q ∈ squarefreeCorrelationModuli (N^4), E q) ≤
        Y / z^(2*(j+k+2)+R+⌈((2:ℝ)^((1+1)+(j+k)))^2⌉₊) →
      (∀ p ∈ P, p.Prime ∧ N^4 < p) →
      (∀ q ∈ squarefreeCorrelationModuli (N^4), ∀ c < q, c.Coprime q →
        |logPrimeResidue P q c - Y / q.totient| ≤ E q) →
      |∑ p ∈ Q, markedAllPairCorrelation M N w χ G L Y P a p| ≤
        (C₀^(j+k) * (B * Real.sqrt Cd)) / L^2 +
        (C * ∑ t ∈ Finset.range (j+k+1), (4*C₀)^t) * ((Real.log L)^b / (L * Real.sqrt L)) := by
  obtain ⟨C,b,hC,hcorr⟩ := marked_offdiagonal_block_union_bound
    M j k w χ G ρ r hρ hr hw hwcompact hχ hcut hvanish hG hGc hGs
  obtain ⟨B,hB,hbound⟩ := marked_pair_test_uniform_bound M j k w χ G ρ r hρ hr
    hw hwcompact hχ hcut hvanish hG hGc hGs
  obtain ⟨Cd,hCd,hsaving⟩ := correlation_progression_error_saving ((1+1)+(j+k))
  refine ⟨C,B,Cd,b,hC,hB,hCd,?_⟩
  filter_upwards [hcorr, eventually_ge_atTop (1:ℝ)] with L hL hLone
  intro J Q a D N P Y A z E R ha hQ hdim hKL hLz hD hDexp hshift hN hN2 hlog hY hz hlogz hA hAbound hE hpoint hsum hP hAP
  have hLpos : 0 < L := by linarith
  have hb := hL J Q a D N P Y B E ha hQ hdim hD hDexp hshift hN hY hB
    (fun d _ => hbound L hLpos d) hE hP hAP
  have hsaving' := hsaving (N^4) E Y A z (j+k+2) R hN2 hlog hY hz hlogz hA hAbound
    (fun q _ => hE q) hpoint hsum
  have hm := mul_le_mul_of_nonneg_left hsaving' hB
  have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ (J.card : ℝ)^(j+k) by positivity)
  have hprogress : (J.card : ℝ)^(j+k) * (B * (∑ q ∈ squarefreeCorrelationModuli (N^4),
      (((2^((1+1)+(j+k)))^q.primeFactors.card : ℕ) : ℝ) * E q) / Y) ≤
      (J.card : ℝ)^(j+k) * ((B * Real.sqrt Cd) / z^(j+k+2)) := by
    convert hm' using 1 <;> ring
  have hraw : |∑ p ∈ Q, markedAllPairCorrelation M N w χ G L Y P a p| ≤
      (J.card : ℝ)^(j+k) * ((B * Real.sqrt Cd) / z^(j+k+2)) +
      (C * (Real.log L)^b / Real.sqrt L) * L⁻¹ *
        ∑ t ∈ Finset.range (j+k+1), ((4 * J.card : ℝ) / L)^t := by linarith [hb,hprogress]
  have he := marked_fixed_dimension_envelope (j+k) b L (J.card : ℝ) z C (B*Real.sqrt Cd) C₀
    hLone (by positivity) hLz hC (by positivity) hC₀ hKL
  exact hraw.trans he

#print axioms marked_offdiagonal_summable_envelope
#print axioms marked_envelope_times_linear_tendsto
#print axioms marked_fixed_dimension_envelope
end PrimeShifts
