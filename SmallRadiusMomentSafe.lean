module
public import SmallRadiusCutoffMargin
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The class-conditioned second moment follows from ordinary unweighted
progression savings for the relevant finite orders, with all cutoff and
normalization losses explicit. -/
theorem small_radius_moment_with_safe_envelope
    (M : ℕ) (w χ : ℝ → ℝ) (ρ r C₀ : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (X Y N : ℝ → ℕ) (σ σ' : ℝ) (hσ : σ < σ')
    (P : ℝ → Finset ℕ) (b : ℝ → ℕ)
    (hbase : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ a ∈ J L, shiftGoodInClass (primorial (smallRadiusCutoff L)) (b L) a) ∧
      (∀ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
        ∀ a ∈ J L, (n:ℤ)+a ≠ 0))
    (hdata : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L : ℝ) ≤ L^2 ∧
      (∀ a ∈ J L, a ≠ 0 ∧ |a| ≤ D L) ∧
      Real.exp ((ρ+ρ)*L) ≤ (N L)*(N L) ∧ 0 < (Y L:ℝ) ∧
      (∀ p ∈ P L, p.Prime ∧ N L*N L < p) ∧
      b L < primorial (smallRadiusCutoff L) ∧
      (b L).Coprime (primorial (smallRadiusCutoff L)) ∧
      (J L).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀)
    (hNupper : ∀ᶠ L : ℝ in atTop, ((N L*N L:ℕ):ℝ) ≤ Real.exp (σ*L))
    (hsaving : ∀ s ≤ M+M, ∀ᶠ L : ℝ in atTop,
      2 ≤ (⌈Real.exp (σ'*L)⌉₊) ∧ 1 ≤ Real.log ((⌈Real.exp (σ'*L)⌉₊)) ∧ 1 ≤ 2*L ∧
      Real.log ((⌈Real.exp (σ'*L)⌉₊)) ≤ 2*L ∧ Real.log (X L+Y L) ≤ 2*L ∧ (⌈Real.exp (σ'*L)⌉₊) ≤ Y L ∧
      (∀ p ∈ P L, p.Prime ∧ X L ≤ p ∧ p ≤ X L+Y L) ∧
      (∑ q ∈ squarefreeCorrelationModuli ((⌈Real.exp (σ'*L)⌉₊)), maxReducedProgressionError (P L) (Y L) q) ≤
        (Y L:ℝ) / (2*L)^(2*((3*s+3)+1)+3+⌈((2:ℝ)^s)^2⌉₊)) :
    Tendsto (fun L : ℝ =>
      (∑ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
        Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^2) /
          ((Y L:ℝ) / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) -
      ∑ j ∈ Finset.range (M+1), conditionedClassMain M j w χ (J L) L) atTop (𝓝 0) := by
  apply conditioned_second_moment_of_unweighted_savings M w χ ρ r C₀ hρ hr hC₀ hw hwcompact hχ hcut hvanish J D X Y (fun L => ⌈Real.exp (σ'*L)⌉₊) N P b (fun L => 2*L) (fun s => 3*s+3) (by exact tendsto_id.const_mul_atTop (by norm_num)) hbase hdata
  intro s hs
  filter_upwards [hsaving s hs, hNupper, small_radius_conditioned_natural_cutoff σ σ' hσ, hdata, eventually_ge_atTop (3:ℝ)] with L ht hN hcutoff hd hL
  rcases ht with ⟨hK,hlog,hL1,hlogK,htop,hKY,hP,hsum⟩
  rcases hd with ⟨_,hD,hDL,hshift,_,_,_,_,_,_⟩
  have hbudget := small_radius_actual_power_budget s L (J L) (D L) hL hD hDL (fun a ha => (hshift a ha).2)
  have hpow : L^(3*s+3) ≤ (2*L)^(3*s+3) := pow_le_pow_left₀ (by linarith) (by linarith) _
  exact ⟨hK,hlog,hL1,hlogK,htop,hKY,hcutoff (N L) hN,hP,hsum,hbudget.trans hpow⟩

/-- The interval endpoint is strictly above the source logarithmic scale,
so an envelope of exactly log X cannot cover a positive-length interval. -/
theorem source_endpoint_log_strict (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) :
    Real.log X < Real.log (X+Y) :=
  Real.log_lt_log hX (by linarith)

/-- For a source interval of length at most X, twice the source logarithm
covers the logarithm of the endpoint whenever X is at least 2. -/
theorem source_endpoint_log_le_twice (X Y : ℝ) (hX : 2 ≤ X) (hY : 0 ≤ Y) (hYX : Y ≤ X) :
    Real.log (X+Y) ≤ 2*Real.log X := by
  have hpos : 0 < X+Y := by linarith
  have hXpos : 0 < X := by linarith
  have h := Real.log_le_log hpos (show X+Y ≤ 2*X by linarith)
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (ne_of_gt hXpos)] at h
  have hlog2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  linarith

#print axioms source_endpoint_log_strict
#print axioms source_endpoint_log_le_twice

#print axioms small_radius_moment_with_safe_envelope
end PrimeShifts
