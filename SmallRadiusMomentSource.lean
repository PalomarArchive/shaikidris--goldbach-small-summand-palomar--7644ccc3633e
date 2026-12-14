module
public import SmallRadiusGeometricCutoff
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The class-conditioned second moment follows from ordinary unweighted
progression savings for the relevant finite orders, with all cutoff and
normalization losses explicit. -/
theorem small_radius_moment_on_log_source
    (M : ℕ) (w χ : ℝ → ℝ) (ρ r C₀ : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (X Y N : ℝ → ℕ) (σ σ' : ℝ) (hσ : σ < σ') (hσ' : 0 < σ') (hσ'2 : σ' < 2)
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
    (hsource : ∀ᶠ L : ℝ in atTop,
      2 ≤ X L ∧ Y L ≤ X L ∧ Real.log (X L) ≤ L+1 ∧
      (⌈Real.exp (σ'*L)⌉₊) ≤ Y L ∧
      (∀ p ∈ P L, p.Prime ∧ X L ≤ p ∧ p ≤ X L+Y L))
    (hBV : ∀ T : ℕ, ∃ C : ℝ, ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊), maxReducedProgressionError (P L) (Y L) q) ≤
        C * ((Y L:ℝ) / L^T)) :
    Tendsto (fun L : ℝ =>
      (∑ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
        Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^2) /
          ((Y L:ℝ) / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) -
      ∑ j ∈ Finset.range (M+1), conditionedClassMain M j w χ (J L) L) atTop (𝓝 0) := by
  apply small_radius_moment_of_bigO_savings M w χ ρ r C₀ hρ hr hC₀ hw hwcompact hχ hcut hvanish J D X Y N σ σ' hσ P b hbase hdata hNupper
  · filter_upwards [hsource, exponential_cutoff_log_conditions σ' hσ' hσ'2, eventually_ge_atTop (2:ℝ)] with L hs hg hLtwo
    rcases hs with ⟨hX,hY,hlog,hKY,hP⟩
    rcases hg with ⟨hK,hKlog,hL,hKbound⟩
    have hXreal : (2:ℝ) ≤ X L := by exact_mod_cast hX
    have hYreal : (Y L:ℝ) ≤ X L := by exact_mod_cast hY
    have htop : Real.log (X L+Y L) ≤ 2*L := by
      have hpos : (0:ℝ) < (X L:ℝ) + (Y L:ℝ) := by positivity
      have hh := Real.log_le_log hpos (show (X L:ℝ)+(Y L:ℝ) ≤ 2*(X L:ℝ) by linarith)
      rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : (X L:ℝ) ≠ 0)] at hh
      have hlog2 : Real.log (2:ℝ) ≤ 1 := by
        have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
        linarith
      push_cast
      linarith
    exact ⟨hK,hKlog,hL,hKbound,htop,hKY,hP⟩
  · exact hBV

#print axioms small_radius_moment_on_log_source
end PrimeShifts
