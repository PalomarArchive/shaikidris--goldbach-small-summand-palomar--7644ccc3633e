module
public import SmallRadiusDistributionTransfer
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The class-conditioned second moment follows from ordinary unweighted
progression savings for the relevant finite orders, with all cutoff and
normalization losses explicit. -/
theorem small_radius_moment_of_one_saving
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
    (hgeom : ∀ᶠ L : ℝ in atTop,
      2 ≤ (⌈Real.exp (σ'*L)⌉₊) ∧ 1 ≤ Real.log ((⌈Real.exp (σ'*L)⌉₊)) ∧ 1 ≤ 2*L ∧
      Real.log ((⌈Real.exp (σ'*L)⌉₊)) ≤ 2*L ∧ Real.log (X L+Y L) ≤ 2*L ∧ (⌈Real.exp (σ'*L)⌉₊) ≤ Y L ∧
      (∀ p ∈ P L, p.Prime ∧ X L ≤ p ∧ p ≤ X L+Y L))
    (hBV : ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊), maxReducedProgressionError (P L) (Y L) q) ≤
        (Y L:ℝ) / L^(2*((3*(M+M)+3)+1)+3+⌈((2:ℝ)^(M+M))^2⌉₊+1)) :
    Tendsto (fun L : ℝ =>
      (∑ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
        Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^2) /
          ((Y L:ℝ) / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) -
      ∑ j ∈ Finset.range (M+1), conditionedClassMain M j w χ (J L) L) atTop (𝓝 0) := by
  apply small_radius_moment_with_safe_envelope M w χ ρ r C₀ hρ hr hC₀ hw hwcompact hχ hcut hvanish J D X Y N σ σ' hσ P b hbase hdata hNupper
  intro s hs
  let T : ℕ := 2*((3*s+3)+1)+3+⌈((2:ℝ)^s)^2⌉₊
  have hdim : s ≤ M+M := hs
  have hpow : (2:ℝ)^s ≤ (2:ℝ)^(M+M) := pow_le_pow_right₀ (by norm_num) hdim
  have hsq : ((2:ℝ)^s)^2 ≤ ((2:ℝ)^(M+M))^2 := pow_le_pow_left₀ (by positivity) hpow 2
  have hceil : ⌈((2:ℝ)^s)^2⌉₊ ≤ ⌈((2:ℝ)^(M+M))^2⌉₊ := Nat.ceil_mono hsq
  have hexp : T+1 ≤ 2*((3*(M+M)+3)+1)+3+⌈((2:ℝ)^(M+M))^2⌉₊+1 := by dsimp [T]; omega
  filter_upwards [hgeom,hBV,eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((2:ℝ)^T)] with L hg hb hL hp
  have hpowL : L^(T+1) ≤ L^(2*((3*(M+M)+3)+1)+3+⌈((2:ℝ)^(M+M))^2⌉₊+1) := pow_le_pow_right₀ hL hexp
  have hb' : (∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊), maxReducedProgressionError (P L) (Y L) q) ≤ (Y L:ℝ)/L^(T+1) :=
    hb.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hpowL)
  have he := logarithmic_saving_absorbs_doubled_scale T _ _ L (by positivity) hL hp hb' 
  rcases hg with ⟨hK,hlog,hL1,hlogK,htop,hKY,hP⟩
  exact ⟨hK,hlog,hL1,hlogK,htop,hKY,hP,he⟩

#print axioms small_radius_moment_of_one_saving
end PrimeShifts
