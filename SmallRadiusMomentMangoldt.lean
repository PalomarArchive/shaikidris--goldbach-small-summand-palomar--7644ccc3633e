module
public import SmallRadiusMomentOne
public import ProgressionVariableInterval
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The class-conditioned second moment follows from one von Mangoldt
distribution saving, with interval geometry and normalization explicit. -/
theorem small_radius_moment_of_one_mangoldt_saving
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
    (σ₁ θ : ℝ) (hmargin : σ₁ + 1/2 < θ)
    (hsource : ∀ᶠ L : ℝ in atTop, P L = primesInBlock (X L:ℝ) (Y L:ℝ))
    (htransfer : ∀ᶠ L : ℝ in atTop,
      ((⌈Real.exp (σ'*L)⌉₊:ℕ):ℝ) ≤ Real.exp (σ₁*L) ∧
      1 ≤ (X L:ℝ) + (Y L:ℝ) ∧ (X L:ℝ)+(Y L:ℝ) ≤ 2*Real.exp L ∧
      Real.exp (θ*L) ≤ (Y L:ℝ))
    (hMangoldt : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxMangoldtBlockError (X L:ℝ) (Y L:ℝ) q) / (Y L:ℝ)) *
      L^(2*((3*(M+M)+3)+1)+3+⌈((2:ℝ)^(M+M))^2⌉₊+1)) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ =>
      (∑ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
        Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^2) /
          ((Y L:ℝ) / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) -
      ∑ j ∈ Finset.range (M+1), conditionedClassMain M j w χ (J L) L) atTop (𝓝 0) := by
  apply small_radius_moment_of_one_saving M w χ ρ r C₀ hρ hr hC₀ hw hwcompact hχ hcut hvanish J D X Y N σ σ' hσ P b hbase hdata hNupper hgeom
  let k : ℕ := 2*((3*(M+M)+3)+1)+3+⌈((2:ℝ)^(M+M))^2⌉₊+1
  have hlimit := prime_progression_saving_variable_interval σ₁ θ hmargin k
    (fun L => ⌈Real.exp (σ'*L)⌉₊) (fun L => (X L:ℝ)) (fun L => (Y L:ℝ)) htransfer hMangoldt
  have he := hlimit.eventually (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [he,htransfer,hsource,eventually_ge_atTop (1:ℝ)] with L he ht hp hL
  rw [hp]
  have hy : 0 < (Y L:ℝ) := (Real.exp_pos _).trans_le ht.2.2.2
  have hl : 0 < L := by linarith
  have hv : 0 < L^k := pow_pos hl _
  apply (le_div_iff₀ hv).2
  have he' : ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
      maxReducedProgressionError (primesInBlock (X L:ℝ) (Y L:ℝ)) (Y L:ℝ) q) * L^k)/(Y L:ℝ) ≤ 1 := by
    convert he.le using 1; ring
  have hfinal := (div_le_iff₀ hy).mp he'
  simpa only [one_mul] using hfinal

#print axioms small_radius_moment_of_one_mangoldt_saving
end PrimeShifts
