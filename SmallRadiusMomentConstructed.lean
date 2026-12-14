module
public import SmallRadiusDivisorLevel
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The class-conditioned second moment follows from ordinary unweighted
progression savings for the relevant finite orders, with all cutoff and
normalization losses explicit. -/
theorem small_radius_moment_with_constructed_level
    (M : ℕ) (w χ : ℝ → ℝ) (ρ r C₀ : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (X Y N : ℝ → ℕ) (σ σ' : ℝ) (hσ : σ < σ') (hgap : ρ+ρ < σ) (hσ1 : σ < 1) (hσ' : 0 < σ') (hσ'2 : σ' < 2) (θ : ℝ) (hθ : σ' < θ)
    (P : ℝ → Finset ℕ) (b : ℝ → ℕ)
    (hstruct : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L : ℝ) ≤ L^2 ∧
      (∀ a ∈ J L, a ≠ 0 ∧ |a| ≤ D L) ∧
      b L < primorial (smallRadiusCutoff L) ∧
      (b L).Coprime (primorial (smallRadiusCutoff L)) ∧
      (J L).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀ ∧
      (∀ a ∈ J L, shiftGoodInClass (primorial (smallRadiusCutoff L)) (b L) a))
    (hθ1 : θ ≤ 1)
    (hrounded : ∀ᶠ L : ℝ in atTop,
      X L = ⌈Real.exp L⌉₊ ∧ Y L = ⌊Real.exp (θ*L)⌋₊ ∧ N L = ⌈Real.exp (ρ*L)⌉₊ ∧
      P L = (Finset.Ioc (X L) (X L+Y L)).filter Nat.Prime)
    (hBV : ∀ T : ℕ, ∃ C : ℝ, ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊), maxReducedProgressionError (P L) (Y L) q) ≤
        C * ((Y L:ℝ) / L^T)) :
    Tendsto (fun n : ℕ => let L : ℝ := Real.log n
      (∑ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
        Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^2) /
          ((Y L:ℝ) / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) -
      ∑ j ∈ Finset.range (M+1), conditionedClassMain M j w χ (J L) L) atTop (𝓝 0) := by
  have hbase : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ a ∈ J L, shiftGoodInClass (primorial (smallRadiusCutoff L)) (b L) a) ∧
      (∀ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
        ∀ a ∈ J L, (n:ℤ)+a ≠ 0) := by
    filter_upwards [hstruct,hrounded,rounded_divisor_level_bounds ρ σ hρ hgap,
      rounded_divisor_source_conditions ρ σ θ hρ hgap hσ1] with L hs hr hn hp
    rcases hs with ⟨hL,hD,hDL,hshift,hb,hbc,hsize,hgood⟩
    rcases hr with ⟨hX,hY,hN,hP⟩
    refine ⟨hL,?_,hgood,?_⟩
    · simpa [hN] using hn.1
    · intro n hn a ha
      have hin := (Finset.mem_filter.mp hn).1
      rw [hP] at hin
      have hp' := hp (D L) (J L) hDL (fun a ha => (hshift a ha).2) n (by simpa [← hX,← hY] using hin)
      exact hp'.2.2 a ha
  have hdata : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L : ℝ) ≤ L^2 ∧
      (∀ a ∈ J L, a ≠ 0 ∧ |a| ≤ D L) ∧
      Real.exp ((ρ+ρ)*L) ≤ (N L)*(N L) ∧ 0 < (Y L:ℝ) ∧
      (∀ p ∈ P L, p.Prime ∧ N L*N L < p) ∧
      b L < primorial (smallRadiusCutoff L) ∧
      (b L).Coprime (primorial (smallRadiusCutoff L)) ∧
      (J L).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀ := by
    filter_upwards [hstruct,hrounded,rounded_divisor_level_bounds ρ σ hρ hgap,
      rounded_divisor_source_conditions ρ σ θ hρ hgap hσ1,
      rounded_exponential_source_conditions θ (lt_trans hσ' hθ) hθ1] with L hs hr hn hp hy
    rcases hs with ⟨hL,hD,hDL,hshift,hb,hbc,hsize,hgood⟩
    rcases hr with ⟨hX,hY,hN,hP⟩
    refine ⟨hL,hD,hDL,hshift,?_,?_,?_,hb,hbc,hsize⟩
    · simpa only [hN,Nat.cast_mul] using hn.2.1
    · have hypos : (0:ℝ) < (⌊Real.exp (θ*L)⌋₊:ℝ) := lt_of_lt_of_le (by positivity) hy.2.2.2
      simpa [hY] using hypos
    · intro p hmem
      rw [hP] at hmem
      have hh := hp (D L) (J L) hDL (fun a ha => (hshift a ha).2) p (by simpa [← hX,← hY] using hmem)
      exact ⟨hh.1,by simpa [hN] using hh.2.1⟩
  have hNupper : ∀ᶠ L : ℝ in atTop, ((N L*N L:ℕ):ℝ) ≤ Real.exp (σ*L) := by
    filter_upwards [hrounded,rounded_divisor_level_bounds ρ σ hρ hgap] with L hr hn
    exact by simpa [hr.2.2.1] using hn.2.2
  have hrounded' : ∀ᶠ L : ℝ in atTop,
      X L = ⌈Real.exp L⌉₊ ∧ Y L = ⌊Real.exp (θ*L)⌋₊ ∧
      P L = (Finset.Ioc (X L) (X L+Y L)).filter Nat.Prime := by
    filter_upwards [hrounded] with L h
    exact ⟨h.1,h.2.1,h.2.2.2⟩
  exact small_radius_moment_for_natural_sources M w χ ρ r C₀ hρ hr hC₀ hw hwcompact hχ hcut hvanish J D X Y N σ σ' hσ hσ' hσ'2 θ hθ P b hbase hdata hNupper hθ1 hrounded' hBV

#print axioms small_radius_moment_with_constructed_level
end PrimeShifts
