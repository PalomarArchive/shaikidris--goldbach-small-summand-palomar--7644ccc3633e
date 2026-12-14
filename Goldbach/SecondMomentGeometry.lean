module
public import Goldbach.SecondMomentActual
public import Goldbach.FourthSourceGeometry
public import Goldbach.CutoffAlignment
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory Set PrimeShifts
open scoped ContDiff SchwartzMap Topology

/-- For fourth-power-bounded shifts, the actual second-moment asymptotic
requires only the displayed good-class and radius/density conditions: target
positivity and alignment of the two divisor cutoffs follow automatically. -/
theorem integer_second_moment_of_class_geometry (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M : ℕ) (w χ : ℝ → ℝ) (ρ r C₀ : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hvanish : ∀ x, x < r → w x = 0)
    (hgap : ρ+ρ < σ) (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (b : ℝ → ℕ)
    (hgood : ∀ᶠ L : ℝ in atTop, ∀ a ∈ J L,
      shiftGoodInClass (primorial (smallRadiusCutoff L)) (b L) a)
    (hdata : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L : ℝ) ≤ Real.exp L ∧ (D L : ℝ) ≤ L^4 ∧
      (∀ a ∈ J L, a ≠ 0 ∧ |a| ≤ D L) ∧
      b L < primorial (smallRadiusCutoff L) ∧
      (J L).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀) :
    Tendsto (fun L : ℝ =>
      let P := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
        (fun n => n % primorial (smallRadiusCutoff L) = b L)
      (∑ n ∈ P, (fullSimplexDivisorWeight n M w χ L (J L))^2) / (P.card:ℝ) -
        ∑ j ∈ Finset.range (M+1), integerClassMain M j w χ (J L) L) atTop (𝓝 0) := by
  have hD : ∀ᶠ L : ℝ in atTop, (D L:ℝ) ≤ L^4 ∧ ∀ a ∈ J L, |a| ≤ D L := by
    filter_upwards [hdata] with L hd
    exact ⟨hd.2.2.2.1, fun a ha => (hd.2.2.2.2.1 a ha).2⟩
  have hpos := rounded_integer_block_fourth_radius_positive θ J D hD
  have hceil := paired_ceil_cutoff_le ρ σ hρ.le hgap
  have hbase : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ Real.exp (ρ*L) ≤ ⌈Real.exp (ρ*L)⌉₊ ∧
      (⌈Real.exp (ρ*L)⌉₊)*(⌈Real.exp (ρ*L)⌉₊) ≤ ⌈Real.exp (σ*L)⌉₊ ∧
      (∀ a ∈ J L, shiftGoodInClass (primorial (smallRadiusCutoff L)) (b L) a) ∧
      (∀ n ∈ (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
        (fun n => n % primorial (smallRadiusCutoff L) = b L), ∀ a ∈ J L, (n:ℤ)+a ≠ 0) := by
    filter_upwards [hdata,hpos,hceil,hgood] with L hd hp hc hg
    refine ⟨hd.1, Nat.le_ceil _, ?_, hg, ?_⟩
    · simpa only [pow_two] using hc
    · intro n hn a ha
      exact ne_of_gt (hp n (Finset.mem_filter.mp hn).1 a ha)
  exact integer_second_moment_of_uniform_bounds σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ
    M w χ ρ r C₀ hρ hr hC₀ hw hwc hχ hcut hvanish hgap.le J D
    (fun L => ⌈Real.exp (ρ*L)⌉₊) b hbase hdata

#print axioms integer_second_moment_of_class_geometry
end GoldbachEvenClasses
