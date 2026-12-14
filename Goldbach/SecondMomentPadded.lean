module
public import Goldbach.SecondMomentGeometry
public import Goldbach.PaddingBinomialLimit
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory Set PrimeShifts
open scoped ContDiff SchwartzMap Topology

/-- For a good class with the manuscript's ceiling-padded number of shifts,
the normalized integer second moment tends to its finite binomial main sum. -/
theorem padded_integer_second_moment_tendsto (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M : ℕ) (w χ : ℝ → ℝ) (ρ r C : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC : 0 ≤ C)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hvanish : ∀ x, x < r → w x = 0)
    (hgap : ρ+ρ < σ) (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (b : ℝ → ℕ)
    (hgood : ∀ᶠ L : ℝ in atTop, ∀ a ∈ J L,
      shiftGoodInClass (primorial (smallRadiusCutoff L)) (b L) a)
    (hrad : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L : ℝ) ≤ Real.exp L ∧ (D L : ℝ) ≤ L^4 ∧
      (∀ a ∈ J L, a ≠ 0 ∧ |a| ≤ D L) ∧ b L < primorial (smallRadiusCutoff L))
    (hcard : ∀ᶠ L : ℝ in atTop,
      (J L).card = ⌈4*(C+1)/(((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)⌉₊) :
    Tendsto (fun L : ℝ =>
      let P := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
        (fun n => n % primorial (smallRadiusCutoff L) = b L)
      (∑ n ∈ P, (fullSimplexDivisorWeight n M w χ L (J L))^2) / (P.card:ℝ))
      atTop (𝓝 (∑ j ∈ Finset.range (M+1),
        ((4*(C+1))^j / (j.factorial:ℝ)) *
          (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
            (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ))) := by
  let alpha : ℝ := 4*(C+1)
  have ha : 0 < alpha := by dsimp [alpha]; positivity
  let d : ℝ → ℝ := fun L => ((primorial (smallRadiusCutoff L):ℝ) /
    (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L
  have hd : Tendsto d atTop (𝓝 0) := manuscript_class_density_tendsto_zero
  have hdp : ∀ᶠ L : ℝ in atTop, 0 < d L := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    have hW : 0 < primorial (smallRadiusCutoff L) := primorial_pos _
    have hφ : 0 < (Nat.totient (primorial (smallRadiusCutoff L)):ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hW
    dsimp [d]
    positivity
  have hpad : Tendsto (fun L : ℝ => (⌈alpha/d L⌉₊:ℝ)*d L) atTop (𝓝 alpha) :=
    ceil_padding_density_tendsto alpha ha.le d hdp hd
  have hbound : ∀ᶠ L : ℝ in atTop, (J L).card * d L ≤ alpha+1 := by
    filter_upwards [hcard, hpad.eventually (Iio_mem_nhds (show alpha < alpha+1 by linarith))] with L hc hb
    change (J L).card * d L ≤ alpha+1
    have hc' : (J L).card = ⌈alpha/d L⌉₊ := by simpa [alpha,d] using hc
    rw [hc']
    exact hb.le
  have hdata : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L : ℝ) ≤ Real.exp L ∧ (D L : ℝ) ≤ L^4 ∧
      (∀ a ∈ J L, a ≠ 0 ∧ |a| ≤ D L) ∧ b L < primorial (smallRadiusCutoff L) ∧
      (J L).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ alpha+1 := by
    filter_upwards [hrad,hbound] with L hL hb
    exact ⟨hL.1,hL.2.1,hL.2.2.1,hL.2.2.2.1,hL.2.2.2.2.1,hL.2.2.2.2.2,hb⟩
  have hmoment := integer_second_moment_of_class_geometry σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ
    M w χ ρ r (alpha+1) hρ hr (by linarith) hw hwc hχ hcut hvanish hgap J D b hgood hdata
  have hmain : Tendsto (fun L : ℝ => ∑ j ∈ Finset.range (M+1), integerClassMain M j w χ (J L) L)
      atTop (𝓝 (∑ j ∈ Finset.range (M+1), (alpha^j / (j.factorial:ℝ)) *
        (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
          (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ))) := by
    apply tendsto_finsetSum
    intro j hj
    have hbin := ceil_padding_binomial_tendsto alpha ha d hdp hd j
    have hbin' : Tendsto (fun L : ℝ => (((J L).card.choose j:ℕ):ℝ) * (d L)^j)
        atTop (𝓝 (alpha^j / j.factorial)) := by
      apply hbin.congr'
      filter_upwards [hcard] with L hc
      have hc' : (J L).card = ⌈alpha/d L⌉₊ := by simpa [alpha,d] using hc
      rw [hc']
    simpa only [integerClassMain, d] using hbin'.mul_const
      (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
        (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ)
  have hh := hmoment.add hmain
  simpa only [sub_add_cancel,zero_add,alpha] using hh

#print axioms padded_integer_second_moment_tendsto
end GoldbachEvenClasses
