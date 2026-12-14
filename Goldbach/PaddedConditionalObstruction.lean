module
public import Goldbach.PaddedHitAsymptotic
public import Goldbach.ZeroHitTransfer
public import Goldbach.PaddedFourthBound
public import Goldbach.ManuscriptUniformMoment
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory Set PrimeShifts
open scoped Topology SchwartzMap ContDiff

/-- A strict gap between the fixed test's limiting second moment and
prime-hit upper coefficient yields a uniform positive zero-hit fraction. -/
theorem padded_zero_hit_obstruction_of_test_gap (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M : ℕ) (w χ G : ℝ → ℝ) (ρ r C : ℝ)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hr : 0 < r) (hC : 0 ≤ C)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hG0 : G 0 = 1)
    (hGs : ∀ x, ρ ≤ x → G x = 0) (hgap : (ρ+ρ)+(ρ+ρ) < σ)
    (htest :
      (∑ j ∈ Finset.range (M+1), (j+1:ℝ) *
        ((4*(C+1))^(j+1) / ((j+1).factorial:ℝ)) * markedSquareCoefficient M j w χ G) <
      (∑ j ∈ Finset.range (M+1), ((4*(C+1))^j / (j.factorial:ℝ)) *
        (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
          (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop, ∀ (b : ℕ) (S : Finset ℕ),
      naturalPaddedEligible C L (⌊L^4⌋₊:ℤ) (b,S) →
      let J := signedPadding S
      let P := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
        (fun n => n % primorial (smallRadiusCutoff L) = b)
      δ ≤ ((P.filter (fun n : ℕ => (J.filter (fun a => (((n:ℤ)+a).toNat).Prime)).card = 0)).card:ℝ)/(P.card:ℝ) := by
  classical
  let A : ℝ := ∑ j ∈ Finset.range (M+1), ((4*(C+1))^j / (j.factorial:ℝ)) *
    (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
      (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ)
  let B : ℝ := ∑ j ∈ Finset.range (M+1), (j+1:ℝ) *
    ((4*(C+1))^(j+1) / ((j+1).factorial:ℝ)) * markedSquareCoefficient M j w χ G
  have hAB : B < A := htest
  let gap : ℝ := (A-B)/2
  let ε : ℝ := (A-B)/4
  have hgap0 : 0 < gap := by dsimp [gap]; linarith
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hgap2 : A-ε-(B+ε) = gap := by dsimp [gap,ε]; ring
  have h2 := manuscript_padded_second_moment_uniform σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ
    M w χ ρ r C hρ hr hC hw hwc hχ hcut hvanish (by linarith : ρ+ρ < σ) ε hε
  have hh := padded_hit_moment_uniform_limiting_upper σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ
    M w χ G ρ r C hρ hρ1 hr hC hw hwc hχ hcut hvanish hG hGc hG0 hGs hgap ε hε
  obtain ⟨H,hH,h4⟩ := manuscript_padded_fourth_moment_uniform σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ
    M w χ ρ C hρ hC hw hwc hχ hcut hgap
  refine ⟨gap^2/(H+1),by positivity,?_⟩
  filter_upwards [h2,hh,h4] with L h2L hhL h4L
  intro b S helig
  have hsecond := h2L b S helig
  have hhit := hhL b S helig
  have hfourth := h4L b S helig
  dsimp only at hhit ⊢
  let J := signedPadding S
  let P := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
    (fun n => n % primorial (smallRadiusCutoff L) = b)
  let z : ℕ → ℝ := fun n => fullSimplexDivisorWeight n M w χ L J
  let hits : ℕ → ℕ := fun n => (J.filter (fun a => (((n:ℤ)+a).toNat).Prime)).card
  have hmass : gap ≤ (∑ n ∈ P, (z n)^2)/(P.card:ℝ) -
      (∑ n ∈ P, (hits n:ℝ)*(z n)^2)/(P.card:ℝ) := by
    have hlower := (abs_lt.mp hsecond).1
    dsimp [naturalPaddedMomentValue,A] at hlower
    dsimp [A,B] at hgap2
    dsimp [P,J,z,hits]
    linarith [hgap2]
  have hf : (∑ n ∈ P, (z n)^4)/(P.card:ℝ) ≤ H+1 := by
    have hh4 := (abs_le.mp hfourth).2
    dsimp [naturalPaddedFourthMomentValue,P,J,z] at hh4 ⊢
    linarith
  have hres := integer_zero_hit_fraction_of_moments P z hits gap (H+1) hgap0.le (by linarith) hmass hf
  simpa only [P,J,hits] using hres

#print axioms padded_zero_hit_obstruction_of_test_gap
end GoldbachEvenClasses
