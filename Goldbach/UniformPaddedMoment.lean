module
public import Goldbach.NaturalPaddedMoment
public import Goldbach.UniformSelection
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory Set PrimeShifts
open scoped ContDiff SchwartzMap Topology

/-- A natural-offset set and class representative eligible for the
manuscript's padded second moment at one scale. -/
def naturalPaddedEligible (C L : ℝ) (D : ℤ) (x : ℕ × Finset ℕ) : Prop :=
  x.1 < primorial (smallRadiusCutoff L) ∧
  (∀ s ∈ x.2, 0 < s ∧ (s:ℤ) ≤ D ∧
    IsUnit ((x.1:ZMod (primorial (smallRadiusCutoff L))) -
      (s:ZMod (primorial (smallRadiusCutoff L))))) ∧
  x.2.card = ⌈4*(C+1)/(((primorial (smallRadiusCutoff L):ℝ) /
    (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)⌉₊

/-- The normalized integer-block moment for natural padded offsets. -/
noncomputable def naturalPaddedMomentValue (θ : ℝ) (M : ℕ) (w χ : ℝ → ℝ)
    (L : ℝ) (b : ℕ) (S : Finset ℕ) : ℝ := by
  classical
  let P := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
    (fun n => n % primorial (smallRadiusCutoff L) = b)
  exact (∑ n ∈ P, (fullSimplexDivisorWeight n M w χ L (signedPadding S))^2) / (P.card:ℝ)

/-- One eventual error threshold holds for every eligible class and padded
set, provided at least one eligible choice exists eventually. -/
theorem natural_padded_second_moment_uniform (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M : ℕ) (w χ : ℝ → ℝ) (ρ r C : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC : 0 ≤ C)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hvanish : ∀ x, x < r → w x = 0)
    (hgap : ρ+ρ < σ) (D : ℝ → ℤ)
    (hD : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ D L ∧
      (D L:ℝ) ≤ Real.exp L ∧ (D L:ℝ) ≤ L^4)
    (hexists : ∀ᶠ L : ℝ in atTop, ∃ x, naturalPaddedEligible C L (D L) x) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ (b : ℕ) (S : Finset ℕ),
      naturalPaddedEligible C L (D L) (b,S) →
      |naturalPaddedMomentValue θ M w χ L b S -
        (∑ j ∈ Finset.range (M+1), ((4*(C+1))^j / (j.factorial:ℝ)) *
          (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
            (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ))| < ε := by
  classical
  intro ε hε
  let A : ℝ → (ℕ × Finset ℕ) → Prop := fun L x => naturalPaddedEligible C L (D L) x
  let target : ℝ := ∑ j ∈ Finset.range (M+1), ((4*(C+1))^j / (j.factorial:ℝ)) *
    (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
      (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ)
  let val : ℝ → (ℕ × Finset ℕ) → ℝ := fun L x =>
    naturalPaddedMomentValue θ M w χ L x.1 x.2
  let B : ℝ → (ℕ × Finset ℕ) → Prop := fun L x => |val L x - target| < ε
  let fallback : ℝ → (ℕ × Finset ℕ) := fun L =>
    if h : ∃ x, A L x then Classical.choose h else (0,∅)
  have hdefault : ∀ᶠ L : ℝ in atTop, A L (fallback L) := by
    filter_upwards [hexists] with L hx
    have hx' : ∃ x, A L x := hx
    simp only [fallback, dif_pos hx']
    exact Classical.choose_spec hx'
  have hselect : ∀ f : ℝ → (ℕ × Finset ℕ),
      (∀ᶠ L : ℝ in atTop, A L (f L)) → ∀ᶠ L : ℝ in atTop, B L (f L) := by
    intro f hf
    have hfD : ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 ≤ D L ∧
        (D L:ℝ) ≤ Real.exp L ∧ (D L:ℝ) ≤ L^4 ∧
        (f L).1 < primorial (smallRadiusCutoff L) := by
      filter_upwards [hD,hf] with L hd ha
      exact ⟨hd.1,hd.2.1,hd.2.2.1,hd.2.2.2,ha.1⟩
    have hfS : ∀ᶠ L : ℝ in atTop, ∀ s ∈ (f L).2,
      0 < s ∧ (s:ℤ) ≤ D L ∧ IsUnit (((f L).1:ZMod (primorial (smallRadiusCutoff L))) -
        (s:ZMod (primorial (smallRadiusCutoff L)))) := by
      filter_upwards [hf] with L ha
      exact ha.2.1
    have hfc : ∀ᶠ L : ℝ in atTop,
      (f L).2.card = ⌈4*(C+1)/(((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)⌉₊ := by
      filter_upwards [hf] with L ha
      exact ha.2.2
    have hlim := natural_padded_integer_second_moment_tendsto σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ
      M w χ ρ r C hρ hr hC hw hwc hχ hcut hvanish hgap (fun L => (f L).2) D
      (fun L => (f L).1) hfD hfS hfc
    have he := hlim.eventually (Metric.ball_mem_nhds _ hε)
    filter_upwards [he] with L hL
    simpa only [B,val,target,naturalPaddedMomentValue,Metric.mem_ball,Real.dist_eq] using hL
  have hu := eventually_uniform_of_eventually_eligible_selections atTop A B fallback hdefault hselect
  filter_upwards [hu] with L hL
  intro b S hBS
  exact hL (b,S) hBS

#print axioms natural_padded_second_moment_uniform
end GoldbachEvenClasses
