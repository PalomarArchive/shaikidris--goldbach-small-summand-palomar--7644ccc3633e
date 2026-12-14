module
public import Goldbach.PaddedMarkedMoment
public import Goldbach.UniformSelection
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory PrimeShifts
open scoped Topology SchwartzMap ContDiff

/-- The normalized marked-moment error for one padded set and class. -/
noncomputable def paddedMarkedError (θ ρ : ℝ) (M : ℕ) (w χ G : ℝ → ℝ)
    (L : ℝ) (b : ℕ) (S : Finset ℕ) : ℝ := by
  classical
  let J := signedPadding S
  let P := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
    (fun n => n % primorial (smallRadiusCutoff L) = b)
  let d : ℝ := ((primorial (smallRadiusCutoff L):ℝ)/
    (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L
  exact (∑ a ∈ J, (∑ n ∈ P, (fullPrimeMarker (((n:ℤ)+a).toNat) L G)^2 *
        (simplexDeletedWeight ⌈Real.exp (ρ*L)⌉₊ n M w χ L J a)^2) / (P.card:ℝ)) -
      ∑ j ∈ Finset.range (M+1), (j+1:ℝ) * ((J.card.choose (j+1):ℕ):ℝ) *
        d^(j+1) * markedSquareCoefficient M j w χ G

/-- One eventual threshold controls the marked-moment error across every
eligible padded set and residue class. -/
theorem padded_marked_moment_uniform (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M : ℕ) (w χ G : ℝ → ℝ) (ρ r C : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC : 0 ≤ C)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (hgap : (ρ+ρ)+(ρ+ρ) < σ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ (b : ℕ) (S : Finset ℕ),
      naturalPaddedEligible C L (⌊L^4⌋₊:ℤ) (b,S) →
      |paddedMarkedError θ ρ M w χ G L b S| < ε := by
  classical
  intro ε hε
  let A : ℝ → (ℕ × Finset ℕ) → Prop := fun L x => naturalPaddedEligible C L (⌊L^4⌋₊:ℤ) x
  let B : ℝ → (ℕ × Finset ℕ) → Prop := fun L x => |paddedMarkedError θ ρ M w χ G L x.1 x.2| < ε
  let fallback : ℝ → (ℕ × Finset ℕ) := fun L =>
    if h : ∃ x, A L x then Classical.choose h else (0,∅)
  have hdefault : ∀ᶠ L : ℝ in atTop, A L (fallback L) := by
    filter_upwards [natural_padded_eligible_exists C hC] with L hx
    have hx' : ∃ x, A L x := hx
    simp only [fallback, dif_pos hx']
    exact Classical.choose_spec hx'
  have hselect : ∀ f : ℝ → (ℕ × Finset ℕ),
      (∀ᶠ L : ℝ in atTop, A L (f L)) → ∀ᶠ L : ℝ in atTop, B L (f L) := by
    intro f hf
    have hlim := padded_marked_moment_tendsto σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ
      M w χ G ρ r C hρ hr hC hw hwc hχ hcut hvanish hG hGc hGs hgap
      (fun L => (f L).1) (fun L => (f L).2) hf
    have he := hlim.eventually (Metric.ball_mem_nhds _ hε)
    filter_upwards [he] with L hL
    simpa only [B,paddedMarkedError,Metric.mem_ball,Real.dist_eq,sub_zero] using hL
  have hu := eventually_uniform_of_eventually_eligible_selections atTop A B fallback hdefault hselect
  filter_upwards [hu] with L hL
  intro b S hBS
  exact hL (b,S) hBS

#print axioms padded_marked_moment_uniform
end GoldbachEvenClasses
