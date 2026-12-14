module
public import Goldbach.PaddedTargetCutoff
public import Goldbach.IntegerMarkerMajorant
public import Goldbach.PaddedFourthBound
public import MomentWeightedMarker
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter PrimeShifts
open scoped Topology

/-- The prime-hit square on any eligible padded class is bounded by its
actual total marked moment at the manuscript cutoff. -/
theorem padded_hit_moment_le_marked_uniform (θ ρ C : ℝ)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (M : ℕ) (w χ G : ℝ → ℝ)
    (hχ : ∀ x, ρ ≤ |x| → χ x = 0)
    (hG0 : G 0 = 1) (hGs : ∀ x, ρ ≤ x → G x = 0) :
    ∀ᶠ L : ℝ in atTop, ∀ (b : ℕ) (S : Finset ℕ),
      naturalPaddedEligible C L (⌊L^4⌋₊:ℤ) (b,S) →
      let J := signedPadding S
      let P := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
        (fun n => n % primorial (smallRadiusCutoff L) = b)
      (∑ n ∈ P, (((J.filter (fun a => (((n:ℤ)+a).toNat).Prime)).card:ℕ):ℝ) *
        (fullSimplexDivisorWeight n M w χ L J)^2) / (P.card:ℝ) ≤
      ∑ a ∈ J, (∑ n ∈ P, (fullPrimeMarker (((n:ℤ)+a).toNat) L G)^2 *
        (simplexDeletedWeight ⌈Real.exp (ρ*L)⌉₊ n M w χ L J a)^2) / (P.card:ℝ) := by
  classical
  filter_upwards [padded_targets_above_marker_cutoff ρ θ hρ hρ1,
    fourth_floor_radius_admissible] with L htargets hL
  intro b S helig
  dsimp only
  have hs := signedPadding_good_and_bounded (primorial (smallRadiusCutoff L)) b S
    (⌊L^4⌋₊:ℤ) helig.2.1
  have hN : 1 ≤ ⌈Real.exp (ρ*L)⌉₊ := by
    have he := Nat.le_ceil (Real.exp (ρ*L))
    have hp := Real.exp_pos (ρ*L)
    by_contra hn
    have hz : ⌈Real.exp (ρ*L)⌉₊ = 0 := by omega
    simp only [hz,Nat.cast_zero] at he
    linarith
  apply integer_hit_moment_le_marked_moments
    (N := ⌈Real.exp (ρ*L)⌉₊) (M := M) _ (signedPadding S)
    (fun n a => ((n:ℤ)+a).toNat) w χ L ρ G hN hL.1 (Nat.le_ceil _) hχ hG0
    (marker_support_from_simplex ⌈Real.exp (ρ*L)⌉₊ L ρ G hL.1 (Nat.le_ceil _) hGs)
  · intro n hn a ha
    exact (htargets n (Finset.mem_filter.mp hn).1 a (hs.2 a ha).2).1
  · intro n hn a ha
    exact (htargets n (Finset.mem_filter.mp hn).1 a (hs.2 a ha).2).2

#print axioms padded_hit_moment_le_marked_uniform
end GoldbachEvenClasses
