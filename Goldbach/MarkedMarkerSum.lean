module
public import Goldbach.MarkedBlockBounds
public import Goldbach.MarkedShiftAdmissible
public import Goldbach.MarkerErrorSum
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory Set PrimeShifts
open scoped ContDiff SchwartzMap Topology

/-- Both marked block errors sum uniformly over every marker in a bounded
total-density set, retaining the marker-density saving. -/
theorem integer_marked_blocks_sum_over_markers (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M j k : ℕ) (w χ G : ℝ → ℝ) (ρ r C₀ : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (hbudget : (ρ+ρ)+(ρ+ρ) ≤ σ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (J : Finset ℤ) (D : ℤ) (b : ℕ),
      0 < L → b < primorial (smallRadiusCutoff L) → 1 ≤ D → (D:ℝ) ≤ Real.exp L → (D:ℝ) ≤ L^4 →
      (∀ x ∈ J, x ≠ 0 ∧ |x| ≤ D) →
      let W := primorial (smallRadiusCutoff L)
      let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
      (J.card:ℝ)*d ≤ C₀ →
      |∑ a ∈ J, integerMarkedOffBlock M j k w χ G (J.erase a) σ θ L b a| ≤
        C₀*ε*(∑ t ∈ Finset.range (j+k+1), (4*C₀)^t) ∧
      |∑ a ∈ J, (integerMarkedDiagBlock M j w χ G (J.erase a) σ θ L b a -
        (((J.erase a).card.choose j:ℕ):ℝ) * d^(j+1) * markedSquareCoefficient M j w χ G)| ≤
        C₀*ε*C₀^j := by
  classical
  have hblocks := integer_marked_block_bounds σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ
    M j k w χ G ρ r hρ hr hw hwc hχ hcut hvanish hG hGc hGs hbudget
  intro ε hε
  filter_upwards [hblocks ε hε] with L hL
  intro J D b hLpos hb hD hDexp hDfour hshift
  dsimp only
  intro hcount
  let d : ℝ := ((primorial (smallRadiusCutoff L):ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L
  let C : ℝ := ∑ t ∈ Finset.range (j+k+1), (4*C₀)^t
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbnd (a : ℤ) (ha : a ∈ J) := hL a (J.erase a) D b (Finset.notMem_erase _ _)
    hb hD hDexp hDfour
    (fun S T hs ht hS hT => marked_appended_subset_shifts_bounded J a D j k ha hshift S T hs ht hS hT)
    (fun S hs hS => marked_appended_subset_shifts_bounded J a D j j ha hshift S S hs hs hS hS)
  have herase (a : ℤ) : (((J.erase a).card:ℕ):ℝ)*d ≤ C₀ := by
    have hcard : (((J.erase a).card:ℕ):ℝ) ≤ (J.card:ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.erase_subset a J)
    exact le_trans (mul_le_mul_of_nonneg_right hcard hd) hcount
  have hoff (a : ℤ) (ha : a ∈ J) :
      |integerMarkedOffBlock M j k w χ G (J.erase a) σ θ L b a| ≤ d*ε*C := by
    have hh := (hbnd a ha).1
    have hbase : 4*((J.erase a).card:ℝ)*d ≤ 4*C₀ := by nlinarith [herase a]
    have hbase0 : 0 ≤ 4*((J.erase a).card:ℝ)*d := by positivity
    have hgeom : (∑ t ∈ Finset.range (j+k+1), (4*((J.erase a).card:ℝ)*d)^t) ≤ C := by
      dsimp [C]
      exact Finset.sum_le_sum (fun t ht => pow_le_pow_left₀ hbase0 hbase t)
    exact le_trans hh (mul_le_mul_of_nonneg_left hgeom (mul_nonneg hd hε.le))
  have hdiag (a : ℤ) (ha : a ∈ J) :
      |integerMarkedDiagBlock M j w χ G (J.erase a) σ θ L b a -
        (((J.erase a).card.choose j:ℕ):ℝ)*d^(j+1)*markedSquareCoefficient M j w χ G| ≤ d*ε*C₀^j := by
    have hh := (hbnd a ha).2
    have hc : (((J.erase a).card.choose j:ℕ):ℝ) ≤ ((J.erase a).card:ℝ)^j := by
      exact_mod_cast Nat.choose_le_pow (J.erase a).card j
    have hp : (((J.erase a).card.choose j:ℕ):ℝ)*d^j ≤ C₀^j := by
      calc
        _ ≤ ((J.erase a).card:ℝ)^j*d^j := mul_le_mul_of_nonneg_right hc (pow_nonneg hd _)
        _ = (((J.erase a).card:ℝ)*d)^j := by rw [mul_pow]
        _ ≤ C₀^j := pow_le_pow_left₀ (mul_nonneg (by positivity) hd) (herase a) j
    have herr : (((J.erase a).card.choose j:ℕ):ℝ)*d^(j+1)*ε ≤ d*ε*C₀^j := by
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left hp (mul_nonneg hd hε.le)]
    exact le_trans hh herr
  constructor
  · exact marker_error_sum_bound J _ d ε C C₀ hd hε.le hC hcount hoff
  · exact marker_error_sum_bound J _ d ε (C₀^j) C₀ hd hε.le (by positivity) hcount hdiag

#print axioms integer_marked_blocks_sum_over_markers
end GoldbachEvenClasses
