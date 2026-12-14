module
public import SmallRadiusRoundedGeometry
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The logarithmic and source-prime hypotheses of the conditioned moment
hold for the rounded full block and its actual prime set. -/
theorem rounded_full_block_moment_geometry (σ θ : ℝ)
    (hσ : 0 < σ) (hσθ : σ < θ) (hθ : θ < 1) :
    ∀ᶠ L : ℝ in atTop,
      let X : ℕ := ⌈Real.exp L⌉₊
      let Y : ℕ := ⌊Real.exp (θ*L)⌋₊
      let P := primesInBlock (X:ℝ) (Y:ℝ)
      2 ≤ (⌈Real.exp (σ*L)⌉₊) ∧ 1 ≤ Real.log ((⌈Real.exp (σ*L)⌉₊)) ∧ 1 ≤ 2*L ∧
      Real.log ((⌈Real.exp (σ*L)⌉₊)) ≤ 2*L ∧ Real.log (X+Y) ≤ 2*L ∧
      (⌈Real.exp (σ*L)⌉₊) ≤ Y ∧
      (∀ p ∈ P, p.Prime ∧ X ≤ p ∧ p ≤ X+Y) := by
  have hθ0 : 0 < θ := by linarith
  have hθ1 : θ ≤ 1 := hθ.le
  have hσ2 : σ < 2 := by linarith
  filter_upwards [rounded_exponential_source_conditions θ hθ0 hθ1,
    exponential_cutoff_below_interval σ θ hσ hσθ,
    exponential_cutoff_log_conditions σ hσ hσ2,
    eventually_ge_atTop (2:ℝ)] with L hs hlevel hcut hL
  dsimp only at *
  obtain ⟨hX,hYX,hlog,hYlo⟩ := hs
  obtain ⟨hK,hKlog,hL1,hKupper⟩ := hcut
  have hKy := hlevel (⌊Real.exp (θ*L)⌋₊) hYlo
  have hXreal : (2:ℝ) ≤ (⌈Real.exp L⌉₊:ℕ) := by exact_mod_cast hX
  have hYreal : ((⌊Real.exp (θ*L)⌋₊:ℕ):ℝ) ≤ (⌈Real.exp L⌉₊:ℕ) := by exact_mod_cast hYX
  have htop : Real.log (((⌈Real.exp L⌉₊:ℕ):ℝ)+((⌊Real.exp (θ*L)⌋₊:ℕ):ℝ)) ≤ 2*L := by
    have hh := Real.log_le_log (show (0:ℝ) < (⌈Real.exp L⌉₊:ℕ) + (⌊Real.exp (θ*L)⌋₊:ℕ) by positivity)
      (show ((⌈Real.exp L⌉₊:ℕ):ℝ)+((⌊Real.exp (θ*L)⌋₊:ℕ):ℝ) ≤ 2*((⌈Real.exp L⌉₊:ℕ):ℝ) by linarith)
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : (((⌈Real.exp L⌉₊:ℕ):ℝ)) ≠ 0)] at hh
    have hlog2 : Real.log (2:ℝ) ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num); linarith
    linarith
  refine ⟨hK,hKlog,hL1,hKupper,?_,hKy,?_⟩
  · simpa only [Nat.cast_add] using htop
  · intro p hp
    have hp' : p ∈ (Finset.Ioc (⌈Real.exp L⌉₊) (⌈Real.exp L⌉₊+⌊Real.exp (θ*L)⌋₊)).filter Nat.Prime := by
      simpa [primesInBlock, ← Nat.cast_add] using hp
    exact source_interval_primes _ _ p hp'

#print axioms rounded_full_block_moment_geometry
end PrimeShifts
