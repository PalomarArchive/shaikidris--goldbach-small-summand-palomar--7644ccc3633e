module
public import DistributionBlockGeometry
@[expose] public section
namespace PrimeShifts
open Filter
open scoped Topology

/-- The common source normalization is controlled by the full- and
half-block normalizations, with fixed factors two and four. -/
theorem source_normalization_full_half (θ K : ℝ) (T : ℕ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop,
      let X := Real.exp L
      let Y := Real.exp (θ*L)
      let S := 2*X
      let H := S^θ
      K*(H/(Real.log S)^T) ≤ (2*K)*(Y/L^T) ∧
      K*(H/(Real.log S)^T) ≤ (4*K)*((Y/2)/L^T) := by
  filter_upwards [full_half_source_geometry θ hθ hθ1,eventually_ge_atTop (1:ℝ)] with L hgeom hL
  let X := Real.exp L
  let Y := Real.exp (θ*L)
  let S := 2*X
  let H := S^θ
  have hHnon : 0 ≤ H := (Real.rpow_pos_of_pos (by dsimp [S,X]; positivity) θ).le
  have hHhi : H ≤ 2*Y := hgeom.2.2.2.2.2.2.2.1
  have hlog : L ≤ Real.log S := hgeom.2.2.2.2.2.2.2.2.1
  have hpow : L^T ≤ (Real.log S)^T := by gcongr
  have hp : 0 < L^T := pow_pos (by linarith) _
  have hdiv : H/(Real.log S)^T ≤ (2*Y)/L^T := by
    calc
      _ ≤ H/L^T := div_le_div_of_nonneg_left hHnon hp hpow
      _ ≤ (2*Y)/L^T := div_le_div_of_nonneg_right hHhi hp.le
  have hmul := mul_le_mul_of_nonneg_left hdiv hK
  have hfull : K*(H/(Real.log S)^T) ≤ (2*K)*(Y/L^T) := by
    convert hmul using 1 <;> ring
  constructor
  · exact hfull
  · convert hfull using 1 <;> ring

#print axioms source_normalization_full_half
end PrimeShifts
