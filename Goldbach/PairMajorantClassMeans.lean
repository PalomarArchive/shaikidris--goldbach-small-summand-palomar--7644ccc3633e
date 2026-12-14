module
public import Goldbach.SingularSeries
@[expose] public section

/-!
# Fixed-class means for the Goldbach majorant argument

The class inputs are normalized by the real length of the prescribed block.
The finite reindexing keeps the primorial fixed while the base point tends to
infinity.
-/

namespace Goldbach

open Finset Filter
open scoped Topology

/-- On each fixed primorial residue class, the normalized mass converges to
the primorial approximation divided by its period. -/
def PrescribedBlockClassMeans (θ : ℝ) (v : ℝ → ℕ → ℝ) : Prop :=
  ∀ w : ℕ, 3 ≤ w → ∀ a ∈ range (primorial w),
    Tendsto (fun X : ℝ =>
      (1 / X ^ θ) * ∑ N ∈ (evenBlock X (X ^ θ)).filter (fun N => N % primorial w = a), v X N)
      atTop (𝓝 (primorialApprox w a / (primorial w : ℝ)))

private theorem primorialApprox_mod (w n : ℕ) :
    primorialApprox w n = primorialApprox w (n % primorial w) := by
  unfold primorialApprox
  change ((primorial w : ℝ) / ((Nat.totient (primorial w) : ℝ) ^ 2)) *
      (coprimePairResidueCount (primorial w) n : ℝ) = _
  rw [coprimePairResidueCount_mod _ _ (primorial_pos w)]
  rfl

/-- Periodic weights turn the fixed-class inputs into one weighted block mean. -/
theorem tendsto_weighted_mean_of_classMeans
    {θ : ℝ} {v : ℝ → ℕ → ℝ} (hclasses : PrescribedBlockClassMeans θ v)
    {w : ℕ} (hw : 3 ≤ w) (f : ℕ → ℝ) (hper : ∀ n, f n = f (n % primorial w)) :
    Tendsto (fun X : ℝ => (1 / X ^ θ) * ∑ N ∈ evenBlock X (X ^ θ), v X N * f N)
      atTop (𝓝 (∑ a ∈ range (primorial w), (primorialApprox w a / (primorial w : ℝ)) * f a)) := by
  have hlimit := tendsto_finsetSum (range (primorial w)) (fun a ha =>
    (hclasses w hw a ha).mul_const (f a))
  refine hlimit.congr fun X => ?_
  let B := evenBlock X (X ^ θ)
  have hres : ∀ n ∈ B, n % primorial w ∈ range (primorial w) :=
    fun n _ => mem_range.mpr (Nat.mod_lt n (primorial_pos w))
  rw [← sum_fiberwise_of_maps_to hres (fun n => v X n * f n), mul_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_assoc, sum_mul]
  congr 1
  apply sum_congr rfl
  intro n hn
  have hmod := (mem_filter.mp hn).2
  rw [hper n, hmod]

/-- The mixed mean against the actual primorial approximant tends to
`goldbachPartial w`, the finite Euler-product moment. -/
theorem tendsto_mixed_primorialApprox_of_classMeans
    {θ : ℝ} {v : ℝ → ℕ → ℝ} (hclasses : PrescribedBlockClassMeans θ v)
    {w : ℕ} (hw : 3 ≤ w) :
    Tendsto (fun X : ℝ =>
      (1 / X ^ θ) * ∑ N ∈ evenBlock X (X ^ θ), v X N * primorialApprox w N)
      atTop (𝓝 (goldbachPartial w)) := by
  have hlimit := tendsto_weighted_mean_of_classMeans hclasses hw (primorialApprox w)
    (primorialApprox_mod w)
  have hsum : (∑ a ∈ range (primorial w), (primorialApprox w a / (primorial w : ℝ)) *
      primorialApprox w a) = goldbachPartial w := calc
    _ = (1 / (primorial w : ℝ)) * ∑ a ∈ range (primorial w), (primorialApprox w a)^2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      ring
    _ = _ := by
      rw [← period_meanSq_primorialApprox hw]
      congr 1
      symm
      apply sum_subset (filter_subset _ _)
      intro a ha hnot
      have hodd : Odd a := Nat.not_even_iff_odd.mp (fun he => hnot (mem_filter.mpr ⟨ha, he⟩))
      simp [primorialApprox_eq_zero_of_odd hw hodd]
  rwa [hsum] at hlimit

/-- The fixed-class means and the full second moment of the weight yield the
square approximation to each fixed primorial profile. -/
theorem tendsto_blockL2Sq_sub_primorialApprox_of_classMeans
    {θ : ℝ} (hθ : 0 < θ) {U : ℝ → ℕ → ℝ} (hclasses : PrescribedBlockClassMeans θ U)
    (hsecond : Tendsto (fun X : ℝ => blockL2Sq X (X ^ θ) (U X)) atTop (𝓝 goldbachConst))
    {w : ℕ} (hw : 3 ≤ w) :
    Tendsto (fun X : ℝ => blockL2Sq X (X ^ θ) (fun N => U X N - primorialApprox w N))
      atTop (𝓝 (goldbachConst - goldbachPartial w)) := by
  have hmix := tendsto_mixed_primorialApprox_of_classMeans hclasses hw
  have hF := tendsto_blockL2Sq_primorialApprox hθ hw
  have h := (hsecond.sub (hmix.const_mul 2)).add hF
  rw [show goldbachConst - 2 * goldbachPartial w + goldbachPartial w =
    goldbachConst - goldbachPartial w by ring] at h
  refine h.congr fun X => ?_
  let B := evenBlock X (X ^ θ)
  let F := primorialApprox w
  have hsum : (∑ N ∈ B, (U X N - F N)^2) =
      (∑ N ∈ B, (U X N)^2) - 2 * (∑ N ∈ B, U X N * F N) + ∑ N ∈ B, (F N)^2 := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro N _
    ring
  unfold blockL2Sq
  rw [hsum]
  ring

end Goldbach
