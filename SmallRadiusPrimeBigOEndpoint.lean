module
public import SmallRadiusRoundedGeometryEndpoint
public import SmallRadiusFullMoment
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The rounded prime progression errors inherit all fixed-power savings
from the corresponding von Mangoldt discrepancies. -/
theorem rounded_full_prime_bigO_of_mangoldt_le_one
    (σ' σ₁ θ τ : ℝ) (hσ' : 0 < σ') (hσσ₁ : σ' < σ₁)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1) (hmargin : σ₁+1/2 < τ)
    (hMangoldt : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxMangoldtBlockError (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) q) /
          (roundedFullY θ L:ℝ)) * L^T) atTop (𝓝 0)) :
    ∀ T : ℕ, ∃ A : ℝ, ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxReducedProgressionError (roundedFullPrimes θ L) (roundedFullY θ L) q) ≤
        A * ((roundedFullY θ L:ℝ) / L^T) := by
  intro T
  refine ⟨1,?_⟩
  have hlim := rounded_full_block_prime_saving_le_one σ' σ₁ θ τ hσ' hσσ₁ hτ hτθ hθ hmargin T
    (by simpa only [roundedFullX,roundedFullY] using hMangoldt T)
  have he := hlim.eventually (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num))
  have htransfer := rounded_full_block_transfer_geometry_le_one σ' σ₁ θ τ hσ' hσσ₁ hτ hτθ hθ
  filter_upwards [he,htransfer,eventually_ge_atTop (1:ℝ)] with L he ht hL
  have hy : 0 < (roundedFullY θ L:ℝ) := by
    change 0 < ((⌊Real.exp (θ*L)⌋₊:ℕ):ℝ)
    exact (Real.exp_pos _).trans_le ht.2.2.2
  have hl : 0 < L := by linarith
  have hv : 0 < L^T := pow_pos hl _
  simp only [one_mul]
  apply (le_div_iff₀ hv).2
  have he' : ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
      maxReducedProgressionError (roundedFullPrimes θ L) (roundedFullY θ L) q) * L^T)/(roundedFullY θ L:ℝ) ≤ 1 := by
    convert he.le using 1 <;> simp only [roundedFullX,roundedFullY,roundedFullPrimes] <;> ring
  have hfinal := (div_le_iff₀ hy).mp he'
  simpa only [one_mul] using hfinal


#print axioms rounded_full_prime_bigO_of_mangoldt_le_one
end PrimeShifts
