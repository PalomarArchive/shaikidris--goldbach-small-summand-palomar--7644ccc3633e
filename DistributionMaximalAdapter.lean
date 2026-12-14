module
public import DistributionScaledCutoff
public import DistributionSourceNormalization
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- A source-scale maximal sum with logarithmic loss supplies both target
sum bounds when it dominates each block discrepancy termwise. -/
theorem maximal_source_supplies_full_half
    (θ σ ψ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hσ : 0 < σ) (hgap : σ < ψ)
    (full half source : ℝ → ℕ → ℝ)
    (hdom : ∀ᶠ L : ℝ in atTop, ∀ q,
      0 ≤ source L q ∧ full L q ≤ source L q ∧ half L q ≤ source L q)
    (hsource : ∀ T : ℕ, ∃ B K : ℝ, 0 ≤ B ∧ 0 ≤ K ∧
      ∀ᶠ L : ℝ in atTop,
        (∑ q ∈ Finset.Icc 1 ⌊(2*Real.exp L)^ψ / (Real.log (2*Real.exp L))^B⌋₊,
          source L q) ≤ K*((2*Real.exp L)^θ/(Real.log (2*Real.exp L))^T)) :
    ∀ T : ℕ, ∃ Kfull Khalf : ℝ,
      ∀ᶠ L : ℝ in atTop,
        (∑ q ∈ (Finset.Icc 1 ⌈Real.exp (σ*L)⌉₊).filter Squarefree, full L q) ≤
          Kfull*(Real.exp (θ*L)/L^T) ∧
        (∑ q ∈ (Finset.Icc 1 ⌈Real.exp (σ*L)⌉₊).filter Squarefree, half L q) ≤
          Khalf*((Real.exp (θ*L)/2)/L^T) := by
  intro T
  obtain ⟨B,K,hB,hK,hbound⟩ := hsource T
  refine ⟨2*K,4*K,?_⟩
  filter_upwards [hdom,hbound,target_cutoff_le_scaled_source σ ψ B hσ hgap hB,
    source_normalization_full_half θ K T hθ hθ1 hK] with L hdomL hboundL hcut hnorm
  let A := (Finset.Icc 1 ⌈Real.exp (σ*L)⌉₊).filter Squarefree
  let S := Finset.Icc 1 ⌊(2*Real.exp L)^ψ / (Real.log (2*Real.exp L))^B⌋₊
  have hsub : A ⊆ S := by
    intro q hq
    obtain ⟨hq,_⟩ := Finset.mem_filter.mp hq
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hq
    exact Finset.mem_Icc.mpr ⟨hlo,hhi.trans hcut⟩
  have hsum : (∑ q ∈ A, source L q) ≤ ∑ q ∈ S, source L q :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => (hdomL q).1)
  constructor
  · exact (Finset.sum_le_sum (fun q _ => (hdomL q).2.1)).trans (hsum.trans (hboundL.trans hnorm.1))
  · exact (Finset.sum_le_sum (fun q _ => (hdomL q).2.2)).trans (hsum.trans (hboundL.trans hnorm.2))

#print axioms maximal_source_supplies_full_half
end PrimeShifts
