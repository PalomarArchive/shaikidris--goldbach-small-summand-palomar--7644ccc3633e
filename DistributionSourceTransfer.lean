module
public import DistributionReducedMaximum
public import DistributionMaximalAdapter
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- A source-window maximal estimate supplies both full- and half-block
reduced-residue discrepancy estimates, including cutoff and normalization. -/
theorem source_window_estimate_supplies_full_half
    (θ σ ψ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hσ : 0 < σ) (hgap : σ < ψ)
    (E : ℝ → ℝ → ℕ → ℕ → ℝ) (M : ℝ → ℕ → ℝ)
    (hM : ∀ L q, 0 ≤ M L q)
    (hwindow : ∀ L q a z h,
      a < q → a.Coprime q → (2*Real.exp L)/2 ≤ z → z ≤ 2*Real.exp L →
      0 ≤ h → h ≤ (2*Real.exp L)^θ → |E z h q a| ≤ M L q)
    (hsource : ∀ T : ℕ, ∃ B K : ℝ, 0 ≤ B ∧ 0 ≤ K ∧
      ∀ᶠ L : ℝ in atTop,
        (∑ q ∈ Finset.Icc 1 ⌊(2*Real.exp L)^ψ / (Real.log (2*Real.exp L))^B⌋₊,
          M L q) ≤ K*((2*Real.exp L)^θ/(Real.log (2*Real.exp L))^T)) :
    ∀ T : ℕ, ∃ Kfull Khalf : ℝ,
      ∀ᶠ L : ℝ in atTop,
        (∑ q ∈ (Finset.Icc 1 ⌈Real.exp (σ*L)⌉₊).filter Squarefree,
          reducedKernelMaximum E (Real.exp L) (Real.exp (θ*L)) q) ≤
          Kfull*(Real.exp (θ*L)/L^T) ∧
        (∑ q ∈ (Finset.Icc 1 ⌈Real.exp (σ*L)⌉₊).filter Squarefree,
          reducedKernelMaximum E (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) ≤
          Khalf*((Real.exp (θ*L)/2)/L^T) := by
  exact maximal_source_supplies_full_half θ σ ψ hθ hθ1 hσ hgap
    (fun L q => reducedKernelMaximum E (Real.exp L) (Real.exp (θ*L)) q)
    (fun L q => reducedKernelMaximum E (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q)
    M (source_window_dominates_full_half θ hθ hθ1 E M hM hwindow) hsource

#print axioms source_window_estimate_supplies_full_half
end PrimeShifts
