module
public import DistributionSourceTransfer
@[expose] public section
namespace PrimeShifts
open Finset Filter ArithmeticFunction
open scoped Topology ArithmeticFunction.vonMangoldt

/-- The residue-class von Mangoldt discrepancy appearing in the source
maximal estimate, with integer points in (X,X+Y]. -/
noncomputable def sourceMangoldtKernel (X Y : ℝ) (q a : ℕ) : ℝ :=
  (∑ n ∈ (Finset.Ioc ⌊X⌋₊ ⌊X+Y⌋₊).filter (fun n => n % q = a), vonMangoldt n) -
    Y/q.totient

/-- A source-window bound for the explicit von Mangoldt residue error gives
both block-sum estimates. The source bound remains an explicit hypothesis. -/
theorem mangoldt_source_window_supplies_full_half
    (θ σ ψ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hσ : 0 < σ) (hgap : σ < ψ)
    (M : ℝ → ℕ → ℝ) (hM : ∀ L q, 0 ≤ M L q)
    (hwindow : ∀ L q a z h,
      a < q → a.Coprime q → (2*Real.exp L)/2 ≤ z → z ≤ 2*Real.exp L →
      0 ≤ h → h ≤ (2*Real.exp L)^θ → |sourceMangoldtKernel z h q a| ≤ M L q)
    (hsource : ∀ T : ℕ, ∃ B K : ℝ, 0 ≤ B ∧ 0 ≤ K ∧
      ∀ᶠ L : ℝ in atTop,
        (∑ q ∈ Finset.Icc 1 ⌊(2*Real.exp L)^ψ / (Real.log (2*Real.exp L))^B⌋₊,
          M L q) ≤ K*((2*Real.exp L)^θ/(Real.log (2*Real.exp L))^T)) :
    ∀ T : ℕ, ∃ Kfull Khalf : ℝ,
      ∀ᶠ L : ℝ in atTop,
        (∑ q ∈ (Finset.Icc 1 ⌈Real.exp (σ*L)⌉₊).filter Squarefree,
          reducedKernelMaximum sourceMangoldtKernel (Real.exp L) (Real.exp (θ*L)) q) ≤
          Kfull*(Real.exp (θ*L)/L^T) ∧
        (∑ q ∈ (Finset.Icc 1 ⌈Real.exp (σ*L)⌉₊).filter Squarefree,
          reducedKernelMaximum sourceMangoldtKernel (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) ≤
          Khalf*((Real.exp (θ*L)/2)/L^T) := by
  exact source_window_estimate_supplies_full_half θ σ ψ hθ hθ1 hσ hgap
    sourceMangoldtKernel M hM hwindow hsource

#print axioms mangoldt_source_window_supplies_full_half
end PrimeShifts
