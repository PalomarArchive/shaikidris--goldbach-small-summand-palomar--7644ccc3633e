module
public import DistributionBlockGeometry
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- Reduced-residue maximum for an arbitrary real block-error kernel. -/
noncomputable def reducedKernelMaximum (E : ℝ → ℝ → ℕ → ℕ → ℝ)
    (X Y : ℝ) (q : ℕ) : ℝ := by
  classical
  exact (insert 0 (range q)).sup' (by simp) fun a =>
    if a < q ∧ a.Coprime q then |E X Y q a| else 0

/-- A source maximal bound valid on its complete starting-position and
length window dominates the reduced-residue maximum on either target block. -/
theorem source_window_dominates_full_half (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (E : ℝ → ℝ → ℕ → ℕ → ℝ) (M : ℝ → ℕ → ℝ)
    (hM : ∀ L q, 0 ≤ M L q)
    (hwindow : ∀ L q a z h,
      a < q → a.Coprime q → (2*Real.exp L)/2 ≤ z → z ≤ 2*Real.exp L →
      0 ≤ h → h ≤ (2*Real.exp L)^θ → |E z h q a| ≤ M L q) :
    ∀ᶠ L : ℝ in atTop, ∀ q,
      0 ≤ M L q ∧
      reducedKernelMaximum E (Real.exp L) (Real.exp (θ*L)) q ≤ M L q ∧
      reducedKernelMaximum E (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q ≤ M L q := by
  classical
  filter_upwards [full_half_source_geometry θ hθ hθ1] with L hgeom
  intro q
  have hfull : reducedKernelMaximum E (Real.exp L) (Real.exp (θ*L)) q ≤ M L q := by
    unfold reducedKernelMaximum
    apply Finset.sup'_le
    intro a ha
    split_ifs with hgood
    · exact hwindow L q a _ _ hgood.1 hgood.2 hgeom.1 hgeom.2.1
        (Real.exp_pos _).le hgeom.2.2.2.2.2.2.1
    · exact hM L q
  have hhalf : reducedKernelMaximum E (Real.exp L+Real.exp (θ*L)/2)
      (Real.exp (θ*L)/2) q ≤ M L q := by
    unfold reducedKernelMaximum
    apply Finset.sup'_le
    intro a ha
    split_ifs with hgood
    · exact hwindow L q a _ _ hgood.1 hgood.2 hgeom.2.2.1 hgeom.2.2.2.1
        (by positivity) (hgeom.2.2.2.2.2.1.trans hgeom.2.2.2.2.2.2.1)
    · exact hM L q
  exact ⟨hM L q,hfull,hhalf⟩

#print axioms source_window_dominates_full_half
end PrimeShifts
