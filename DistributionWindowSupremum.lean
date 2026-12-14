module
public import DistributionSourceTransfer
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- Absolute reduced-residue errors on the source window, with zero added
so the set is nonempty even for a modulus with no reduced residues. -/
def sourceWindowValues (E : ℝ → ℝ → ℕ → ℕ → ℝ)
    (T H : ℝ) (q : ℕ) : Set ℝ :=
  {r | r = 0 ∨ ∃ a z h, a < q ∧ a.Coprime q ∧ T/2 ≤ z ∧ z ≤ T ∧
    0 ≤ h ∧ h ≤ H ∧ r = |E z h q a|}

noncomputable def sourceWindowMaximum (E : ℝ → ℝ → ℕ → ℕ → ℝ)
    (T H : ℝ) (q : ℕ) : ℝ := sSup (sourceWindowValues E T H q)

theorem source_window_maximum_nonneg (E : ℝ → ℝ → ℕ → ℕ → ℝ)
    (T H : ℝ) (q : ℕ) (hb : BddAbove (sourceWindowValues E T H q)) :
    0 ≤ sourceWindowMaximum E T H q := by
  apply le_csSup hb
  exact Or.inl rfl

theorem source_window_error_le_maximum (E : ℝ → ℝ → ℕ → ℕ → ℝ)
    (T H : ℝ) (q a : ℕ) (z h : ℝ)
    (hb : BddAbove (sourceWindowValues E T H q))
    (ha : a < q) (hc : a.Coprime q) (hzlo : T/2 ≤ z) (hzhi : z ≤ T)
    (hhlo : 0 ≤ h) (hhhi : h ≤ H) :
    |E z h q a| ≤ sourceWindowMaximum E T H q := by
  apply le_csSup hb
  exact Or.inr ⟨a,z,h,ha,hc,hzlo,hzhi,hhlo,hhhi,rfl⟩

/-- An estimate for the defined source-window supremum supplies both target
block estimates. Boundedness and the source estimate are explicit inputs. -/
theorem source_supremum_estimate_supplies_full_half
    (θ σ ψ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hσ : 0 < σ) (hgap : σ < ψ)
    (E : ℝ → ℝ → ℕ → ℕ → ℝ)
    (hbounded : ∀ L q, BddAbove (sourceWindowValues E (2*Real.exp L) ((2*Real.exp L)^θ) q))
    (hsource : ∀ T : ℕ, ∃ B K : ℝ, 0 ≤ B ∧ 0 ≤ K ∧
      ∀ᶠ L : ℝ in atTop,
        (∑ q ∈ Finset.Icc 1 ⌊(2*Real.exp L)^ψ / (Real.log (2*Real.exp L))^B⌋₊,
          sourceWindowMaximum E (2*Real.exp L) ((2*Real.exp L)^θ) q) ≤
          K*((2*Real.exp L)^θ/(Real.log (2*Real.exp L))^T)) :
    ∀ T : ℕ, ∃ Kfull Khalf : ℝ,
      ∀ᶠ L : ℝ in atTop,
        (∑ q ∈ (Finset.Icc 1 ⌈Real.exp (σ*L)⌉₊).filter Squarefree,
          reducedKernelMaximum E (Real.exp L) (Real.exp (θ*L)) q) ≤
          Kfull*(Real.exp (θ*L)/L^T) ∧
        (∑ q ∈ (Finset.Icc 1 ⌈Real.exp (σ*L)⌉₊).filter Squarefree,
          reducedKernelMaximum E (Real.exp L+Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) ≤
          Khalf*((Real.exp (θ*L)/2)/L^T) := by
  apply source_window_estimate_supplies_full_half θ σ ψ hθ hθ1 hσ hgap E
    (fun L q => sourceWindowMaximum E (2*Real.exp L) ((2*Real.exp L)^θ) q)
  · intro L q
    exact source_window_maximum_nonneg E _ _ _ (hbounded L q)
  · intro L q a z h ha hc hzlo hzhi hhlo hhhi
    exact source_window_error_le_maximum E _ _ q a z h (hbounded L q) ha hc hzlo hzhi hhlo hhhi
  · exact hsource

#print axioms source_window_maximum_nonneg
#print axioms source_window_error_le_maximum
#print axioms source_supremum_estimate_supplies_full_half
end PrimeShifts
