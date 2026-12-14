module
public import SmallRadiusPreparedObstructionEndpoint
public import SmallRadiusBudgetBridge
public import SmallRadiusBudgetAsymptotic
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- For a supplied shift-list family of radius at most B L, the rounded
small-radius obstruction follows from the stated von Mangoldt input. -/
theorem rounded_bounded_radius_obstruction_le_one
    (ρ σ σ' σ₁ θ τ B : ℝ)
    (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ) (hσσ : σ < σ')
    (hσσ₁ : σ' < σ₁) (hτ : 0 < τ) (hτθ : τ < θ) (hmargin : σ₁+1/2 < τ) (hθ : θ ≤ 1)
    (hB : 0 ≤ B) (H : ℝ → Finset ℤ) (D : ℝ → ℤ)
    (hstruct : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ ∀ a ∈ H L, a ≠ 0 ∧ |a| ≤ D L)
    (hlinear : ∀ᶠ L : ℝ in atTop, (D L:ℝ) ≤ B*L)
    (hMangoldt : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxMangoldtBlockError (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) q) /
          (roundedFullY θ L:ℝ)) * L^T) atTop (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop,
      δ ≤ (((roundedFullPrimes θ L) \ coveredPrimes (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) (H L)).card:ℝ) /
        (roundedFullPrimes θ L).card := by
  obtain ⟨A,hA,hweight⟩ := truncated_shift_weight_sum_linear_radius
  let C₀ : ℝ := 4*A*B+1
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  apply rounded_small_radius_obstruction_prepared_le_one ρ σ σ' σ₁ θ τ C₀
    hρ hgap hσσ hσσ₁ hτ hτθ hmargin hθ hC₀ H D hstruct ?_ hMangoldt
  filter_upwards [hstruct,hlinear,eventually_ge_atTop (1:ℝ)] with L hs hd hL
  let R : ℕ := (D L).toNat
  have hD0 : 0 ≤ D L := by omega
  have hR : (R:ℝ) = (D L:ℝ) := by
    dsimp [R]
    exact_mod_cast Int.toNat_of_nonneg hD0
  have hH : ∀ h ∈ H L, h ≠ 0 ∧ h.natAbs ≤ R := by
    intro h hh
    refine ⟨(hs.2.2.2 h hh).1,?_⟩
    have hh' := (hs.2.2.2 h hh).2
    have hcast : (R:ℤ) = D L := Int.toNat_of_nonneg hD0
    rw [← hcast, ← Int.natCast_natAbs] at hh'
    exact_mod_cast hh'
  have hh := hweight (smallRadiusCutoff L) R (H L) hH
  have hscale := mul_le_mul_of_nonneg_left (show (R:ℝ) ≤ B*L by rw [hR]; exact hd) hA.le
  have hcompare : A*(R:ℝ) ≤ C₀*L/4 := by dsimp [C₀]; nlinarith
  exact hh.trans hcompare

/-- For a supplied list family in a divergent small radius, the paper's
radius-dependent list budget supplies the obstruction's weight hypothesis. -/
theorem rounded_divergent_radius_obstruction_le_one
    (ρ σ σ' σ₁ θ τ C : ℝ)
    (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ) (hσσ : σ < σ')
    (hσσ₁ : σ' < σ₁) (hτ : 0 < τ) (hτθ : τ < θ) (hmargin : σ₁+1/2 < τ) (hθ : θ ≤ 1)
    (hC : 0 ≤ C) (H : ℝ → Finset ℤ) (R : ℝ → ℕ)
    (hR : Tendsto (fun L : ℝ => (R L:ℝ)/L) atTop atTop)
    (hstruct : ∀ᶠ L : ℝ in atTop,
      (R L:ℝ) ≤ L^2 ∧ ∀ a ∈ H L, a ≠ 0 ∧ a.natAbs ≤ R L)
    (hbudget : ∀ᶠ L : ℝ in atTop,
      ((H L).card:ℝ) ≤ C*L / Real.log (Real.log ((R L:ℝ)/L)))
    (hMangoldt : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxMangoldtBlockError (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) q) /
          (roundedFullY θ L:ℝ)) * L^T) atTop (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop,
      δ ≤ (((roundedFullPrimes θ L) \ coveredPrimes (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) (H L)).card:ℝ) /
        (roundedFullPrimes θ L).card := by
  obtain ⟨A,hA,hweight⟩ := radius_dependent_weight_budget_eventually C hC R hR
  let C₀ : ℝ := 4*A*(6*C+2)+1
  let D : ℝ → ℤ := fun L => (R L:ℤ)
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hstruct' : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ ∀ a ∈ H L, a ≠ 0 ∧ |a| ≤ D L := by
    filter_upwards [hstruct,hR.eventually_ge_atTop 1,eventually_ge_atTop (1:ℝ)] with L hs hRL hL
    have hRL' : L ≤ (R L:ℝ) := (one_le_div (by linarith)).mp hRL
    have hRpos : 1 ≤ R L := by
      have hh : (1:ℝ) ≤ R L := by linarith
      exact_mod_cast hh
    refine ⟨by linarith,?_,?_,?_⟩
    · change (1:ℤ) ≤ (R L:ℤ)
      exact_mod_cast hRpos
    · exact hs.1
    · intro a ha
      refine ⟨(hs.2 a ha).1,?_⟩
      change |a| ≤ (R L:ℤ)
      rw [← Int.natCast_natAbs]
      exact_mod_cast (hs.2 a ha).2
  have hweights : ∀ᶠ L : ℝ in atTop,
      (∑ h ∈ H L, truncatedShiftWeight (smallRadiusCutoff L) h) ≤ C₀*L/4 := by
    filter_upwards [hweight,hstruct,hbudget,eventually_ge_atTop (1:ℝ)] with L hw hs hb hL
    have hh := hw (smallRadiusCutoff L) (H L) hs.2 hb
    have hcompare : A*(6*C+2)*L ≤ C₀*L/4 := by dsimp [C₀]; nlinarith
    exact hh.trans hcompare
  exact rounded_small_radius_obstruction_prepared_le_one ρ σ σ' σ₁ θ τ C₀
    hρ hgap hσσ hσσ₁ hτ hτθ hmargin hθ hC₀ H D hstruct' hweights hMangoldt

#print axioms rounded_divergent_radius_obstruction_le_one

#print axioms rounded_bounded_radius_obstruction_le_one
end PrimeShifts
