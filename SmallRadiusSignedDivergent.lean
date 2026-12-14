module
public import SmallRadiusSelectedDivergent
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Conditioned second moment on the rounded full block from a single
von Mangoldt saving and the displayed class hypotheses. -/
theorem divergent_signed_radius_selected_moment
    (M : ℕ) (w χ : ℝ → ℝ) (ρ r C : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC : 0 ≤ C)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (σ σ' σ₁ θ τ : ℝ) (hσ : σ < σ') (hgap : ρ+ρ < σ) (hσ' : 0 < σ') (hσσ : σ' < σ₁)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ < 1) (hmargin : σ₁+1/2 < τ)
    (H : ℝ → Finset ℤ) (D : ℝ → ℤ)
    (hstruct : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L : ℝ) ≤ L^2 ∧
      (∀ a ∈ H L, a ≠ 0 ∧ |a| ≤ D L))
    (hDdiv : Tendsto (fun L : ℝ => (D L:ℝ)/L) atTop atTop)
    (hbudget : ∀ᶠ L : ℝ in atTop,
      (H L).card ≤ C*L / Real.log (Real.log ((D L:ℝ)/L)))
    (hMangoldt : Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxMangoldtBlockError (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) q) / (roundedFullY θ L:ℝ)) *
      L^(2*((3*(M+M)+3)+1)+3+⌈((2:ℝ)^(M+M))^2⌉₊+1)) atTop (𝓝 0)) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      (∀ᶠ L : ℝ in atTop,
        ((reducedShiftClasses (primorial (smallRadiusCutoff L))).card:ℝ) ≤
          2*((selectedShiftClasses (H L) L C₀).card:ℝ)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ b ∈ selectedShiftClasses (H L) L C₀,
      |(∑ n ∈ (roundedFullPrimes θ L).filter (fun n => n % primorial (smallRadiusCutoff L) = b),
        Real.log n * (fullSimplexDivisorWeight n M w χ L ((H L).filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) (b))))^2) /
          ((roundedFullY θ L:ℝ) / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) -
      ∑ j ∈ Finset.range (M+1), conditionedClassMain M j w χ ((H L).filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) (b))) L| < ε := by
  let R : ℝ → ℕ := fun L => (D L).natAbs
  have heq : ∀ᶠ L : ℝ in atTop, (R L:ℝ) = (D L:ℝ) := by
    filter_upwards [hstruct] with L hs
    have hD : (0:ℤ) ≤ D L := by omega
    have hi : ((D L).natAbs:ℤ) = D L := by rw [Int.natCast_natAbs, abs_of_nonneg hD]
    change ((D L).natAbs:ℝ) = (D L:ℝ)
    have hh := congrArg (fun z : ℤ => (z:ℝ)) hi
    simpa only [Int.cast_natCast] using hh
  have hR : Tendsto (fun L : ℝ => (R L:ℝ)/L) atTop atTop := by
    apply hDdiv.congr'
    filter_upwards [heq] with L h
    rw [h]
  have hshift : ∀ᶠ L : ℝ in atTop, ∀ h ∈ H L, h ≠ 0 ∧ h.natAbs ≤ R L := by
    filter_upwards [hstruct] with L hs
    intro h hh
    obtain ⟨hne,hab⟩ := hs.2.2.2 h hh
    refine ⟨hne,?_⟩
    have hD : (0:ℤ) ≤ D L := by omega
    have hi : ((D L).natAbs:ℤ) = D L := by rw [Int.natCast_natAbs, abs_of_nonneg hD]
    have hab' : ((h.natAbs:ℕ):ℤ) ≤ (D L).natAbs := by
      rw [Int.natCast_natAbs,hi]
      exact hab
    exact_mod_cast hab'
  have hb : ∀ᶠ L : ℝ in atTop,
      (H L).card ≤ C*L / Real.log (Real.log ((R L:ℝ)/L)) := by
    filter_upwards [hbudget,heq] with L hb he
    simpa only [he] using hb
  exact divergent_radius_selected_moment_of_list_budget M w χ ρ r C hρ hr hC hw hwcompact hχ hcut hvanish
    σ σ' σ₁ θ τ hσ hgap hσ' hσσ hτ hτθ hθ hmargin H D hstruct R hR hshift hb hMangoldt

#print axioms divergent_signed_radius_selected_moment
end PrimeShifts
