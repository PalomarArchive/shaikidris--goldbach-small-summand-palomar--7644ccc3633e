module
public import SmallRadiusFourthSaving
public import MomentFourthRoundedGeometry
public import SmallRadiusSelectedBudget
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- On the paper's rounded full block, the selected-class fourth moment
is uniformly bounded under the displayed all-powers progression input. -/
theorem rounded_selected_fourth_of_bigO_savings_le_one
    (M : ℕ) (w χ : ℝ → ℝ) (ρ σ σ' θ C₀ : ℝ)
    (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ) (hσσ : σ < σ')
    (hσθ : σ' < θ) (hθ : θ ≤ 1) (hC₀ : 0 < C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (H : ℝ → Finset ℤ) (D : ℝ → ℤ)
    (hstruct : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ ∀ a ∈ H L, a ≠ 0 ∧ |a| ≤ D L)
    (hweights : ∀ᶠ L : ℝ in atTop,
      (∑ h ∈ H L, truncatedShiftWeight (smallRadiusCutoff L) h) ≤ C₀*L/4)
    (hBV : ∀ T : ℕ, ∃ A : ℝ, ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxReducedProgressionError (roundedFullPrimes θ L) (roundedFullY θ L) q) ≤
        A * ((roundedFullY θ L:ℝ) / L^T)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ b ∈ selectedShiftClasses (H L) L C₀,
      |(∑ n ∈ (roundedFullPrimes θ L).filter (fun n => n % primorial (smallRadiusCutoff L) = b),
        Real.log n * (fullSimplexDivisorWeight n M w χ L
          ((H L).filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) b)))^4) /
          ((roundedFullY θ L:ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))| ≤ A := by
  classical
  let J : ℝ → ℕ → Finset ℤ := fun L b => (H L).filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) b)
  let C : ℝ → Finset ℕ := fun L => selectedShiftClasses (H L) L C₀
  let N : ℝ → ℕ := fun L => ⌈Real.exp (ρ*L)⌉₊
  let X : ℝ → ℕ := roundedFullX
  let Y : ℝ → ℕ := roundedFullY θ
  let P : ℝ → Finset ℕ := roundedFullPrimes θ
  let K : ℝ → ℕ := fun L => ⌈Real.exp (σ'*L)⌉₊
  have hσ' : 0 < σ' := by linarith
  have hσ'2 : σ' < 2 := by linarith
  have hθpos : 0 < θ := by linarith
  have hselected : ∀ᶠ L : ℝ in atTop, (C L).Nonempty := by
    filter_upwards [hstruct,hweights,smallRadiusCutoff_tendsto.eventually_ge_atTop 2] with L hs hw' hK
    have hhalf := selected_half_of_truncated_weight_sum (H L) L C₀ hs.1 hC₀ hK hw'
    have hpos : (0:ℝ) < (reducedShiftClasses (primorial (smallRadiusCutoff L))).card := by
      rw [reducedShiftClasses_card]
      exact_mod_cast Nat.totient_pos.mpr (primorial_pos _)
    apply Finset.card_pos.mp
    have hspos : (0:ℝ) < (selectedShiftClasses (H L) L C₀).card := by linarith
    exact_mod_cast hspos
  have hdata := rounded_selected_fourth_geometry ρ σ θ C₀ hρ hgap (by linarith) hθpos hθ H D hstruct
  have hNupper : ∀ᶠ L : ℝ in atTop, (((N L)^4:ℕ):ℝ) ≤ Real.exp (σ*L) := by
    filter_upwards [rounded_four_divisor_level_bounds ρ σ hρ hgap] with L h
    exact h.2.2
  have hgeom : ∀ᶠ L : ℝ in atTop,
      2 ≤ K L ∧ 1 ≤ Real.log (K L) ∧ 1 ≤ 2*L ∧
      Real.log (K L) ≤ 2*L ∧ Real.log (X L+Y L) ≤ 2*L ∧ K L ≤ Y L ∧
      (∀ p ∈ P L, p.Prime ∧ X L ≤ p ∧ p ≤ X L+Y L) := by
    filter_upwards [rounded_four_interval_geometry ρ σ' θ hρ (by linarith) hσθ hθ,
      exponential_cutoff_log_conditions σ' hσ' hσ'2,
      exponential_cutoff_below_interval σ' θ hσ' hσθ,
      rounded_exponential_source_conditions θ hθpos hθ] with L hfour hg hc hr
    obtain ⟨_,_,_,_,_,htop,_⟩ := hfour
    obtain ⟨hK,hKlog,hL,hKbound⟩ := hg
    have hKY := hc (Y L) hr.2.2.2
    refine ⟨hK,hKlog,hL,hKbound,htop,hKY,?_⟩
    intro p hp
    have hp' := hp
    simp only [P,roundedFullPrimes,primesInBlock,Finset.mem_filter,Finset.mem_Ioc] at hp'
    have hfloor : ⌊(roundedFullX L:ℝ)⌋₊ = roundedFullX L := by simp
    rw [hfloor] at hp'
    have hfloor2 : ⌊(roundedFullX L:ℝ) + (roundedFullY θ L:ℝ)⌋₊ = roundedFullX L + roundedFullY θ L := by
      rw [← Nat.cast_add, Nat.floor_natCast]
    rw [hfloor2] at hp'
    exact ⟨hp'.2,hp'.1.1.le,hp'.1.2⟩
  have hstruct' : ∀ᶠ L : ℝ in atTop, ∀ b ∈ C L,
      1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ ∀ a ∈ J L b, |a| ≤ D L := by
    filter_upwards [hstruct] with L h b hb
    exact ⟨h.2.1,h.2.2.1,fun a ha => (h.2.2.2 a (Finset.mem_filter.mp ha).1).2⟩
  have hsave := selected_fourth_savings_of_bigO σ σ' hσσ J C D X Y N P hstruct' hNupper hgeom hBV
  apply uniform_conditioned_fourth_of_unweighted_savings M w χ ρ C₀ hρ hC₀.le hw hwcompact hχ hcut
    J C D N X Y K P (fun L => 2*L) (fun s => 3*s+3) (by exact tendsto_id.const_mul_atTop (by norm_num)) hselected hdata
  intro s hs
  exact hsave s

#print axioms rounded_selected_fourth_of_bigO_savings_le_one
end PrimeShifts
