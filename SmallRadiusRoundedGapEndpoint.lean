module
public import SmallRadiusPrimeBigOEndpoint
public import SmallRadiusRoundedMixedEndpoint
public import SmallRadiusUniformConditionedGap
public import SmallRadiusSelectedSecondLowerEndpoint
public import SmallRadiusTargetCutoff
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Uniform positive prime-hit gap on the rounded selected classes,
conditional on the common all-power von Mangoldt discrepancy input. -/
theorem rounded_selected_positive_gap_of_mangoldt_le_one
    (M : ℕ) (w χ G g : ℝ → ℝ) (ρ r σ σ' σ₁ θ τ C₀ β Λ B : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hgap : (ρ+ρ)+(ρ+ρ) < σ) (hσσ : σ < σ')
    (hσσ₁ : σ' < σ₁) (hτ : 0 < τ) (hτθ : τ < θ) (hmargin : σ₁+1/2 < τ) (hθ : θ ≤ 1)
    (hC₀ : 0 < C₀) (hM : 0 < M) (hβ : 0 < β) (hΛ : 0 < Λ) (hB : 0 ≤ B) (hbudget : 4*C₀ ≤ Λ)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0) (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0) (hG0 : G 0 = 1)
    (hg : ∀ u, 0 ≤ g u) (hgs : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgzero : ∀ u, u < 0 → g u = 0) (hgv : ∃ s : ℝ, 0 < s ∧ ∀ u, u < s → g u = 0)
    (hmass : ∫ u, g u = Real.sqrt Λ) (hsquare : ∫ u, (g u)^2 = 1)
    (hgmoment : (∫ u, u*(g u)^2) < β/2)
    (hχbound : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hone : ∀ x, |x| ≤ β → χ x = 1)
    (hlip : ∀ s t, |χ s - χ t| ≤ B*|s-t|)
    (hwformula : w = fun u => (M:ℝ)/Real.sqrt Λ*g ((M:ℝ)*u))
    (hcoefficient : (∫ x : ℝ in Ioi 0, (deriv G x)^2) *
      (C₀ * (((B / ((M:ℝ)*Real.sqrt Λ)) * ∫ u, |u| * g u)^2 + (1/2:ℝ)^(M/2))) ≤ 1/4)
    (H : ℝ → Finset ℤ) (D : ℝ → ℤ)
    (hstruct : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ ∀ a ∈ H L, a ≠ 0 ∧ |a| ≤ D L)
    (hweights : ∀ᶠ L : ℝ in atTop,
      (∑ h ∈ H L, truncatedShiftWeight (smallRadiusCutoff L) h) ≤ C₀*L/4)
    (hMangoldt : ∀ T : ℕ, Tendsto (fun L : ℝ =>
      ((∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxMangoldtBlockError (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) q) /
          (roundedFullY θ L:ℝ)) * L^T) atTop (𝓝 0)) :
    ∀ᶠ L : ℝ in atTop, ∀ b ∈ selectedShiftClasses (H L) L C₀,
      let J := (H L).filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) b)
      let W := primorial (smallRadiusCutoff L)
      (1/8:ℝ) ≤
        (∑ n ∈ (roundedFullPrimes θ L).filter (fun n => n%W=b),
          Real.log n * (fullSimplexDivisorWeight n M w χ L J)^2) / ((roundedFullY θ L:ℝ)/(Nat.totient W:ℝ)) -
        (∑ n ∈ (roundedFullPrimes θ L).filter (fun n => n%W=b),
          Real.log n * (((J.filter (fun a => ((n:ℤ)+a).toNat.Prime)).card:ℕ):ℝ) *
            (fullSimplexDivisorWeight n M w χ L J)^2) / ((roundedFullY θ L:ℝ)/(Nat.totient W:ℝ)) := by
  classical
  let J : ℝ → ℕ → Finset ℤ := fun L b => (H L).filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) b)
  let C : ℝ → Finset ℕ := fun L => selectedShiftClasses (H L) L C₀
  let N : ℝ → ℕ := fun L => ⌈Real.exp (ρ*L)⌉₊
  have hσ' : 0 < σ' := by linarith
  have hσθ : σ' < θ := by linarith
  have hθpos : 0 < θ := by linarith
  have hρ1 : ρ < 1 := by linarith
  have hselected : ∀ᶠ L : ℝ in atTop, (C L).Nonempty := by
    filter_upwards [hstruct,hweights,smallRadiusCutoff_tendsto.eventually_ge_atTop 2] with L hs hw' hK
    have hhalf := selected_half_of_truncated_weight_sum (H L) L C₀ hs.1 hC₀ hK hw'
    have hpos : (0:ℝ) < (reducedShiftClasses (primorial (smallRadiusCutoff L))).card := by
      rw [reducedShiftClasses_card]
      exact_mod_cast Nat.totient_pos.mpr (primorial_pos _)
    apply Finset.card_pos.mp
    have hspos : (0:ℝ) < (selectedShiftClasses (H L) L C₀).card := by linarith
    exact_mod_cast hspos
  have hgeom := rounded_selected_fourth_geometry ρ σ θ C₀ hρ hgap (by linarith) hθpos hθ H D hstruct
  have htargets := rounded_full_target_above_divisor_level ρ θ hρ hρ1
  have hdata : ∀ᶠ L : ℝ in atTop, ∀ b ∈ C L,
      0 < L ∧ 1 ≤ N L ∧ 0 < (roundedFullY θ L:ℝ) ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ d : ℕ, N L < d → G (Real.log d / L) = 0) ∧
      (∀ n ∈ (roundedFullPrimes θ L).filter (fun n => n % primorial (smallRadiusCutoff L) = b), 1 ≤ n) ∧
      (∀ n ∈ (roundedFullPrimes θ L).filter (fun n => n % primorial (smallRadiusCutoff L) = b),
        ∀ a ∈ J L b, (n:ℤ)+a = ((((n:ℤ)+a).toNat:ℕ):ℤ) ∧ N L < ((n:ℤ)+a).toNat) ∧
      (J L b).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀ := by
    filter_upwards [hgeom,htargets,hstruct] with L hg ht hs b hb
    obtain ⟨hL,hD,hDle,hshift,hN,hN4,hY,hP,hb,hbc,hgood,hnz,hsize⟩ := hg b hb
    have hNpos : 1 ≤ N L := by
      have hh : (0:ℝ) < (N L:ℝ) := (Real.exp_pos _).trans_le hN
      exact_mod_cast (show 0 < N L by exact_mod_cast hh)
    refine ⟨hL,hNpos,hY,hN,marker_support_from_simplex (N L) L ρ G hL hN hGs,?_,?_,hsize⟩
    · intro n hn
      exact ((hP n (Finset.mem_filter.mp hn).1).1).one_le
    · intro n hn a ha
      exact ht (D L) (H L) hs.2.2.1 (fun a ha => (hs.2.2.2 a ha).2)
        n (Finset.mem_filter.mp hn).1 a (Finset.mem_filter.mp ha).1
  have hBV := rounded_full_prime_bigO_of_mangoldt_le_one σ' σ₁ θ τ hσ' hσσ₁ hτ hτθ hθ hmargin hMangoldt
  have hmixed := rounded_selected_marked_moment_of_bigO_savings_le_one M w χ G ρ r σ σ' θ C₀ hρ hr hgap hσσ hσθ hθ hC₀
    hw hwcompact hχ hcut hvanish hG hGc hGs H D hstruct hweights hBV
  have hsecond := selected_class_second_moment_lower_le_one M w χ ρ r C₀ hρ hr hC₀ hw hwcompact hχ hcut hvanish
    g β Λ hM hβ hΛ hgs hgc hgv hmass hsquare hgmoment hχbound hone hwformula
    σ σ' σ₁ θ τ hσσ (by linarith) hσ' hσσ₁ hτ hτθ hθ hmargin H D hstruct hweights
    hMangoldt (1/16) (by norm_num)
  exact conditioned_uniform_prime_hit_positive_gap M w χ G ρ C₀ J C N (roundedFullPrimes θ)
    (fun L => (roundedFullY θ L:ℝ)) (fun _ a n => ((n:ℤ)+a).toNat) g Λ B
    hM hΛ hB hC₀.le hbudget hg hgs hgc hgzero hχ hχbound hcut hmass hsquare hlip hwformula hG0 hcoefficient
    hselected hdata hmixed hsecond

#print axioms rounded_selected_positive_gap_of_mangoldt_le_one
end PrimeShifts
