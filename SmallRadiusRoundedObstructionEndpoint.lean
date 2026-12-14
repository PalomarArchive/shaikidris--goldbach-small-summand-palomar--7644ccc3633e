module
public import SmallRadiusRoundedGapEndpoint
public import SmallRadiusFourthMangoldtEndpoint
public import SmallRadiusSelectedObstruction
public import ProgressionConstantNormalization
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The rounded selected-class moment bounds yield a positive missed-prime
fraction under the common all-power von Mangoldt discrepancy assumption. -/
theorem rounded_small_radius_obstruction_of_mangoldt_le_one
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
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop,
      δ ≤ (((roundedFullPrimes θ L) \ coveredPrimes (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) (H L)).card:ℝ) /
        (roundedFullPrimes θ L).card := by
  classical
  have hθpos : 0 < θ := by linarith
  have hσ' : 0 < σ' := by linarith
  have hgapL := rounded_selected_positive_gap_of_mangoldt_le_one M w χ G g ρ r σ σ' σ₁ θ τ C₀ β Λ B
    hρ hr hgap hσσ hσσ₁ hτ hτθ hmargin hθ hC₀ hM hβ hΛ hB hbudget hw hwcompact hχ hcut hvanish
    hG hGc hGs hG0 hg hgs hgc hgzero hgv hmass hsquare hgmoment hχbound hone hlip hwformula hcoefficient
    H D hstruct hweights hMangoldt
  obtain ⟨A,hA,hfourth⟩ := rounded_selected_fourth_of_mangoldt_savings_le_one M w χ ρ σ σ' σ₁ θ τ C₀
    hρ hgap hσσ hσσ₁ hτ hτθ hmargin hθ hC₀ hw hwcompact hχ hcut H D hstruct hweights hMangoldt
  have hB : 0 < A+1 := by linarith
  refine ⟨(1/8:ℝ)^2/(A+1)/8, by positivity, ?_⟩
  have hBV := rounded_full_prime_bigO_of_mangoldt_le_one σ' σ₁ θ τ hσ' hσσ₁ hτ hτθ hθ hmargin hMangoldt
  have hnormalized := normalize_progression_savings (roundedFullY θ) (fun L => ⌈Real.exp (σ'*L)⌉₊) (roundedFullPrimes θ) hBV
  have hsave := hnormalized 0
  have hobstruction := small_radius_selected_moment_obstruction θ hθpos hθ
  filter_upwards [hgapL,hfourth,hstruct,hweights,hsave,hobstruction,
    rounded_exponential_source_conditions θ hθpos hθ, eventually_ge_atTop (1:ℝ)] with L hg hf hs hw' hv ho hgeom hL
  let W := primorial (smallRadiusCutoff L)
  let P := roundedFullPrimes θ L
  let Y : ℝ := roundedFullY θ L
  have hY : 0 < Y := by
    dsimp [Y,roundedFullY]
    exact (show 0 < Real.exp (θ*L)/2 by positivity).trans_le hgeom.2.2.2
  have hφ : 0 < (Nat.totient W:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (primorial_pos _)
  have hcut : 1 ≤ ⌈Real.exp (σ'*L)⌉₊ := by
    have hh : (0:ℝ) < (⌈Real.exp (σ'*L)⌉₊:ℝ) := (Real.exp_pos _).trans_le (Nat.le_ceil _)
    exact_mod_cast (show 0 < ⌈Real.exp (σ'*L)⌉₊ by exact_mod_cast hh)
  have hsub : squarefreeCorrelationModuli 1 ⊆ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊) := by
    intro q hq
    obtain ⟨hi,hqsf⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq1,hqle⟩ := Finset.mem_Icc.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq1,hqle.trans hcut⟩,hqsf⟩
  have hsave1 : (∑ q ∈ squarefreeCorrelationModuli 1, maxReducedProgressionError P Y q) ≤ Y := by
    have hh := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun q hq hn => maxReducedProgressionError_nonneg P Y q)
    exact hh.trans (by simpa [P,Y] using hv)
  apply ho (H L) (D L) C₀ M w χ (1/8) (A+1) hs.2.2.1 (fun a ha => (hs.2.2.2 a ha).2)
    hC₀ (by norm_num) hB hw' hsave1
  · intro c hc
    have h := hg c hc
    let J := (H L).filter (shiftGoodInClass W c)
    let S : ℝ := ∑ n ∈ P.filter (fun n => n%W=c), Real.log n * (fullSimplexDivisorWeight n M w χ L J)^2
    let T : ℝ := ∑ n ∈ P.filter (fun n => n%W=c), Real.log n *
      (((J.filter (fun a => ((n:ℤ)+a).toNat.Prime)).card:ℕ):ℝ) * (fullSimplexDivisorWeight n M w χ L J)^2
    change (1/8:ℝ) ≤ S/(Y/(Nat.totient W:ℝ)) - T/(Y/(Nat.totient W:ℝ)) at h
    have heq : (S/(Y/(Nat.totient W:ℝ)) - T/(Y/(Nat.totient W:ℝ))) / (Nat.totient W:ℝ) = S/Y - T/Y := by
      field_simp
      <;> ring
    have hh := div_le_div_of_nonneg_right h hφ.le
    rw [heq] at hh
    simpa only [S,T,div_mul_eq_mul_div, ← Finset.sum_div] using hh
  · intro c hc
    have h := (abs_le.mp (hf c hc)).2
    let J := (H L).filter (shiftGoodInClass W c)
    let S : ℝ := ∑ n ∈ P.filter (fun n => n%W=c), Real.log n * (fullSimplexDivisorWeight n M w χ L J)^4
    change S/(Y/(Nat.totient W:ℝ)) ≤ A at h
    have heq : (S/(Y/(Nat.totient W:ℝ))) / (Nat.totient W:ℝ) = S/Y := by field_simp
    have hh := div_le_div_of_nonneg_right (show S/(Y/(Nat.totient W:ℝ)) ≤ A+1 by linarith) hφ.le
    rw [heq] at hh
    simpa only [S,div_mul_eq_mul_div, ← Finset.sum_div] using hh

#print axioms rounded_small_radius_obstruction_of_mangoldt_le_one
end PrimeShifts
