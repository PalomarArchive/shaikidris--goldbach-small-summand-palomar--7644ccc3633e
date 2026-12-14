module
public import Goldbach.ConditionedCountingLimit
public import CorrelationFiniteSupport
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter
open PrimeShifts
open scoped Topology

/-- The rounded block eventually contains at least twice the primorial. -/
theorem rounded_block_twice_primorial (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hτ : 0 < τ)
    (hτθ : τ < θ) (hθ : θ ≤ 1) :
    ∀ᶠ L : ℝ in atTop, 2*primorial (smallRadiusCutoff L) ≤ roundedFullY θ L := by
  have hlim : Tendsto (fun L : ℝ => L^2 * Real.exp (-τ*L)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2:ℕ):ℝ) τ hτ
  have hsmall := hlim.eventually (eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num))
  have hgeom := rounded_full_block_transfer_geometry_le_one σ σ₁ θ τ hσ hσσ hτ hτθ hθ
  filter_upwards [hsmall,hgeom,eventually_ge_atTop (1:ℝ)] with L hs hg hL
  have hw := manuscript_primorial_le_square L hL
  have hmul := mul_lt_mul_of_pos_right hs (Real.exp_pos (τ*L))
  have he : Real.exp (-τ*L) * Real.exp (τ*L) = 1 := by
    rw [← Real.exp_add]
    simp
  have hroom : 2*(L^2) < Real.exp (τ*L) := by nlinarith
  have hy : Real.exp (τ*L) ≤ (roundedFullY θ L:ℝ) := by
    simpa only [roundedFullY] using hg.2.2.2
  have hfinal : (2*(primorial (smallRadiusCutoff L)):ℝ) ≤ (roundedFullY θ L:ℝ) := by
    linarith
  exact_mod_cast hfinal

/-- Möbius signs do not enlarge a bounded real test weight. -/
theorem mobius_coefficient_bounded {m : ℕ} (g : (Fin m → ℕ) → ℝ)
    (d : Fin m → ℕ) (M : ℝ) (hg : |g d| ≤ M) :
    |divisorCoefficient g d| ≤ M := by
  rw [divisorCoefficient, abs_mul, Finset.abs_prod]
  have hp : (∏ i, |(ArithmeticFunction.moebius (d i) : ℝ)|) ≤ 1 := by
    calc
      _ ≤ ∏ _ : Fin m, (1 : ℝ) := by
        apply Finset.prod_le_prod₀ (fun i _ => abs_nonneg (ArithmeticFunction.moebius (d i) : ℝ))
        intro i _
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d i)
      _ = _ := by simp
  exact (mul_le_mul hp hg (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- For the actual squarefree divisor family coprime to the primorial, the
integer-counting replacement error decays faster than every fixed L power. -/
theorem actual_conditioned_divisor_error_tendsto_zero (σ σ₁ θ τ M : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1) (hM : 0 ≤ M)
    (m k : ℕ) (b : ℝ → ℕ) (h : ℝ → Fin m → ℤ)
    (g : ℝ → (Fin m → ℕ) → ℝ)
    (hb : ∀ᶠ L : ℝ in atTop, b L < primorial (smallRadiusCutoff L))
    (hg : ∀ᶠ L : ℝ in atTop, ∀ d, |g L d| ≤ M) :
    Tendsto (fun L : ℝ =>
      let W := primorial (smallRadiusCutoff L)
      let X := ⌈Real.exp L⌉₊
      let Y := roundedFullY θ L
      let N := ⌈Real.exp (σ*L)⌉₊
      let T := (boundedCorrelationTuples m N).filter (fun d => ∀ i, (d i).Coprime W)
      let P := (Finset.Ioc X (X+Y)).filter (fun n => n % W = b L)
      |(∑ n ∈ P, ∑ d ∈ T.filter (fun d => correlationCompatible (h L) d n), divisorCoefficient (g L) d) / (P.card:ℝ) -
        ∑ d ∈ T, divisorCoefficient (g L) d * (integerTupleDensity (h L) d:ℝ)| * L^k)
      atTop (𝓝 0) := by
  let T : ℝ → Finset (Fin m → ℕ) := fun L =>
    (boundedCorrelationTuples m (⌈Real.exp (σ*L)⌉₊)).filter
      (fun d => ∀ i, (d i).Coprime (primorial (smallRadiusCutoff L)))
  let F : ℝ → (Fin m → ℕ) → ℝ := fun L => divisorCoefficient (g L)
  have hdata : ∀ᶠ L : ℝ in atTop,
      let W := primorial (smallRadiusCutoff L)
      let N := ⌈Real.exp (σ*L)⌉₊
      let Y := roundedFullY θ L
      0 < W ∧ b L < W ∧ 2*W ≤ Y ∧
      (∀ d ∈ T L, 0 < correlationModulus d ∧ (correlationModulus d).Coprime W) ∧
      (∀ d ∈ T L, ∀ i, 1 ≤ d i) ∧
      (∀ d ∈ T L, (∏ i, d i) ≤ N) ∧
      (∀ d ∈ T L, |F L d| ≤ M) := by
    filter_upwards [hb,hg,rounded_block_twice_primorial σ σ₁ θ τ hσ hσσ hτ hτθ hθ] with L hbL hgL hroom
    refine ⟨primorial_pos _,hbL,hroom,?_,?_,?_,?_⟩
    · intro d hd
      obtain ⟨hmem,hcop⟩ := Finset.mem_filter.mp hd
      obtain ⟨_,hsf,hprod⟩ := Finset.mem_filter.mp (show d ∈ supportedDivisorTuples _ _ from hmem)
      exact ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp (correlationModulus_mem_cutoff d hsf hprod)).1).1,
        correlationModulus_coprime_of_coordinates d _ hcop⟩
    · intro d hd i
      have hmem := (Finset.mem_filter.mp hd).1
      obtain ⟨_,hsf,_⟩ := Finset.mem_filter.mp (show d ∈ supportedDivisorTuples _ _ from hmem)
      exact Nat.one_le_iff_ne_zero.mpr (hsf i).ne_zero
    · intro d hd
      have hmem := (Finset.mem_filter.mp hd).1
      exact (Finset.mem_filter.mp (show d ∈ supportedDivisorTuples _ _ from hmem)).2.2
    · intro d hd
      exact mobius_coefficient_bounded (g L) d M (hgL d)
  exact conditioned_divisor_error_tendsto_zero σ σ₁ θ τ M hσ hσσ hστ hτ hτθ hθ hM m k b h T F hdata

/-- Compact support and continuity supply the weight bound for the actual
logarithmic-coordinate test used in the divisor sum. -/
theorem smooth_conditioned_divisor_error_tendsto_zero (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (m k : ℕ) (b : ℝ → ℕ) (h : ℝ → Fin m → ℤ)
    (F : EuclideanSpace ℝ (Fin m) → ℝ) (hcont : Continuous F) (hcompact : HasCompactSupport F)
    (hb : ∀ᶠ L : ℝ in atTop, b L < primorial (smallRadiusCutoff L)) :
    Tendsto (fun L : ℝ =>
      let W := primorial (smallRadiusCutoff L)
      let X := ⌈Real.exp L⌉₊
      let Y := roundedFullY θ L
      let N := ⌈Real.exp (σ*L)⌉₊
      let T := (boundedCorrelationTuples m N).filter (fun d => ∀ i, (d i).Coprime W)
      let P := (Finset.Ioc X (X+Y)).filter (fun n => n % W = b L)
      let g := fun d : Fin m → ℕ => F (WithLp.toLp 2 (fun i => Real.log (d i)/L))
      |(∑ n ∈ P, ∑ d ∈ T.filter (fun d => correlationCompatible (h L) d n), divisorCoefficient g d) / (P.card:ℝ) -
        ∑ d ∈ T, divisorCoefficient g d * (integerTupleDensity (h L) d:ℝ)| * L^k)
      atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := hcont.bounded_above_of_compact_support hcompact
  let M := max K 0
  have hM : 0 ≤ M := le_max_right _ _
  let g : ℝ → (Fin m → ℕ) → ℝ := fun L d =>
    F (WithLp.toLp 2 (fun i => Real.log (d i)/L))
  have hg : ∀ᶠ L : ℝ in atTop, ∀ d, |g L d| ≤ M := by
    filter_upwards [] with L d
    have hh := hK (WithLp.toLp 2 (fun i => Real.log (d i)/L))
    have hh' : |g L d| ≤ K := by simpa only [Real.norm_eq_abs, g] using hh
    exact hh'.trans (le_max_left _ _)
  exact actual_conditioned_divisor_error_tendsto_zero σ σ₁ θ τ M hσ hσσ hστ hτ hτθ hθ hM m k b h g hb hg

#print axioms rounded_block_twice_primorial
#print axioms mobius_coefficient_bounded
#print axioms actual_conditioned_divisor_error_tendsto_zero
#print axioms smooth_conditioned_divisor_error_tendsto_zero
end GoldbachEvenClasses
