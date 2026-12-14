module
public import EulerZetaScale
@[expose] public section

namespace PrimeShifts
open Finset

/-- The comparison factor never vanishes on the closed right half-plane
at any prime. -/
theorem paperComparisonFactor_ne_zero (m : ℕ) (h : Fin m → ℤ) (p : ℕ)
    (s : Fin m → ℂ) (hp : 2 ≤ (p : ℝ)) (hs : ∀ i, 0 ≤ (s i).re) :
    paperComparisonFactor m h p s ≠ 0 := by
  classical
  let O := (shiftSubsetFamily h).filter (fun U => ¬Even U.card)
  let E := (shiftSubsetFamily h).filter (fun U => Even U.card)
  let Z := fun U : Finset (Fin m) => ∏ i ∈ U, ((p : ℝ) : ℂ)^(-s i)
  have hp0 : 0 < (p : ℝ) := by linarith
  have hZ (U : Finset (Fin m)) : ‖Z U‖ ≤ 1 :=
    primePower_monomial_norm_le_one U s p (by linarith) (fun i _ => hs i)
  have hO := localFactor_product_ne_zero O Z (p : ℝ) hp (fun U _ => hZ U)
  have hE := localFactor_product_ne_zero E Z (p : ℝ) hp (fun U _ => hZ U)
  unfold paperComparisonFactor
  rw [← localComparison_as_paper_product h s p hp0]
  exact div_ne_zero hO hE

/-- Actual source Euler factor at a prime, extended by one to all other
natural indices. -/
noncomputable def paperDensityFactor (m : ℕ) (h : Fin m → ℤ)
    (s : Fin m → ℂ) (p : ℕ) : ℂ :=
  if p.Prime then paperSourceFactor m h p s else 1

/-- Comparison Euler factor at a prime, extended by one elsewhere. -/
noncomputable def paperComparisonExtended (m : ℕ) (h : Fin m → ℤ)
    (s : Fin m → ℂ) (p : ℕ) : ℂ :=
  if p.Prime then paperComparisonFactor m h p s else 1

/-- The comparison product over prime subtypes agrees with the extended
product over natural indices. -/
theorem paperComparisonExtended_hasProd (m : ℕ) (h : Fin m → ℤ) (s : Fin m → ℂ)
    (hs : ∀ i, 0 < (s i).re) :
    HasProd (paperComparisonExtended m h s)
      (∏ U ∈ shiftSubsetFamily h,
        (riemannZeta (1 + ∑ i ∈ U, s i)) ^ ((-1 : ℤ)^U.card)) := by
  classical
  have hsupport : Function.mulSupport (paperComparisonExtended m h s) ⊆ {p : ℕ | p.Prime} := by
    intro p hp
    by_contra hnot
    change paperComparisonExtended m h s p ≠ 1 at hp
    change ¬ p.Prime at hnot
    simp only [paperComparisonExtended, hnot, ↓reduceIte] at hp
    exact hp rfl
  apply (hasProd_subtype_iff_of_mulSupport_subset hsupport).mp
  change HasProd (fun p : Nat.Primes => paperComparisonExtended m h s p.1) _
  have heq : (fun p : Nat.Primes => paperComparisonExtended m h s p.1) =
      (fun p : Nat.Primes => paperComparisonFactor m h p.1 s) := by
    funext p
    have hp : p.1.Prime := p.2
    simp only [paperComparisonExtended, hp, ↓reduceIte]
  rw [heq]
  exact paperComparisonFactor_hasProd m h s hs

/-- The full divisor-density Euler product factors as the convergent
quotient Euler product times the comparison product, including when a
source factor vanishes. -/
theorem paperDensityFactor_hasProd (m : ℕ) (h : Fin m → ℤ) (s : Fin m → ℂ)
    (hshift : ∀ i, h i ≠ 0) (hs : ∀ i, 0 < (s i).re) :
    HasProd (paperDensityFactor m h s)
      ((∏' p : ℕ, paperPrimeFactor m h s p) *
        ∏ U ∈ shiftSubsetFamily h,
          (riemannZeta (1 + ∑ i ∈ U, s i)) ^ ((-1 : ℤ)^U.card)) := by
  classical
  have hH := (paperPrimeFactor_multipliable m h s hshift (fun i => (hs i).le)).hasProd
  have hV := paperComparisonExtended_hasProd m h s hs
  have hprod := hH.mul hV
  convert hprod using 1
  funext p
  by_cases hp : p.Prime
  · have hp2 : 2 ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hVne := paperComparisonFactor_ne_zero m h p s hp2 (fun i => (hs i).le)
    simp [paperDensityFactor, paperPrimeFactor, paperComparisonExtended, hp, hVne]
  · simp [paperDensityFactor, paperPrimeFactor, paperComparisonExtended, hp]

/-- Explicit uniform Euler-product evaluation in the scaled coordinates of
(A.4): the actual density product is the singular series plus an additive
error, multiplied by the repeated-coordinate pole kernel and a relative
zeta-normalization error. The cutoff bounds are retained explicitly. -/
theorem paperDensity_product_scaled_explicit (m : ℕ) :
    ∃ A B C J M U C₀ r Cζ : ℝ,
      0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ J ∧ 0 ≤ M ∧ 0 < U ∧ 0 ≤ C₀ ∧ 0 < r ∧ 0 ≤ Cζ ∧
      ∀ (h : Fin m → ℤ) (u : Fin m → ℂ) (L ρ : ℝ) (D : ℤ) (K : ℕ),
      0 < L → 0 ≤ ρ → 1 ≤ D → 2 ≤ K →
      (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      (∀ i, 0 < (u i).re) → (∀ i, ‖u i‖ ≤ ρ) →
      (m : ℝ) * (ρ / L) < r → Cζ * ((m : ℝ) * (ρ / L)) ≤ 1 / 2 →
      let Tail : ℝ := ((m + 1)^2 : ℕ) * Real.log (2 * (D : ℝ)) / K
      let R : ℝ := Real.log (Real.log K) + C₀ + Tail / Real.log K
      let W : ℝ := Real.log K * (Real.log (Real.log K) + C₀) + Tail
      ∃ eH eV : ℂ,
        (∏' p : ℕ, paperDensityFactor m h (fun i => u i / (L : ℂ)) p) =
          ((∏' p : ℕ, singularPrimeFactor m h p) + eH) *
            (((L : ℂ)^(-((shiftValues h).card : ℤ)) *
              ∏ V ∈ shiftSubsetFamily h,
                (∑ i ∈ V, u i) ^ (-((-1 : ℤ)^V.card))) * (1 + eV)) ∧
        ‖eH‖ ≤ ((A * (ρ / L) * (Real.log K * (1 + Real.log K)) + B / K) *
          Real.exp (2 * C)) * Real.exp (6 * (2 : ℝ)^m * R) +
          U * ((J * (ρ / L) * W) * Real.exp (M * R)) ∧
        ‖eV‖ ≤ ((2 : ℝ)^m * (2 * Cζ * ((m : ℝ) * (ρ / L)))) *
          Real.exp ((2 : ℝ)^m * (2 * Cζ * ((m : ℝ) * (ρ / L)))) := by
  obtain ⟨A, B, C, J, M, U, C₀, hA, hB, hC, hJ, hM, hU, hC₀, hquot⟩ :=
    paperPrime_product_explicit_bound m
  obtain ⟨r, Cζ, hr, hCζ, hkernel⟩ := paperComparison_scaled_kernel m
  refine ⟨A, B, C, J, M, U, C₀, r, Cζ, hA, hB, hC, hJ, hM, hU, hC₀, hr, hCζ, ?_⟩
  intro h u L ρ D K hL hρ hD hK hshift hDshift hu hnorm hrange hsmall
  let s := fun i => u i / (L : ℂ)
  have hs (i : Fin m) : 0 < (s i).re := by
    dsimp [s]
    rw [Complex.div_ofReal_re]
    exact div_pos (hu i) hL
  have hnorm' (i : Fin m) : ‖s i‖ ≤ ρ / L := by
    dsimp [s]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
    exact div_le_div_of_nonneg_right (hnorm i) hL.le
  have hH := hquot h s (ρ / L) D K (div_nonneg hρ hL.le) hD hK
    hshift hDshift (fun i => (hs i).le) hnorm'
  obtain ⟨eV, hVeq, hVbound⟩ := hkernel h u L ρ hL hρ hu hnorm hrange hsmall
  let eH : ℂ := (∏' p : ℕ, paperPrimeFactor m h s p) -
    (∏' p : ℕ, singularPrimeFactor m h p)
  refine ⟨eH, eV, ?_, ?_, hVbound⟩
  · have hE := (paperDensityFactor_hasProd m h s hshift hs).tprod_eq
    have hV := (paperComparisonFactor_hasProd m h s hs).tprod_eq
    rw [hVeq] at hV
    rw [← hV] at hE
    have heH : (∏' p : ℕ, paperPrimeFactor m h s p) =
        (∏' p : ℕ, singularPrimeFactor m h p) + eH := by dsimp [eH]; ring
    rw [heH] at hE
    exact hE
  · exact hH

#print axioms paperDensity_product_scaled_explicit
#print axioms paperComparisonFactor_ne_zero
#print axioms paperComparisonExtended_hasProd
#print axioms paperDensityFactor_hasProd
end PrimeShifts
