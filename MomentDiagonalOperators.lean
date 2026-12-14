module
public import MomentPairOperators
public import MomentDiagonalKernel
@[expose] public section
namespace PrimeShifts
open MeasureTheory Finset
open scoped SchwartzMap ContDiff

/-- One pair of appended coordinates for every diagonal shift. -/
noncomputable def diagonalPairList (j : ℕ) : List (Fin (j+j) × Fin (j+j)) :=
  (Finset.univ : Finset (Fin j)).toList.map (fun i => (Fin.castAdd j i, Fin.natAdd j i))

/-- The actual diagonal Fourier coefficient is the nested Laplace/coordinate
operator on the damped test, for any injectively enumerated shift list. -/
theorem diagonal_kernel_eq_pair_operators {j : ℕ}
    (F : EuclideanSpace ℝ (Fin (j+j)) → ℂ) (W : 𝓢((Fin (j+j) → ℝ), ℂ))
    (hrep : ∀ x : Fin (j+j) → ℝ,
      F (WithLp.toLp 2 x) = ∫ y : Fin (j+j) → ℝ,
        Complex.exp ((-(∑ i, (x i : ℂ))) -
          ((inner ℝ (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (j+j)))
            (WithLp.toLp 2 x) : ℝ) : ℂ) * Complex.I) * W y)
    (h : Fin j → ℤ) (hh : Function.Injective h) :
    (∫ y, W y * repeatedCoordinateKernel (Fin.append h h) y) =
      pairBoundaryOperators
        (fun x => Complex.exp (∑ i, (x i : ℂ)) * F (WithLp.toLp 2 x))
          (diagonalPairList j) (fun _ => 0) := by
  have hp (y : Fin (j+j) → ℝ) :
      ((diagonalPairList j).map fun p => pairFrequency p.1 p.2 y).prod =
        ∏ i : Fin j, pairFrequency (Fin.castAdd j i) (Fin.natAdd j i) y := by
    simp only [diagonalPairList, List.map_map, Function.comp_def, Finset.prod_map_toList]
  have hh' := damped_fourier_pair_factors F W hrep (diagonalPairList j) (fun _ => 0)
  have he : (∫ y, coordinateModulation (fun _ => 0) y * W y *
      ((diagonalPairList j).map fun p => pairFrequency p.1 p.2 y).prod) =
      (∫ y, W y * repeatedCoordinateKernel (Fin.append h h) y) := by
    apply integral_congr_ae
    filter_upwards with y
    rw [hp, diagonal_kernel_factor h hh]
    simp [coordinateModulation]
  rwa [he] at hh'

/-- The nested operator identity uses the canonical diagonal test and its
actual correlation Fourier weight. -/
theorem canonical_diagonal_kernel_operator (M j : ℕ) (w χ : ℝ → ℝ)
    (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) :
    ∃ (F : EuclideanSpace ℝ (Fin (j+j)) → ℂ) (W : 𝓢((Fin (j+j) → ℝ), ℂ)),
      ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ L : ℝ, 0 < L → ∀ d : Fin (j+j) → ℕ,
        F (WithLp.toLp 2 (fun q => Real.log (d q) / L)) =
          ((truncatedCumulativeSimplexTest M w χ L j (fun q => d (Fin.castAdd j q)) : ℝ) : ℂ) *
          ((truncatedCumulativeSimplexTest M w χ L j (fun q => d (Fin.natAdd j q)) : ℝ) : ℂ)) ∧
      (∀ v : Fin (j+j) → ℝ, (∀ q, 0 ≤ v q) → ρ+ρ ≤ ∑ q, v q → F (WithLp.toLp 2 v) = 0) ∧
      (∀ x : Fin (j+j) → ℝ, F (WithLp.toLp 2 x) = ∫ y : Fin (j+j) → ℝ,
        Complex.exp ((-(∑ i, (x i : ℂ))) -
          ((inner ℝ (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (j+j)))
            (WithLp.toLp 2 x) : ℝ) : ℂ) * Complex.I) * W y) ∧
      (∀ h : Fin j → ℤ, Function.Injective h →
        (∫ y, W y * repeatedCoordinateKernel (Fin.append h h) y) =
          pairBoundaryOperators
            (fun x => Complex.exp (∑ i, (x i : ℂ)) * F (WithLp.toLp 2 x))
              (diagonalPairList j) (fun _ => 0)) := by
  obtain ⟨F,W,hF,hFc,hmatch,hsupport,hrep,_,_⟩ :=
    canonicalTruncated_paired_correlation_faces M j j w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  refine ⟨F,W,hF,hFc,hmatch,hsupport,hrep,?_⟩
  intro h hh
  exact diagonal_kernel_eq_pair_operators F W hrep h hh

#print axioms canonical_diagonal_kernel_operator

#print axioms diagonal_kernel_eq_pair_operators
end PrimeShifts
