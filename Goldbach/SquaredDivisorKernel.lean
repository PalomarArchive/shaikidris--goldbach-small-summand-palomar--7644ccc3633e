module
public import MomentPhysicalOperators
public import CorrelationGivenWeight
@[expose] public section

/-! # The Fourier coefficient of the squared divisor cutoff -/

namespace Goldbach

open Finset MeasureTheory PrimeShifts
open scoped ContDiff SchwartzMap

noncomputable def cutoffTensor {m : ℕ} (f : Fin m → ℝ → ℝ) (v : Fin m → ℝ) : ℂ :=
  ∏ i, (f i (v i) : ℂ)

/-- The test applied to the logarithmic coordinates of the actual divisor tuple. -/
noncomputable def squaredDivisorTest (m : ℕ) (χ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℂ :=
  cutoffTensor (fun _ => χ) x.ofLp

theorem squaredDivisorTest_contDiff {m : ℕ} {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (squaredDivisorTest m χ) := by
  unfold squaredDivisorTest cutoffTensor
  apply contDiff_prod
  intro i _
  exact Complex.ofRealCLM.contDiff.comp (hχ.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff)

theorem squaredDivisorTest_compactSupport {m : ℕ} {χ : ℝ → ℝ}
    (hχ : ∀ x, 1 < |x| → χ x = 0) : HasCompactSupport (squaredDivisorTest m χ) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).symm
  let K : Set (Fin m → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-1) 1)
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  apply HasCompactSupport.of_support_subset_isCompact (hK.image e.continuous)
  intro x hx
  refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
  intro i _
  by_contra hi
  have hi' : 1 < |(e.symm x) i| := by
    apply lt_of_not_ge
    exact fun h => hi (abs_le.mp h)
  have hz : squaredDivisorTest m χ x = 0 := by
    unfold squaredDivisorTest cutoffTensor
    apply prod_eq_zero (mem_univ i)
    exact_mod_cast hχ _ hi'
  exact hx hz

theorem cutoffTensor_line_hasDerivAt {m : ℕ} (f : Fin m → ℝ → ℝ)
    (i : Fin m) (hf : Differentiable ℝ (f i)) (v : Fin m → ℝ) :
    HasDerivAt (fun t : ℝ => cutoffTensor f (fun q => v q + if q = i then t else 0))
      (((deriv (f i) (v i) : ℝ) : ℂ) * ∏ j ∈ univ.erase i, (f j (v j) : ℂ)) 0 := by
  let A : ℂ := ∏ j ∈ univ.erase i, (f j (v j) : ℂ)
  have he (t : ℝ) : cutoffTensor f (fun q => v q + if q = i then t else 0) =
      (f i (v i+t) : ℂ) * A := by
    unfold cutoffTensor A
    rw [← mul_prod_erase univ _ (mem_univ i)]
    simp only [eq_self, ite_true]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    simp [(mem_erase.mp hj).1]
  have hd : HasDerivAt (fun t : ℝ => f i (v i+t)) (deriv (f i) (v i)) 0 := by
    have h₀ : HasDerivAt (f i) (deriv (f i) (v i)) (v i + (0:ℝ)) := by
      simpa using (hf (v i)).hasDerivAt
    exact HasDerivAt.comp_const_add (v i) 0 h₀
  rw [funext he]
  exact hd.ofReal_comp.mul_const A

theorem negativeCoordinateDerivative_cutoffTensor {m : ℕ} (f : Fin m → ℝ → ℝ)
    (i : Fin m) (hf : Differentiable ℝ (f i)) :
    negativeCoordinateDerivative (cutoffTensor f) i =
      cutoffTensor (Function.update f i (fun t => -deriv (f i) t)) := by
  funext v
  unfold negativeCoordinateDerivative
  rw [(cutoffTensor_line_hasDerivAt f i hf v).deriv]
  unfold cutoffTensor
  rw [← mul_prod_erase univ _ (mem_univ i)]
  simp only [Function.update_self, Complex.ofReal_neg, neg_mul]
  congr 2
  refine prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (mem_erase.mp hj).1]

noncomputable def squaredCutoffEnergy (χ : ℝ → ℝ) : ℝ :=
  ∫ t : ℝ in Set.Ioi 0, (deriv χ t)^2

private theorem diagonalPairList_fin_one : diagonalPairList 1 = [(0, 1)] := by
  have h : (univ : Finset (Fin 1)) = {0} := by ext i; fin_cases i; simp
  rw [diagonalPairList, h, toList_singleton]
  rfl

/-- The two copies of one cutoff give the energy in Green and Tao's Lemma D.2. -/
theorem squaredDivisorTest_pair_kernel (χ : ℝ → ℝ) (hχ : Differentiable ℝ χ)
    (W : 𝓢((Fin 2 → ℝ), ℂ)) (hW : CorrelationDampedRep (squaredDivisorTest 2 χ) W) :
    (∫ y, W y * repeatedCoordinateKernel
      (Fin.append (fun _ : Fin 1 => (1:ℤ)) (fun _ : Fin 1 => 1)) y) =
      (squaredCutoffEnergy χ : ℂ) := by
  let f : Fin 2 → ℝ → ℝ := fun _ => χ
  let g := Function.update f (0 : Fin 2) (fun t => -deriv χ t)
  have hg : Differentiable ℝ (g (1 : Fin 2)) := by simp [g, f, hχ]
  have htest : (fun v : Fin 2 → ℝ => squaredDivisorTest 2 χ (WithLp.toLp 2 v)) = cutoffTensor f := rfl
  have hd : physicalPairDifferentiable (cutoffTensor f) (diagonalPairList 1) := by
    rw [diagonalPairList_fin_one]
    change (∀ v : Fin 2 → ℝ, DifferentiableAt ℝ
      (fun t : ℝ => cutoffTensor f (fun q => v q + if q = 0 then t else 0)) 0) ∧
      (∀ v : Fin 2 → ℝ, DifferentiableAt ℝ
        (fun t : ℝ => negativeCoordinateDerivative (cutoffTensor f) 0
          (fun q => v q + if q = 1 then t else 0)) 0) ∧ True
    refine ⟨fun v => (cutoffTensor_line_hasDerivAt f 0 hχ v).differentiableAt, ?_, trivial⟩
    intro v
    rw [negativeCoordinateDerivative_cutoffTensor f 0 hχ]
    exact (cutoffTensor_line_hasDerivAt g 1 hg v).differentiableAt
  have hd' : physicalPairDifferentiable (fun v : Fin 2 → ℝ => squaredDivisorTest 2 χ (WithLp.toLp 2 v))
      (diagonalPairList 1) := by simpa only [htest] using hd
  have h := diagonal_kernel_eq_physical (j := 1) (squaredDivisorTest 2 χ) W hW
    (fun _ : Fin 1 => (1 : ℤ)) (fun _ _ _ => Subsingleton.elim _ _) hd'
  rw [htest, diagonalPairList_fin_one] at h
  rw [h]
  simp only [physicalPairOperators, physicalPairOperator]
  rw [negativeCoordinateDerivative_cutoffTensor f 0 hχ,
    negativeCoordinateDerivative_cutoffTensor g 1 hg]
  rw [squaredCutoffEnergy, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with x
  simp [cutoffTensor, Fin.prod_univ_two, f, g, pow_two]

end Goldbach
