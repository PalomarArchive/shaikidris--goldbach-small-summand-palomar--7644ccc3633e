module
public import Goldbach.SquaredDivisorKernel
@[expose] public section

/-! # The two-pair Fourier coefficient of the squared divisor cutoff -/

namespace Goldbach

open Finset MeasureTheory PrimeShifts
open scoped SchwartzMap

private noncomputable def cutoffDerivativePair (χ : ℝ → ℝ) (u v : ℝ) : ℂ :=
  ∫ t : ℝ in Set.Ioi 0, ((deriv χ (u+t) * deriv χ (v+t) : ℝ) : ℂ)

private theorem cutoffDerivativePair_zero (χ : ℝ → ℝ) :
    cutoffDerivativePair χ 0 0 = (squaredCutoffEnergy χ : ℂ) := by
  unfold cutoffDerivativePair squaredCutoffEnergy
  rw [integral_complex_ofReal]
  simp [pow_two]

private theorem physicalPairOperator_cutoffTensor {m : ℕ} (χ : ℝ → ℝ) (hχ : Differentiable ℝ χ)
    (a b : Fin m) (hab : a ≠ b) (v : Fin m → ℝ) :
    physicalPairOperator (cutoffTensor (fun _ => χ)) a b v =
      cutoffDerivativePair χ (v a) (v b) *
        ∏ j ∈ (univ.erase a).erase b, (χ (v j) : ℂ) := by
  let f : Fin m → ℝ → ℝ := fun _ => χ
  let g := Function.update f a (fun t => -deriv χ t)
  have hg : g b = χ := by simp [g, f, hab.symm]
  unfold physicalPairOperator cutoffDerivativePair
  rw [negativeCoordinateDerivative_cutoffTensor f a hχ,
    negativeCoordinateDerivative_cutoffTensor g b (hg.symm ▸ hχ), ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with t
  let z (j : Fin m) := v j + (if j = a then t else 0) + (if j = b then t else 0)
  let q (j : Fin m) : ℂ := ((Function.update g b (fun u => -deriv (g b) u)) j (z j) : ℝ)
  change (∏ j, q j) = ((deriv χ (v a+t) * deriv χ (v b+t) : ℝ) : ℂ) *
    ∏ j ∈ (univ.erase a).erase b, (χ (v j) : ℂ)
  have hb : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm, mem_univ _⟩
  have ha' : q a = -((deriv χ (v a+t) : ℝ) : ℂ) := by simp [q, z, hab, g, f]
  have hb' : q b = -((deriv χ (v b+t) : ℝ) : ℂ) := by simp [q, z, hab.symm, hg]
  rw [← mul_prod_erase univ q (mem_univ a), ← mul_prod_erase (univ.erase a) q hb,
    ha', hb', ← mul_assoc, neg_mul_neg, Complex.ofReal_mul]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  have hjb := (mem_erase.mp hj).1
  have hja := (mem_erase.mp (mem_erase.mp hj).2).1
  simp [q, z, hjb, hja, g, f]

private theorem cutoffTranslate_hasDerivAt (χ : ℝ → ℝ) (hχ : Differentiable ℝ χ) (v : ℝ) :
    HasDerivAt (fun t : ℝ => (χ (v+t) : ℂ)) ((deriv χ v : ℝ) : ℂ) 0 := by
  have h₀ : HasDerivAt χ (deriv χ v) (v + (0:ℝ)) := by simpa using (hχ v).hasDerivAt
  exact (HasDerivAt.comp_const_add v 0 h₀).ofReal_comp

private theorem twoPairPhysicalEnergy (χ : ℝ → ℝ) (hχ : Differentiable ℝ χ)
    (a b c d : Fin 4) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (hda : d ≠ a) (hdb : d ≠ b) (hcd : c ≠ d)
    (hremain : (univ.erase a).erase b = {c,d}) :
    physicalPairDifferentiable (cutoffTensor (fun _ => χ)) [(a,b),(c,d)] ∧
    physicalPairOperators (cutoffTensor (fun _ => χ)) [(a,b),(c,d)] (fun _ => 0) =
      ((squaredCutoffEnergy χ : ℝ) : ℂ)^2 := by
  let f : Fin 4 → ℝ → ℝ := fun _ => χ
  let g := Function.update f a (fun t => -deriv χ t)
  let F := physicalPairOperator (cutoffTensor f) a b
  let K (v : Fin 4 → ℝ) := cutoffDerivativePair χ (v a) (v b)
  have hg : g b = χ := by simp [g, f, hab.symm]
  have hF (v : Fin 4 → ℝ) : F v = K v * (χ (v c) : ℂ) * (χ (v d) : ℂ) := by
    dsimp only [F, K, f]
    rw [physicalPairOperator_cutoffTensor χ hχ a b hab v, hremain]
    simp [hcd, mul_assoc]
  have hc (v : Fin 4 → ℝ) : HasDerivAt (fun t : ℝ => F (fun q => v q + if q = c then t else 0))
      (K v * ((deriv χ (v c) : ℝ) : ℂ) * (χ (v d) : ℂ)) 0 := by
    have hr (t : ℝ) : F (fun q => v q + if q = c then t else 0) =
        K v * (χ (v c+t) : ℂ) * (χ (v d) : ℂ) := by
      rw [hF]
      simp [K, hca.symm, hcb.symm, hcd.symm]
    rw [funext hr]
    exact ((cutoffTranslate_hasDerivAt χ hχ (v c)).const_mul (K v)).mul_const _
  have hNc (v : Fin 4 → ℝ) : negativeCoordinateDerivative F c v =
      -(K v * ((deriv χ (v c) : ℝ) : ℂ) * (χ (v d) : ℂ)) := by
    unfold negativeCoordinateDerivative
    rw [(hc v).deriv]
  have hd (v : Fin 4 → ℝ) : HasDerivAt
      (fun t : ℝ => negativeCoordinateDerivative F c (fun q => v q + if q = d then t else 0))
      (-(K v * ((deriv χ (v c) : ℝ) : ℂ) * ((deriv χ (v d) : ℝ) : ℂ))) 0 := by
    have hr (t : ℝ) : negativeCoordinateDerivative F c (fun q => v q + if q = d then t else 0) =
        -(K v * ((deriv χ (v c) : ℝ) : ℂ) * (χ (v d+t) : ℂ)) := by
      rw [hNc]
      simp [K, hda.symm, hdb.symm, hcd]
    rw [funext hr]
    exact ((cutoffTranslate_hasDerivAt χ hχ (v d)).const_mul
      (K v * ((deriv χ (v c) : ℝ) : ℂ))).neg
  constructor
  · change _ ∧ _ ∧ (∀ v : Fin 4 → ℝ, DifferentiableAt ℝ
      (fun t : ℝ => F (fun q => v q + if q = c then t else 0)) 0) ∧
      (∀ v : Fin 4 → ℝ, DifferentiableAt ℝ
        (fun t : ℝ => negativeCoordinateDerivative F c (fun q => v q + if q = d then t else 0)) 0) ∧ True
    refine ⟨fun v => (cutoffTensor_line_hasDerivAt f a hχ v).differentiableAt, ?_,
      fun v => (hc v).differentiableAt, fun v => (hd v).differentiableAt, trivial⟩
    intro v
    rw [negativeCoordinateDerivative_cutoffTensor f a hχ]
    exact (cutoffTensor_line_hasDerivAt g b (hg.symm ▸ hχ) v).differentiableAt
  · change physicalPairOperator F c d (fun _ => 0) = _
    have hNd (v : Fin 4 → ℝ) : negativeCoordinateDerivative (negativeCoordinateDerivative F c) d v =
        K v * ((deriv χ (v c) : ℝ) : ℂ) * ((deriv χ (v d) : ℝ) : ℂ) := by
      change -deriv (fun t : ℝ => negativeCoordinateDerivative F c
        (fun q => v q + if q = d then t else 0)) 0 = _
      rw [(hd v).deriv, neg_neg]
    unfold physicalPairOperator
    simp only [hNd]
    calc
      _ = ∫ t : ℝ in Set.Ioi 0, (squaredCutoffEnergy χ : ℂ) * (((deriv χ t)^2 : ℝ) : ℂ) := by
        apply integral_congr_ae
        filter_upwards with t
        simp [K, cutoffDerivativePair_zero, hca.symm, hcb.symm, hda.symm, hdb.symm, hcd, hcd.symm,
          pow_two, mul_assoc]
      _ = _ := by rw [integral_const_mul, integral_complex_ofReal, ← squaredCutoffEnergy, pow_two]

private theorem diagonalPairList_fin_two : diagonalPairList 2 = [(0,2),(1,3)] ∨
    diagonalPairList 2 = [(1,3),(0,2)] := by
  have hlen : (univ : Finset (Fin 2)).toList.length = 2 := by simp
  obtain ⟨i,j,hij⟩ := List.length_eq_two.mp hlen
  have hn := (univ : Finset (Fin 2)).nodup_toList
  rw [hij] at hn
  have hn' : i ≠ j := by simpa using hn
  fin_cases i <;> fin_cases j
  · contradiction
  · left
    rw [diagonalPairList, hij]
    decide
  · right
    rw [diagonalPairList, hij]
    decide
  · contradiction

/-- Two distinct translates each carry the same squared-cutoff energy. -/
theorem squaredDivisorTest_double_pair_kernel (χ : ℝ → ℝ) (hχ : Differentiable ℝ χ)
    (h : Fin 2 → ℤ) (hh : Function.Injective h)
    (W : 𝓢((Fin 4 → ℝ), ℂ)) (hW : CorrelationDampedRep (squaredDivisorTest 4 χ) W) :
    (∫ y, W y * repeatedCoordinateKernel (Fin.append h h) y) =
      ((squaredCutoffEnergy χ : ℝ) : ℂ)^2 := by
  have hpair : physicalPairDifferentiable (cutoffTensor (fun _ : Fin 4 => χ)) (diagonalPairList 2) ∧
      physicalPairOperators (cutoffTensor (fun _ : Fin 4 => χ)) (diagonalPairList 2) (fun _ => 0) =
        ((squaredCutoffEnergy χ : ℝ) : ℂ)^2 := by
    rcases diagonalPairList_fin_two with hp | hp
    · rw [hp]
      exact twoPairPhysicalEnergy χ hχ 0 2 1 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
    · rw [hp]
      exact twoPairPhysicalEnergy χ hχ 1 3 0 2 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
  exact (diagonal_kernel_eq_physical (j := 2) (squaredDivisorTest 4 χ) W hW h hh hpair.1).trans hpair.2

end Goldbach
