module
public import MomentMarkedDerivative
public import MomentTailDerivative
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
@[expose] public section
namespace PrimeShifts
open MeasureTheory Set Filter
open scoped Topology ContDiff SchwartzMap

/-- A smooth compactly supported marker is the upper cumulative of its
negative derivative. -/
theorem marker_eq_negative_deriv_cumulative (G : ℝ → ℝ)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (v : Fin 1 → ℝ) :
    orthantCumulative (fun u : Fin 1 → ℝ => -deriv G (u 0)) v = G (v 0) := by
  have hv : v = fun _ => v 0 := by funext i; fin_cases i; rfl
  rw [hv]
  calc
    orthantCumulative (fun u : Fin 1 → ℝ => -deriv G (u 0)) (fun _ => v 0) =
        ∫ x in Set.Ici (v 0), -deriv G x :=
      orthantCumulative_fin_one_eq_tail (fun t => -deriv G t) (v 0)
    _ = G (v 0) := by
      rw [integral_Ici_eq_integral_Ioi, integral_neg]
      rw [hGc.integral_Ioi_deriv_eq (hG.of_le (by simp))]
      simp


/-- Marker densities are continuous and compact on one-coordinate space. -/
theorem marker_derivative_regular (G : ℝ → ℝ)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) :
    Continuous (fun u : Fin 1 → ℝ => -deriv G (u 0)) ∧
      HasCompactSupport (fun u : Fin 1 → ℝ => -deriv G (u 0)) := by
  have hd : Continuous (fun x => -deriv G x) := (hG.continuous_deriv (by simp)).neg
  have hdc : HasCompactSupport (fun x => -deriv G x) := hGc.deriv.neg
  constructor
  · exact hd.comp (continuous_apply 0)
  · let K : Set (Fin 1 → ℝ) := (fun x : ℝ => fun _ : Fin 1 => x) '' tsupport (fun x => -deriv G x)
    have hc : Continuous (fun x : ℝ => fun _ : Fin 1 => x) := by
      apply continuous_pi
      intro i
      exact continuous_id
    have hK : IsCompact K := hdc.image hc
    apply HasCompactSupport.intro hK
    intro t ht
    by_contra hn
    apply ht
    refine ⟨t 0,subset_tsupport _ hn,?_⟩
    funext i
    fin_cases i
    rfl

/-- The complete marked derivative separates into the two marker derivatives
and the full density of the remaining block. -/
theorem marked_cumulative_all_derivatives {n : ℕ} (G : ℝ → ℝ)
    (H : (Fin n → ℝ) → ℝ)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (hH : Continuous H) (hHc : HasCompactSupport H)
    (v : Fin ((1+1)+n) → ℝ) :
    allNegativeCoordinates ((1+1)+n) (fun u =>
      ((G (u (Fin.castAdd n (0 : Fin (1+1)))) *
        G (u (Fin.castAdd n (1 : Fin (1+1)))) *
        orthantCumulative H (fun q => u (Fin.natAdd (1+1) q)) : ℝ) : ℂ)) v =
      ((-deriv G (v (Fin.castAdd n (0 : Fin (1+1)))) *
        -deriv G (v (Fin.castAdd n (1 : Fin (1+1)))) *
        H (fun q => v (Fin.natAdd (1+1) q)) : ℝ) : ℂ) := by
  let D : (Fin 1 → ℝ) → ℝ := fun u => -deriv G (u 0)
  have hd := marker_derivative_regular G hG hGc
  have hm := orthantTensor_regular D D hd.1 hd.1 hd.2 hd.2
  have h := orthantTensor_all_derivatives (orthantTensor D D) H hm.1 hH hm.2 hHc v
  have he : (fun u : Fin ((1+1)+n) → ℝ =>
      ((G (u (Fin.castAdd n (0 : Fin (1+1)))) *
        G (u (Fin.castAdd n (1 : Fin (1+1)))) *
        orthantCumulative H (fun q => u (Fin.natAdd (1+1) q)) : ℝ) : ℂ)) =
      (fun u => (orthantCumulative (orthantTensor (orthantTensor D D) H) u : ℂ)) := by
    funext u
    rw [orthantCumulative_tensor, orthantCumulative_tensor]
    simp only [D, marker_eq_negative_deriv_cumulative G hG hGc]
    rfl
  rw [he]
  simpa [orthantTensor,D] using h

/-- The marked mixed cumulative differentiates to the marker derivative
product times the two deleted-test densities. -/
theorem marked_deleted_all_derivatives {j : ℕ} (G : ℝ → ℝ)
    (f : (Fin j → ℝ) → ℝ) (g : (Fin (j+1) → ℝ) → ℝ)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (v : Fin ((1+1)+(j+j)) → ℝ) :
    allNegativeCoordinates ((1+1)+(j+j)) (fun u =>
      ((G (u (Fin.castAdd (j+j) (0 : Fin (1+1)))) *
        G (u (Fin.castAdd (j+j) (1 : Fin (1+1)))) *
        ((orthantCumulative f (fun q => u (Fin.natAdd (1+1) (Fin.castAdd j q))) +
          orthantCumulative g (Fin.snoc (fun q => u (Fin.natAdd (1+1) (Fin.castAdd j q))) 0)) *
         (orthantCumulative f (fun q => u (Fin.natAdd (1+1) (Fin.natAdd j q))) +
          orthantCumulative g (Fin.snoc (fun q => u (Fin.natAdd (1+1) (Fin.natAdd j q))) 0))) : ℝ) : ℂ)) v =
      ((-deriv G (v (Fin.castAdd (j+j) (0 : Fin (1+1)))) *
        -deriv G (v (Fin.castAdd (j+j) (1 : Fin (1+1)))) *
        ((f (fun q => v (Fin.natAdd (1+1) (Fin.castAdd j q))) +
          ∫ x in Set.Ici (0:ℝ), g (Fin.snoc (fun q => v (Fin.natAdd (1+1) (Fin.castAdd j q))) x)) *
         (f (fun q => v (Fin.natAdd (1+1) (Fin.natAdd j q))) +
          ∫ x in Set.Ici (0:ℝ), g (Fin.snoc (fun q => v (Fin.natAdd (1+1) (Fin.natAdd j q))) x))) : ℝ) : ℂ) := by
  let D : (Fin j → ℝ) → ℝ := fun z => f z + ∫ x in Set.Ici (0:ℝ), g (Fin.snoc z x)
  obtain ⟨hm,hmc⟩ := positive_snoc_marginal_continuous_compact g hg hgc
  have hD : Continuous D := hf.add hm
  have hDc : HasCompactSupport D := hfc.add hmc
  have hP := orthantTensor_regular D D hD hD hDc hDc
  have heD : ∀ u, orthantCumulative f u + orthantCumulative g (Fin.snoc u 0) = orthantCumulative D u :=
    deleted_cumulative_eq_cumulative_sum f g (hf.integrable_of_hasCompactSupport hfc) (hg.integrable_of_hasCompactSupport hgc)
  have he : (fun u : Fin ((1+1)+(j+j)) → ℝ =>
      ((G (u (Fin.castAdd (j+j) (0 : Fin (1+1)))) *
        G (u (Fin.castAdd (j+j) (1 : Fin (1+1)))) *
        ((orthantCumulative f (fun q => u (Fin.natAdd (1+1) (Fin.castAdd j q))) +
          orthantCumulative g (Fin.snoc (fun q => u (Fin.natAdd (1+1) (Fin.castAdd j q))) 0)) *
         (orthantCumulative f (fun q => u (Fin.natAdd (1+1) (Fin.natAdd j q))) +
          orthantCumulative g (Fin.snoc (fun q => u (Fin.natAdd (1+1) (Fin.natAdd j q))) 0))) : ℝ) : ℂ)) =
      (fun u => ((G (u (Fin.castAdd (j+j) (0 : Fin (1+1)))) *
        G (u (Fin.castAdd (j+j) (1 : Fin (1+1)))) *
        orthantCumulative (orthantTensor D D) (fun q => u (Fin.natAdd (1+1) q)) : ℝ) : ℂ)) := by
    funext u
    rw [orthantCumulative_tensor, heD, heD]
  rw [he]
  simpa [orthantTensor,D] using marked_cumulative_all_derivatives G (orthantTensor D D) hG hGc hP.1 hP.2 v

/-- A smooth Fourier extension agreeing with the marked deleted cumulative
has its marked pair derivative equal to the explicit density at positive points. -/
theorem marked_deleted_pair_derivative {j : ℕ}
    (G : ℝ → ℝ) (f : (Fin j → ℝ) → ℝ) (g : (Fin (j+1) → ℝ) → ℝ)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (F : (Fin ((1+1)+(j+j)) → ℝ) → ℂ)
    (W : 𝓢((Fin ((1+1)+(j+j)) → ℝ), ℂ))
    (hF : ContDiff ℝ ∞ F) (hrep : fourierPhaseEval W = physicalDamp F)
    (hmatch : ∀ u, (∀ q, 0 < u q) → F u =
      ((G (u (Fin.castAdd (j+j) (0 : Fin (1+1)))) *
        G (u (Fin.castAdd (j+j) (1 : Fin (1+1)))) *
        ((orthantCumulative f (fun q => u (Fin.natAdd (1+1) (Fin.castAdd j q))) +
          orthantCumulative g (Fin.snoc (fun q => u (Fin.natAdd (1+1) (Fin.castAdd j q))) 0)) *
         (orthantCumulative f (fun q => u (Fin.natAdd (1+1) (Fin.natAdd j q))) +
          orthantCumulative g (Fin.snoc (fun q => u (Fin.natAdd (1+1) (Fin.natAdd j q))) 0))) : ℝ) : ℂ))
    (v : Fin ((1+1)+(j+j)) → ℝ) (hv : ∀ q, 0 < v q) :
    pairDerivativeChain F (markedDiagonalPairList j) v =
      ((-deriv G (v (Fin.castAdd (j+j) (0 : Fin (1+1)))) *
        -deriv G (v (Fin.castAdd (j+j) (1 : Fin (1+1)))) *
        ((f (fun q => v (Fin.natAdd (1+1) (Fin.castAdd j q))) +
          ∫ x in Set.Ici (0:ℝ), g (Fin.snoc (fun q => v (Fin.natAdd (1+1) (Fin.castAdd j q))) x)) *
         (f (fun q => v (Fin.natAdd (1+1) (Fin.natAdd j q))) +
          ∫ x in Set.Ici (0:ℝ), g (Fin.snoc (fun q => v (Fin.natAdd (1+1) (Fin.natAdd j q))) x))) : ℝ) : ℂ) := by
  rw [marked_pair_derivative_all F W hF hrep v, ← negativeDerivativeList_finRange_eq_all]
  rw [negativeDerivativeList_congr_positive F _ hmatch _ v hv, negativeDerivativeList_finRange_eq_all]
  exact marked_deleted_all_derivatives G f g hG hGc hf hfc hg hgc v

#print axioms marked_deleted_pair_derivative
#print axioms marked_deleted_all_derivatives
#print axioms marker_eq_negative_deriv_cumulative
#print axioms marked_cumulative_all_derivatives
end PrimeShifts
