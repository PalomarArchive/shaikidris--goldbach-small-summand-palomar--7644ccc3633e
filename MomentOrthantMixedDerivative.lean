module
public import MomentOrthantSliceIteration
public import MomentPhysicalOperators
@[expose] public section
namespace PrimeShifts
open MeasureTheory Set Filter
open scoped Topology

/-- The real orthant cumulative is its restricted set integral. -/
theorem orthantCumulative_eq_setIntegral {n : ℕ} (f : (Fin n → ℝ) → ℝ) (v : Fin n → ℝ) :
    orthantCumulative f v = ∫ u in Set.Ici v, f u := by
  unfold orthantCumulative
  rw [← MeasureTheory.integral_indicator measurableSet_Ici]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with u
  simp only [Set.indicator_apply, Set.mem_Ici, Pi.le_def]

/-- One negative coordinate derivative of the complexified cumulative test
is the cumulative test of the fixed-coordinate slice. -/
theorem complex_orthant_negative_derivative {n : ℕ}
    (f : (Fin (n+1) → ℝ) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (v : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    negativeCoordinateDerivative (fun u => (orthantCumulative f u : ℂ)) i v =
      (orthantCumulative (fun z => f (i.insertNth (v i) z)) (v ∘ i.succAbove) : ℂ) := by
  have hd := orthantCumulative_coordinate_deriv f hf hfc v i
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hd
  have hc' : HasDerivAt (fun t : ℝ =>
      (orthantCumulative f (fun q => v q + if q = i then t else 0) : ℂ))
      (-((∫ z in Set.Ici (v ∘ i.succAbove), f (i.insertNth (v i) z) : ℝ) : ℂ)) 0 := by
    simpa [Function.comp_def] using hc
  unfold negativeCoordinateDerivative
  rw [hc'.deriv, orthantCumulative_eq_setIntegral]
  simp

/-- Two distinct negative coordinate derivatives produce the orthant
cumulative of the twice-fixed integrand. -/
theorem complex_orthant_two_negative_derivatives {n : ℕ}
    (f : (Fin (n+2) → ℝ) → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f)
    (v : Fin (n+2) → ℝ) (i : Fin (n+2)) (k : Fin (n+1)) :
    negativeCoordinateDerivative
      (negativeCoordinateDerivative (fun u => (orthantCumulative f u : ℂ)) i)
      (i.succAbove k) v =
    (orthantCumulative
      (fun z => f (i.insertNth (v i) (k.insertNth (v (i.succAbove k)) z)))
      ((v ∘ i.succAbove) ∘ k.succAbove) : ℂ) := by
  classical
  have he : negativeCoordinateDerivative (fun u => (orthantCumulative f u : ℂ)) i =
      fun u => (orthantCumulative (fun z => f (i.insertNth (u i) z)) (u ∘ i.succAbove) : ℂ) := by
    funext u
    exact complex_orthant_negative_derivative f hf hfc u i
  rw [he]
  let v' : Fin (n+1) → ℝ := v ∘ i.succAbove
  have hslice := orthant_fixed_coordinate_regular f hf hfc i (v i)
  have hd := orthantCumulative_coordinate_deriv (fun z => f (i.insertNth (v i) z))
    hslice.1 hslice.2 v' k
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hd
  have hline : (fun t : ℝ =>
      (orthantCumulative (fun z => f (i.insertNth ((fun q => v q + if q = i.succAbove k then t else 0) i) z))
        ((fun q => v q + if q = i.succAbove k then t else 0) ∘ i.succAbove) : ℂ)) =
      (fun t : ℝ => (orthantCumulative (fun z => f (i.insertNth (v i) z))
        (fun q => v' q + if q = k then t else 0) : ℂ)) := by
    funext t
    congr 2
    · simp
    · funext q
      simp [v']
  unfold negativeCoordinateDerivative
  rw [hline]
  have hc' : HasDerivAt (fun t : ℝ => (orthantCumulative (fun z => f (i.insertNth (v i) z))
      (fun q => v' q + if q = k then t else 0) : ℂ))
      (-((∫ z in Set.Ici (v' ∘ k.succAbove),
        f (i.insertNth (v i) (k.insertNth (v' k) z)) : ℝ) : ℂ)) 0 := by
    simpa [Function.comp_def] using hc
  rw [hc'.deriv, orthantCumulative_eq_setIntegral]
  simp [v']

#print axioms complex_orthant_two_negative_derivatives
end PrimeShifts
