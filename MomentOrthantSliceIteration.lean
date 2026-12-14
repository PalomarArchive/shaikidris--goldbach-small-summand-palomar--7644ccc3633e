module
public import MomentMarginalRegularity
@[expose] public section
namespace PrimeShifts
open MeasureTheory Set
open scoped Topology

/-- Fixing any one coordinate preserves continuity and compact support in
all remaining coordinates. -/
theorem orthant_fixed_coordinate_regular {n : ℕ} (f : (Fin (n+1) → ℝ) → ℝ)
    (hf : Continuous f) (hfc : HasCompactSupport f) (i : Fin (n+1)) (x : ℝ) :
    Continuous (fun z : Fin n → ℝ => f (i.insertNth x z)) ∧
    HasCompactSupport (fun z : Fin n → ℝ => f (i.insertNth x z)) := by
  classical
  have hins : Continuous (fun z : Fin n → ℝ => (i.insertNth x z : Fin (n+1) → ℝ)) :=
    Continuous.finInsertNth (A := fun _ : Fin (n+1) => ℝ) i
      (f := fun _ : Fin n → ℝ => x) (g := fun z : Fin n → ℝ => z)
      continuous_const continuous_id
  let proj : (Fin (n+1) → ℝ) → (Fin n → ℝ) := fun u => u ∘ i.succAbove
  have hproj : Continuous proj := by
    apply continuous_pi
    intro q
    exact continuous_apply (i.succAbove q)
  let K : Set (Fin n → ℝ) := proj '' tsupport f
  have hK : IsCompact K := hfc.image hproj
  refine ⟨hf.comp hins, HasCompactSupport.intro hK ?_⟩
  intro z hz
  by_contra hn
  apply hz
  refine ⟨i.insertNth x z, subset_tsupport f hn, ?_⟩
  funext q
  simp [proj, Fin.insertNth_apply_succAbove]

/-- After fixing a first coordinate, the cumulative integral over the other
coordinates again has the face derivative needed for iterative elimination. -/
theorem orthant_marginal_next_deriv {n : ℕ} (f : (Fin (n+2) → ℝ) → ℝ)
    (hf : Continuous f) (hfc : HasCompactSupport f) (i : Fin (n+2)) (x : ℝ)
    (v : Fin (n+1) → ℝ) (k : Fin (n+1)) :
    HasDerivAt (fun t : ℝ => orthantCumulative (fun z => f (i.insertNth x z))
      (fun q => v q + if q = k then t else 0))
      (-(∫ z in Set.Ici (v ∘ k.succAbove), f (i.insertNth x (k.insertNth (v k) z)))) 0 := by
  obtain ⟨hc, hcompact⟩ := orthant_fixed_coordinate_regular f hf hfc i x
  exact orthantCumulative_coordinate_deriv _ hc hcompact v k

#print axioms orthant_fixed_coordinate_regular
#print axioms orthant_marginal_next_deriv
end PrimeShifts
