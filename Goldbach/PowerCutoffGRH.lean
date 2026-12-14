module
public import Goldbach.MangoldtRational
public import Goldbach.PeriodicUniformity
public import Goldbach.BackwardWindowGRH

@[expose] public section

/-! # The short model and all three power-cutoff limits from Dirichlet GRH -/

namespace Goldbach
open Filter PrimeShifts
open scoped Topology

theorem mangoldtModelU2Uniformity_grh (hg : DirichletGRH) :
    MangoldtModelU2Uniformity := by
  obtain ⟨C,hc,hp⟩ := mangoldt_periodic_discrepancy_grh hg
  exact mangoldtModelU2Uniformity_of_periodic hc hp

/-- On every prescribed three-quarter block, the power-cutoff pair
moment, exceptional fraction and mean-square approximation hold
throughout the open range 1/3 < η < 3/4 under Dirichlet GRH. -/
theorem goldbachSmallSummand_asymptotic_grh (hg : DirichletGRH)
    {η : ℝ} (hη : 1/3 < η) (hη' : η < 3/4) :
    Tendsto (fun X : ℝ => goldbachPairMoment X (X ^ (3/4:ℝ)) ⌊X ^ η⌋₊)
      atTop (𝓝 goldbachConst) ∧
    Tendsto (fun X : ℝ => (exceptionalEvenCount X (X ^ (3/4:ℝ)) ⌊X ^ η⌋₊ : ℝ) / X ^ (3/4:ℝ))
      atTop (𝓝 0) ∧
    Tendsto (fun X : ℝ =>
      blockL2Sq X (X ^ (3/4:ℝ)) fun n =>
        (Real.log X / ((oddPrimesUpTo ⌊X ^ η⌋₊).card : ℝ)) *
          (smallGoldbachCount ⌊X ^ η⌋₊ n : ℝ) - singularSeries n)
      atTop (𝓝 0) :=
  goldbachSmallSummand_asymptotic_grh_of_mangoldtModel hg hη hη'
    (mangoldtModelU2Uniformity_grh hg)

/-- The two limits and the open exponent range of Theorem 1.
Only the zero hypothesis is additional to the manuscript. -/
theorem goldbachTheoremOne_grh (hg : DirichletGRH)
    {η : ℝ} (hη : 37/100 < η) (hη' : η < 3/4) :
    Tendsto (fun X : ℝ => goldbachPairMoment X (X ^ (3/4:ℝ)) ⌊X ^ η⌋₊)
      atTop (𝓝 goldbachConst) ∧
    Tendsto (fun X : ℝ => (exceptionalEvenCount X (X ^ (3/4:ℝ)) ⌊X ^ η⌋₊ : ℝ) / X ^ (3/4:ℝ))
      atTop (𝓝 0) := by
  obtain ⟨hM,hE,_⟩ := goldbachSmallSummand_asymptotic_grh hg (η := η) (by linarith) hη'
  exact ⟨hM,hE⟩

end Goldbach
