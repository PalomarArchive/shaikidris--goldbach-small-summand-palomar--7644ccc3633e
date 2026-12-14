module
public import SmallRadiusUniformMoment
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Uniform convergence over nonempty finite sets implies convergence of
normalized averages, even when their cardinalities grow. -/
theorem uniform_finite_average_tendsto {α β : Type*}
    (F : Filter α) (C : α → Finset β) (f : α → β → ℝ)
    (hne : ∀ᶠ x in F, (C x).Nonempty)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in F, ∀ b ∈ C x, |f x b| < ε) :
    Tendsto (fun x => (∑ b ∈ C x, f x b) / ((C x).card:ℝ)) F (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hne, hu (ε/2) (by positivity)] with x hn hs
  have hc : (0:ℝ) < (C x).card := by exact_mod_cast Finset.card_pos.mpr hn
  have habs : |∑ b ∈ C x, f x b| ≤ ((C x).card:ℝ)*(ε/2) := by
    calc |∑ b ∈ C x, f x b| ≤ ∑ b ∈ C x, |f x b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b ∈ C x, ε/2 := Finset.sum_le_sum (fun b hb => (hs b hb).le)
      _ = ((C x).card:ℝ)*(ε/2) := by simp
  have hd : |(∑ b ∈ C x, f x b) / ((C x).card:ℝ)| ≤ ε/2 := by
    rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
    nlinarith
  simpa [Metric.mem_ball, Real.dist_eq, abs_div, abs_of_pos hc] using (lt_of_le_of_lt hd (show ε/2 < ε by linarith))

#print axioms uniform_finite_average_tendsto
end PrimeShifts
