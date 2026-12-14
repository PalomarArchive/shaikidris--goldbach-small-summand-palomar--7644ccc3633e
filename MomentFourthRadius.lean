module
public import MomentFourthBigO
public import MomentRadiusBudget
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The paper's large-radius budget gives both the class-size and linear
shift-count bounds needed for the fourth moment at the radius cutoff. -/
theorem fourth_radius_shift_budgets (D : ℝ → ℤ) (J : ℝ → Finset ℤ) (B : ℝ)
    (hB : 0 ≤ B) (hD : ∀ᶠ L : ℝ in atTop, L^2 ≤ (D L:ℝ))
    (hbudget : ∀ᶠ L : ℝ in atTop,
      ((J L).card:ℝ) ≤ B*L / Real.log (Real.log ((D L:ℝ)/L))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      ((J L).card:ℝ) * ((∏ p ∈ primeCutoff ⌊Real.log (D L:ℝ)/4⌋₊,
        (p:ℝ)/((p:ℝ)-1))/L) ≤ C ∧ ((J L).card:ℝ) ≤ C*L := by
  let R : ℝ → ℝ := fun L => (D L:ℝ)
  have hD' : ∀ᶠ L : ℝ in atTop, L^2 ≤ R L := hD
  obtain ⟨C,hC,hclass⟩ := radius_adjusted_class_size_bound R B hB hD'
  have hKt := radius_cutoff_tendsto R hD'
  refine ⟨max B C, le_trans hB (le_max_left _ _), ?_⟩
  filter_upwards [hD',hbudget,hclass,hKt.eventually_ge_atTop 3,
    eventually_ge_atTop (Real.exp 4)] with L hDL hb hc hK hL
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hL
  obtain ⟨_,hlog⟩ := radius_cutoff_log_le_budget L (R L) hL hDL
  have h3 : (3:ℝ) ≤ (⌊Real.log (R L)/4⌋₊:ℕ) := by exact_mod_cast hK
  have hlogK : 1 ≤ Real.log (⌊Real.log (R L)/4⌋₊:ℕ) := by
    have ht := Real.log_le_log (Real.exp_pos 1) (le_trans Real.exp_one_lt_three.le h3)
    simpa using ht
  have hden : 1 ≤ Real.log (Real.log (R L/L)) := hlogK.trans hlog
  have hlinear : ((J L).card:ℝ) ≤ B*L :=
    hb.trans (div_le_self (mul_nonneg hB hLpos.le) hden)
  exact ⟨(hc (J L) hb).trans (le_max_right _ _),
    hlinear.trans (mul_le_mul_of_nonneg_right (le_max_left B C) hLpos.le)⟩

/-- Large-radius fourth-moment bound under the paper's shift budget and an
explicit all-powers short-interval progression hypothesis. -/
theorem normalized_fourth_moment_radius_budget
    (M : ℕ) (w χ : ℝ → ℝ) (ρ B : ℝ) (hρ : 0 < ρ) (hB : 0 ≤ B)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (N X Y : ℝ → ℕ) (P : ℝ → Finset ℕ)
    (hD : ∀ᶠ L : ℝ in atTop, L^2 ≤ (D L:ℝ))
    (hbudget : ∀ᶠ L : ℝ in atTop,
      ((J L).card:ℝ) ≤ B*L / Real.log (Real.log ((D L:ℝ)/L)))
    (hdata : ∀ᶠ L : ℝ in atTop,
      (∀ a ∈ J L, a ≠ 0) ∧ 1 ≤ D L ∧ (∀ a ∈ J L, |a| ≤ D L) ∧ (D L:ℝ) ≤ Real.exp L ∧
      0 < L ∧ Real.exp (ρ*L) ≤ N L ∧
      2 ≤ (N L)^4 ∧ 1 ≤ Real.log (((N L)^4:ℕ):ℝ) ∧ 1 ≤ 2*L ∧
      Real.log (((N L)^4:ℕ):ℝ) ≤ 2*L ∧ Real.log (X L+Y L) ≤ 2*L ∧ (N L)^4 ≤ Y L ∧
      (∀ p ∈ P L, p.Prime ∧ X L ≤ p ∧ p ≤ X L+Y L ∧ (N L)^4 < p) ∧
      (∀ n ∈ P L, ∀ a ∈ J L, (n:ℤ)+a ≠ 0))
    (hBV : ∀ T : ℕ, ∃ C : ℝ, ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli ((N L)^4), maxReducedProgressionError (P L) (Y L) q) ≤
        C * ((Y L:ℝ) / L^T)) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ L : ℝ in atTop,
      |(∑ n ∈ P L, Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^4) / (Y L:ℝ)| ≤ H := by
  let R : ℝ → ℝ := fun L => (D L:ℝ)
  let K : ℝ → ℕ := fun L => ⌊Real.log (R L)/4⌋₊
  have hD' : ∀ᶠ L : ℝ in atTop, L^2 ≤ R L := hD
  have hK := radius_cutoff_tendsto R hD'
  obtain ⟨C,hC,hsize⟩ := fourth_radius_shift_budgets D J B hB hD hbudget
  apply normalized_fourth_moment_of_bigO_savings M w χ ρ 16 C hρ (by norm_num) hC hw hwcompact hχ hcut
    J D K N X Y P ?_ hBV
  filter_upwards [hdata,hD',hsize,hK.eventually_ge_atTop 3,eventually_ge_atTop (Real.exp 4)] with L hd hDL hs hK3 hL
  rcases hd with ⟨hnz,hDpos,hsh,hDexp,hLpos,hN,hN2,hlogN,hz,hlogz,htop,hNY,hP,htarget⟩
  obtain ⟨hclass,hlinear⟩ := hs
  have h3 : (3:ℝ) ≤ (K L:ℕ) := by exact_mod_cast hK3
  have hlogK : 1 ≤ Real.log (K L) := by
    have ht := Real.log_le_log (Real.exp_pos 1) (le_trans Real.exp_one_lt_three.le h3)
    simpa using ht
  have hscale := radius_cutoff_controls_discriminant L (R L) hL hDL
  exact ⟨hnz,hDpos,hsh,hDexp,hK3,hlogK,hscale,hclass,hlinear,hLpos,hN,hN2,hlogN,hz,hlogz,htop,hNY,hP,htarget⟩

#print axioms normalized_fourth_moment_radius_budget
#print axioms fourth_radius_shift_budgets
end PrimeShifts
