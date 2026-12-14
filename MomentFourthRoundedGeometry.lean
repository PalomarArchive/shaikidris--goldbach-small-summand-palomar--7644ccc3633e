module
public import MomentFourthRounded
public import SmallRadiusGeometricCutoff
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The rounded four-block cutoff fits inside the rounded short interval and
meets the logarithmic hypotheses when 4ρ < σ < θ ≤ 1. -/
theorem rounded_four_interval_geometry (ρ σ θ : ℝ)
    (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ) (hστ : σ < θ) (hθ : θ ≤ 1) :
    ∀ᶠ L : ℝ in atTop,
      let N := ⌈Real.exp (ρ*L)⌉₊
      let X := ⌈Real.exp L⌉₊
      let Y := ⌊Real.exp (θ*L)⌋₊
      Real.exp (ρ*L) ≤ (N:ℝ) ∧ 2 ≤ N^4 ∧
      1 ≤ Real.log (((N^4:ℕ):ℝ)) ∧ 1 ≤ 2*L ∧
      Real.log (((N^4:ℕ):ℝ)) ≤ 2*L ∧ Real.log (X+Y) ≤ 2*L ∧ N^4 ≤ Y := by
  have hσ : 0 < σ := by linarith
  have hσ2 : σ < 2 := by linarith
  have hθpos : 0 < θ := by linarith
  have hr : 0 < (ρ+ρ)+(ρ+ρ) := by linarith
  filter_upwards [rounded_four_divisor_level_bounds ρ σ hρ hgap,
    rounded_exponential_source_conditions θ hθpos hθ,
    exponential_cutoff_log_conditions σ hσ hσ2,
    exponential_cutoff_below_interval σ θ hσ hστ,
    eventually_ge_atTop (2:ℝ), eventually_ge_atTop (1/((ρ+ρ)+(ρ+ρ)))] with L hn hs hg hi hL hthreshold
  let N := ⌈Real.exp (ρ*L)⌉₊
  let X := ⌈Real.exp L⌉₊
  let Y := ⌊Real.exp (θ*L)⌋₊
  let K := ⌈Real.exp (σ*L)⌉₊
  obtain ⟨hN,hlo,hup⟩ := hn
  obtain ⟨hX,hYX,hlogX,hY⟩ := hs
  obtain ⟨hK,hlogK,hL2,hlogKupper⟩ := hg
  have hsmall : N^4 ≤ K := by
    have hh := hup.trans (Nat.le_ceil (Real.exp (σ*L)))
    exact_mod_cast hh
  have hNY : N^4 ≤ Y := hsmall.trans (hi Y hY)
  have h4L : 1 ≤ ((ρ+ρ)+(ρ+ρ))*L := by
    have h := (div_le_iff₀ hr).mp hthreshold
    simpa only [mul_comm] using h
  have hexp : Real.exp 1 ≤ ((N^4:ℕ):ℝ) := (Real.exp_le_exp.mpr h4L).trans hlo
  have hN2 : 2 ≤ N^4 := by
    have h2 : (2:ℝ) ≤ Real.exp 1 := by have h := Real.add_one_le_exp (1:ℝ); linarith
    exact_mod_cast h2.trans hexp
  have hNlog : 1 ≤ Real.log (((N^4:ℕ):ℝ)) := by
    have h := Real.log_le_log (Real.exp_pos 1) hexp
    simpa using h
  have hNpos : (0:ℝ) < ((N^4:ℕ):ℝ) := by exact_mod_cast (show 0 < N^4 by omega)
  have hlogup := (Real.log_le_log hNpos (show (((N^4:ℕ):ℝ)) ≤ K by exact_mod_cast hsmall)).trans hlogKupper
  have hXreal : (2:ℝ) ≤ X := by exact_mod_cast hX
  have hYreal : (Y:ℝ) ≤ X := by exact_mod_cast hYX
  have htop : Real.log (X+Y) ≤ 2*L := by
    have hpos : (0:ℝ) < (X:ℝ)+(Y:ℝ) := by positivity
    have hh := Real.log_le_log hpos (show (X:ℝ)+(Y:ℝ) ≤ 2*(X:ℝ) by linarith)
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : (X:ℝ) ≠ 0)] at hh
    have hlog2 : Real.log (2:ℝ) ≤ 1 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
      linarith
    push_cast
    linarith
  exact ⟨hN,hN2,hNlog,hL2,hlogup,htop,hNY⟩

/-- The large-radius fourth-moment bound on the rounded prime interval,
conditional on its all-powers progression estimate. -/
theorem rounded_fourth_moment_radius_budget
    (M : ℕ) (w χ : ℝ → ℝ) (ρ σ θ B : ℝ)
    (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ) (hστ : σ < θ) (hθ : θ ≤ 1) (hB : 0 ≤ B)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ)
    (hD : ∀ᶠ L : ℝ in atTop, L^2 ≤ (D L:ℝ))
    (hbudget : ∀ᶠ L : ℝ in atTop,
      ((J L).card:ℝ) ≤ B*L / Real.log (Real.log ((D L:ℝ)/L)))
    (hshifts : ∀ᶠ L : ℝ in atTop,
      (∀ a ∈ J L, a ≠ 0) ∧ 1 ≤ D L ∧ (∀ a ∈ J L, |a| ≤ D L) ∧ (D L:ℝ) ≤ Real.exp L)
    (hBV : ∀ T : ℕ, ∃ C : ℝ, ∀ᶠ L : ℝ in atTop,
      let N := ⌈Real.exp (ρ*L)⌉₊
      let X := ⌈Real.exp L⌉₊
      let Y := ⌊Real.exp (θ*L)⌋₊
      let P := (Finset.Ioc X (X+Y)).filter Nat.Prime
      (∑ q ∈ squarefreeCorrelationModuli (N^4), maxReducedProgressionError P Y q) ≤
        C * ((Y:ℝ) / L^T)) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ L : ℝ in atTop,
      let X := ⌈Real.exp L⌉₊
      let Y := ⌊Real.exp (θ*L)⌋₊
      let P := (Finset.Ioc X (X+Y)).filter Nat.Prime
      |(∑ n ∈ P, Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^4) / (Y:ℝ)| ≤ H := by
  let N : ℝ → ℕ := fun L => ⌈Real.exp (ρ*L)⌉₊
  let X : ℝ → ℕ := fun L => ⌈Real.exp L⌉₊
  let Y : ℝ → ℕ := fun L => ⌊Real.exp (θ*L)⌋₊
  let P : ℝ → Finset ℕ := fun L => (Finset.Ioc (X L) (X L+Y L)).filter Nat.Prime
  have hθpos : 0 < θ := by linarith
  apply normalized_fourth_moment_radius_budget M w χ ρ B hρ hB hw hwcompact hχ hcut J D N X Y P hD hbudget ?_ hBV
  filter_upwards [hshifts, rounded_four_interval_geometry ρ σ θ hρ hgap hστ hθ,
    rounded_exponential_source_conditions θ hθpos hθ, eventually_gt_atTop (0:ℝ)] with L hs hg hr hL
  obtain ⟨hnz,hDpos,hsh,hDexp⟩ := hs
  obtain ⟨hN,hN2,hlogN,hL2,hlogz,htop,hNY⟩ := hg
  obtain ⟨_,hYX,_,_⟩ := hr
  have hp : ∀ p ∈ P L, p.Prime ∧ X L ≤ p ∧ p ≤ X L+Y L ∧ (N L)^4 < p := by
    intro p hp
    obtain ⟨hi,hprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hXp,hpend⟩ := Finset.mem_Ioc.mp hi
    exact ⟨hprime,hXp.le,hpend,lt_of_le_of_lt (hNY.trans hYX) hXp⟩
  have htarget : ∀ n ∈ P L, ∀ a ∈ J L, (n:ℤ)+a ≠ 0 := by
    intro n hn a ha
    have hnX : X L < n := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
    have hDX : (D L:ℝ) ≤ X L := hDexp.trans (Nat.le_ceil _)
    have hDn : D L < (n:ℤ) := by
      have hh : (D L:ℝ) < n := lt_of_le_of_lt hDX (by exact_mod_cast hnX)
      exact_mod_cast hh
    have ha := (abs_le.mp (hsh a ha)).1
    omega
  exact ⟨hnz,hDpos,hsh,hDexp,hL,hN,hN2,hlogN,hL2,hlogz,htop,hNY,hp,htarget⟩

#print axioms rounded_fourth_moment_radius_budget
#print axioms rounded_four_interval_geometry
end PrimeShifts
