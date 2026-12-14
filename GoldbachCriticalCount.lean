module
public import PNTDyadic
public import Mathlib.NumberTheory.PrimeCounting
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter Asymptotics
open scoped Topology

/-- Prime-count upper bound at the critical L log L scale, together with
its inclusion in the manuscript's L² summand radius. -/
theorem critical_cutoff_prime_count (A : ℝ) (hA : 0 < A) :
    ∀ᶠ L : ℝ in atTop,
      let U := A*L*Real.log L
      U ≤ L^2 ∧ (Nat.primeCounting ⌊U⌋₊ : ℝ) ≤ (2*A)*L := by
  have hpnt : Tendsto
      (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x/Real.log x)) atTop (𝓝 1) := by
    apply (isEquivalent_iff_tendsto_one ?_).mp pi_alt'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    exact div_ne_zero (ne_of_gt (by linarith)) (ne_of_gt (Real.log_pos hx))
  have hnear : ∀ᶠ x : ℝ in atTop,
      (Nat.primeCounting ⌊x⌋₊ : ℝ)/(x/Real.log x) < 2 :=
    hpnt.eventually (Iio_mem_nhds (by norm_num))
  have hlogdiv : Tendsto (fun L : ℝ => Real.log L/L) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have hsmall : ∀ᶠ L : ℝ in atTop, Real.log L/L < 1/A :=
    hlogdiv.eventually (Iio_mem_nhds (by positivity))
  have hlarge : ∀ᶠ L : ℝ in atTop, 2 ≤ L ∧ 1/A ≤ Real.log L :=
    (eventually_ge_atTop (2:ℝ)).and (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1/A)))
  have hU : Tendsto (fun L : ℝ => A*L*Real.log L) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ tendsto_id
    filter_upwards [hlarge] with L h
    have hmul : 1 ≤ A*Real.log L := by
      have := mul_le_mul_of_nonneg_left h.2 hA.le
      simpa [hA.ne'] using this
    change L ≤ A*L*Real.log L
    nlinarith
  filter_upwards [hlarge,hsmall,hU.eventually hnear] with L hl hs hn
  let U := A*L*Real.log L
  have hL : 0 < L := by linarith [hl.1]
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith [hl.1])
  have hmul : 1 ≤ A*Real.log L := by
    have := mul_le_mul_of_nonneg_left hl.2 hA.le
    simpa [hA.ne'] using this
  have hUL : L ≤ U := by dsimp [U]; nlinarith
  have hUpos : 0 < U := lt_of_lt_of_le hL hUL
  have hlogU : 0 < Real.log U := Real.log_pos (by linarith [hl.1,hUL])
  have hlogcmp : Real.log L ≤ Real.log U := Real.log_le_log hL hUL
  have hUupper : U ≤ L^2 := by
    have hh := (div_lt_iff₀ hL).mp hs
    have hh' := mul_lt_mul_of_pos_left hh hA
    have hcancel : A*(1/A*L) = L := by field_simp
    rw [hcancel] at hh'
    dsimp [U]
    nlinarith
  have hratio : U/Real.log U ≤ A*L := by
    apply (div_le_iff₀ hlogU).2
    dsimp [U]
    nlinarith [mul_nonneg (mul_nonneg hA.le hL.le) (sub_nonneg.mpr hlogcmp)]
  have hmain : 0 < U/Real.log U := div_pos hUpos hlogU
  have hcount : (Nat.primeCounting ⌊U⌋₊ : ℝ) ≤ 2*(U/Real.log U) :=
    le_of_lt ((div_lt_iff₀ hmain).mp hn)
  exact ⟨hUupper,by nlinarith⟩

#print axioms critical_cutoff_prime_count
end GoldbachEvenClasses
