module
public import Goldbach.ArbitraryBlocks
public import Goldbach.RealGeometry
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter PrimeShifts
open scoped Topology

/-- Positive fraction of even integer endpoints on every sufficiently large
real block in the manuscript range, uniformly over the original lists. -/
theorem real_block_even_fraction (θ C : ℝ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hC : 0 ≤ C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ x : ℝ in atTop, ∀ y : ℝ,
      Real.exp (θ*Real.log x) ≤ y → y ≤ x →
      ∀ P : Finset ℕ,
        (∀ p ∈ P, p ≤ ⌊(Real.log x)^2⌋₊ ∧ p % 2 = 1) → (P.card:ℝ) ≤ C*Real.log x →
        let B := Finset.Ioc ⌊x⌋₊ ⌊x+y⌋₊
        let E := B.filter (fun n => n % 2 = 0)
        ε ≤ (((E.filter (fun n => ∀ p ∈ P, ¬ (n-p).Prime)).card:ℝ)/(E.card:ℝ)) := by
  classical
  obtain ⟨ε,hε,hobs⟩ := arbitrary_block_original_obstruction (θ/4) C
    (by positivity) (by linarith) hC
  obtain ⟨N,hN⟩ := eventually_atTop.mp hobs
  refine ⟨ε/4,by positivity,?_⟩
  filter_upwards [real_block_integer_subinterval θ hθ,
    eventually_ge_atTop (N:ℝ), eventually_ge_atTop (2:ℝ)] with x hgeom hNreal hx
  intro y hy hyx P hP hcard
  let a := ⌈x⌉₊
  let b := ⌊y⌋₊ - 2
  let B := Finset.Ioc ⌊x⌋₊ ⌊x+y⌋₊
  let E := B.filter (fun n => n % 2 = 0)
  let G := E.filter (fun n => ∀ p ∈ P, ¬ (n-p).Prime)
  obtain ⟨haLo,hab,hba,hbhalf,hblow⟩ := hgeom y hy hyx
  have hapos : (0:ℝ) < a := by linarith
  have haN : N ≤ a := by
    have : (N:ℝ) ≤ (a:ℝ) := le_trans hNreal haLo
    exact_mod_cast this
  have hlog : Real.log x ≤ Real.log (a:ℝ) := Real.log_le_log (by linarith) haLo
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hfloor : ⌊(Real.log x)^2⌋₊ ≤ ⌊(Real.log (a:ℝ))^2⌋₊ := by
    apply Nat.floor_mono
    nlinarith
  have hPa : ∀ p ∈ P, p ≤ ⌊(Real.log (a:ℝ))^2⌋₊ ∧ p % 2 = 1 := by
    intro p hp
    exact ⟨le_trans (hP p hp).1 hfloor,(hP p hp).2⟩
  have hcarda : (P.card:ℝ) ≤ C*Real.log (a:ℝ) :=
    le_trans hcard (mul_le_mul_of_nonneg_left hlog hC)
  have hcount := hN a haN b hba hblow P hPa hcarda
  have hstart : ⌊x⌋₊ ≤ a := Nat.floor_le_ceil x
  have hend : a+b ≤ ⌊x+y⌋₊ := by
    apply Nat.le_floor
    simpa only [Nat.cast_add] using hab
  have hsub : (Finset.Ioc a (a+b)).filter (fun n => n % 2 = 0 ∧ ∀ p ∈ P, ¬ (n-p).Prime) ⊆ G := by
    intro n hn
    obtain ⟨hnI,hneven,hnP⟩ := Finset.mem_filter.mp hn
    have hnI' := Finset.mem_Ioc.mp hnI
    have hnB : n ∈ B := Finset.mem_Ioc.mpr ⟨lt_of_le_of_lt hstart hnI'.1,le_trans hnI'.2 hend⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hnB,hneven⟩,hnP⟩
  have hG : ε*(b:ℝ) ≤ (G.card:ℝ) :=
    le_trans hcount (by exact_mod_cast Finset.card_le_card hsub)
  have hy1 : 1 ≤ y := by
    have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have : (1:ℝ) ≤ Real.exp (θ*Real.log x) := by
      simpa using Real.exp_le_exp.mpr (show (0:ℝ) ≤ θ*Real.log x by positivity)
    exact le_trans this hy
  have hBupper : (B.card:ℝ) ≤ y+1 := by
    have hfloorle : ⌊x⌋₊ ≤ ⌊x+y⌋₊ := Nat.floor_mono (by linarith)
    have hb : B.card = ⌊x+y⌋₊-⌊x⌋₊ := by simp [B]
    rw [hb, Nat.cast_sub hfloorle]
    have hleft := Nat.floor_le (show 0 ≤ x+y by linarith)
    have hright := Nat.lt_floor_add_one x
    linarith
  have hEupper : (E.card:ℝ) ≤ 2*y := by
    have hh : (E.card:ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ B)
    linarith
  have hGE : (G.card:ℝ) ≤ E.card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ E)
  have hypos : 0 < y := by linarith
  have hEpos : (0:ℝ) < E.card := by nlinarith
  apply (le_div_iff₀ hEpos).2
  have hmult := mul_le_mul_of_nonneg_left hEupper (show 0 ≤ ε/4 by positivity)
  nlinarith

#print axioms real_block_even_fraction
end GoldbachEvenClasses
