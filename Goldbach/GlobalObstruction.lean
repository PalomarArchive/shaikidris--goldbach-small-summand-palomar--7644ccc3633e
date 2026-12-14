module
public import Goldbach.EvenObstruction
public import Goldbach.GlobalAverage
public import Goldbach.ActualDivisorCounting
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter PrimeShifts
open scoped Topology

/-- A positive fraction of the whole manuscript block consists of even
endpoints with no prime complement from any admissible original list. -/
theorem manuscript_global_original_obstruction (σ σ₁ θ τ ρ C : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hgap : (ρ+ρ)+(ρ+ρ) < σ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ L : ℝ in atTop,
      let H := ⌊L^2*Real.log L⌋₊
      let X := ⌈Real.exp L⌉₊
      let Y := roundedFullY θ L
      ∀ P : Finset ℕ, (∀ p ∈ P, p ≤ H ∧ p % 2 = 1) → (P.card:ℝ) ≤ C*L →
        ε*(Y:ℝ) ≤ (((Finset.Ioc X (X+Y)).filter
          (fun n => n % 2 = 0 ∧ ∀ p ∈ P, ¬ (n-p).Prime)).card:ℝ) := by
  classical
  obtain ⟨δ,hδ,hobs⟩ := manuscript_selected_even_original_obstruction
    σ σ₁ θ τ ρ C hσ hσσ hστ hτ hτθ hθ hρ hρ1 hC hgap
  refine ⟨δ/8,by positivity,?_⟩
  filter_upwards [hobs, rounded_block_twice_primorial σ σ₁ θ τ hσ hσσ hτ hτθ hθ,
    eventually_ge_atTop (Real.exp 2)] with L hobsL hlarge hL
  let W := primorial (smallRadiusCutoff L)
  letI : NeZero W := ⟨Nat.ne_of_gt (primorial_pos _)⟩
  have hlog : (2:ℝ) ≤ Real.log L := by
    simpa using Real.log_le_log (Real.exp_pos 2) hL
  have hcut : 2 ≤ smallRadiusCutoff L := Nat.le_floor hlog
  have hW : 2 ∣ W := Nat.prime_two.dvd_primorial_iff.mpr hcut
  dsimp only at hobsL ⊢
  intro P hP hcard
  obtain ⟨A,hA,hclasses⟩ := hobsL P hP hcard
  have hcount := even_classes_global_count W ⌈Real.exp L⌉₊ (roundedFullY θ L)
    hW hlarge A δ hδ.le hA (fun n => ∀ p ∈ P, ¬ (n-p).Prime) hclasses
  convert hcount using 1 <;> ring

#print axioms manuscript_global_original_obstruction
end GoldbachEvenClasses
