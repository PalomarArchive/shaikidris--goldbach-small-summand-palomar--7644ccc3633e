module
public import Goldbach.NaturalStarts
public import Goldbach.BoundedBlocks
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter PrimeShifts
open scoped Topology

/-- The natural-start obstruction packs into any longer interval once the
local rounded block lengths are positive and uniformly at most D there. -/
theorem packed_natural_start_obstruction (σ σ₁ θ τ ρ C : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hgap : (ρ+ρ)+(ρ+ρ) < σ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ X : ℕ in atTop, ∀ Y D : ℕ,
      (∀ a, X ≤ a → a ≤ X+Y →
        0 < roundedFullY θ (Real.log a) ∧ roundedFullY θ (Real.log a) ≤ D) →
      ∀ P : Finset ℕ,
        (∀ p ∈ P, p ≤ ⌊(Real.log X)^2⌋₊ ∧ p % 2 = 1) → (P.card:ℝ) ≤ C*Real.log X →
        ε*((Y:ℝ)-(D:ℝ)) ≤ (((Finset.Ioc X (X+Y)).filter
          (fun n => n % 2 = 0 ∧ ∀ p ∈ P, ¬ (n-p).Prime)).card:ℝ) := by
  classical
  obtain ⟨ε,hε,hobs⟩ := natural_start_original_obstruction
    σ σ₁ θ τ ρ C hσ hσσ hστ hτ hτθ hθ hρ hρ1 hC hgap
  obtain ⟨N,hN⟩ := eventually_atTop.mp hobs
  refine ⟨ε,hε,?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (1:ℕ)] with X hX hXpos
  intro Y D hlength P hP hcard
  let d : ℕ → ℕ := fun a => roundedFullY θ (Real.log a)
  let Q : ℕ → Prop := fun n => n % 2 = 0 ∧ ∀ p ∈ P, ¬ (n-p).Prime
  letI : DecidablePred Q := Classical.decPred Q
  have hlocal : ∀ a, X ≤ a → a ≤ X+Y → 0 < d a ∧ d a ≤ D ∧
      ε*(d a:ℝ) ≤ (((Finset.Ioc a (a+d a)).filter Q).card:ℝ) := by
    intro a ha haend
    obtain ⟨hdpos,hdD⟩ := hlength a ha haend
    have hXreal : (0:ℝ) < X := by exact_mod_cast (show 0<X by omega)
    have hXa : (X:ℝ) ≤ a := by exact_mod_cast ha
    have hlog : Real.log (X:ℝ) ≤ Real.log (a:ℝ) := Real.log_le_log hXreal hXa
    have hlog0 : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hXpos)
    have hfloor : ⌊(Real.log (X:ℝ))^2⌋₊ ≤ ⌊(Real.log (a:ℝ))^2⌋₊ := by
      apply Nat.floor_mono
      nlinarith
    have hPa : ∀ p ∈ P, p ≤ ⌊(Real.log (a:ℝ))^2⌋₊ ∧ p % 2 = 1 := by
      intro p hp
      exact ⟨le_trans (hP p hp).1 hfloor,(hP p hp).2⟩
    have hcarda : (P.card:ℝ) ≤ C*Real.log (a:ℝ) :=
      le_trans hcard (mul_le_mul_of_nonneg_left hlog hC)
    have hresult := hN a (by omega) P hPa hcarda
    refine ⟨hdpos,hdD,?_⟩
    dsimp only [d, Q]
    convert hresult using 1 <;> congr 1
    apply congrArg Finset.card
    ext n
    simp
  have hpack := bounded_variable_block_lower_bound D d Q ε hε.le Y X hlocal
  convert hpack using 1 <;> congr 1
  apply congrArg Finset.card
  ext n
  simp [Q]

#print axioms packed_natural_start_obstruction
end GoldbachEvenClasses
