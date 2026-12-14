module
public import Goldbach.OriginalSize
public import Goldbach.EvenEligibility
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter PrimeShifts
open scoped Topology

/-- Uniform positive nonrepresentation on every selected manuscript class,
for every admissible list of original odd summands. -/
theorem manuscript_selected_even_original_obstruction (σ σ₁ θ τ ρ C : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hgap : (ρ+ρ)+(ρ+ρ) < σ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℝ in atTop,
      let W := primorial (smallRadiusCutoff L)
      let H := ⌊L^2*Real.log L⌋₊
      ∀ P : Finset ℕ, (∀ p ∈ P, p ≤ H ∧ p % 2 = 1) → (P.card:ℝ) ≤ C*L →
        ∃ A : Finset (ZMod W), (W:ℝ)/4 ≤ (A.card:ℝ) ∧
          ∀ a ∈ A, a.val % 2 = 0 ∧
            let B := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
              (fun n => n % W = a.val)
            δ ≤ ((B.filter (fun n : ℕ => ∀ p ∈ P, ¬ (n-p).Prime)).card:ℝ)/(B.card:ℝ) := by
  classical
  obtain ⟨δ,hδ,hobs⟩ := padded_zero_hit_obstruction σ σ₁ θ τ ρ C hσ hσσ hστ hτ hτθ hθ hρ hρ1 hC hgap
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hobs, manuscript_selected_even_eligible_sets C hC,
    manuscript_original_complement_large θ] with L hobsL hselect hlarge
  dsimp only at hobsL hselect hlarge ⊢
  intro P hP hcard
  obtain ⟨A,hA,hAS⟩ := hselect P hP hcard
  refine ⟨A,hA,?_⟩
  intro a ha
  obtain ⟨haeven,S,hcontain,helig⟩ := hAS a ha
  refine ⟨haeven,?_⟩
  let W := primorial (smallRadiusCutoff L)
  let B := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
    (fun n => n % W = a.val)
  let Z := B.filter (fun n : ℕ => ((signedPadding S).filter (fun x => (((n:ℤ)+x).toNat).Prime)).card = 0)
  let R := B.filter (fun n : ℕ => ∀ p ∈ P, ¬ (n-p).Prime)
  have hsubset : Z ⊆ R := by
    intro n hn
    have hnB : n ∈ B := (Finset.mem_filter.mp hn).1
    have hz : ((signedPadding S).filter (fun x => (((n:ℤ)+x).toNat).Prime)) = ∅ :=
      Finset.card_eq_zero.mp (Finset.mem_filter.mp hn).2
    have hnI := (Finset.mem_filter.mp hnB).1
    have hnclass := (Finset.mem_filter.mp hnB).2
    refine Finset.mem_filter.mpr ⟨hnB,?_⟩
    apply padded_zero_hit_excludes_original W n a P S (primorial_pos _) hnclass hcontain ?_ hz
    intro p hp
    exact hlarge n hnI p (hP p hp).1
  have hfrac : (Z.card:ℝ)/(B.card:ℝ) ≤ (R.card:ℝ)/(B.card:ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsubset) (by positivity)
  exact le_trans (hobsL a.val S helig) hfrac

#print axioms manuscript_selected_even_original_obstruction
end GoldbachEvenClasses
