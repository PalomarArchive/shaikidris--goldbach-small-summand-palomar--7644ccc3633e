module
public import SmallRadiusActualObstruction
public import SmallRadiusWeightProduct
public import MomentAtomProgression
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set

theorem small_radius_selected_moment_obstruction (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∀ᶠ L : ℝ in atTop, ∀ (H : Finset ℤ) (D : ℤ) (C₀ : ℝ)
      (M : ℕ) (w χ : ℝ → ℝ) (a b : ℝ),
      let P := roundedFullPrimes θ L
      let C := selectedShiftClasses H L C₀
      let W := primorial (smallRadiusCutoff L)
      let Y : ℝ := roundedFullY θ L
      let J := fun c => H.filter (shiftGoodInClass W c)
      let z := fun c n => fullSimplexDivisorWeight n M w χ L (J c)
      let hits := fun c n => ((J c).filter (fun h => ((n:ℤ)+h).toNat.Prime)).card
      (D:ℝ) ≤ L^2 → (∀ h ∈ H, |h| ≤ D) → 0 < C₀ →
      0 ≤ a → 0 < b →
      (∑ h ∈ H, truncatedShiftWeight (smallRadiusCutoff L) h) ≤ C₀*L/4 →
      (∑ q ∈ squarefreeCorrelationModuli 1, maxReducedProgressionError P Y q) ≤ Y →
      (∀ c ∈ C, a/(Nat.totient W:ℝ) ≤
        (∑ n ∈ P.filter (fun n => n%W=c), (Real.log n/Y)*(z c n)^2) -
        (∑ n ∈ P.filter (fun n => n%W=c), (Real.log n/Y)*(hits c n:ℝ)*(z c n)^2)) →
      (∀ c ∈ C, (∑ n ∈ P.filter (fun n => n%W=c), (Real.log n/Y)*(z c n)^4) ≤
        b/(Nat.totient W:ℝ)) →
      a^2/b/8 ≤ ((P \ coveredPrimes (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) H).card:ℝ)/P.card := by
  filter_upwards [small_radius_actual_moment_obstruction θ,
    rounded_exponential_source_conditions θ hθ hθ1,
    smallRadiusCutoff_tendsto.eventually_ge_atTop 2,
    eventually_ge_atTop (1:ℝ)] with L hobs hgeom hK hL
  intro H D C₀ M w χ a b
  dsimp only
  intro hD hshift hC ha hb hweight hsave hgap hfourth
  have hY : 0 < (roundedFullY θ L:ℝ) := by
    have hpos := Real.exp_pos (θ*L)
    change 0 < (⌊Real.exp (θ*L)⌋₊:ℝ)
    linarith [hgeom.2.2.2]
  have hsize := selected_half_of_truncated_weight_sum H L C₀ (by linarith) hC hK hweight
  rw [reducedShiftClasses_card] at hsize
  have hX : (2:ℝ) ≤ (roundedFullX L:ℝ) := by
    change (2:ℝ) ≤ (⌈Real.exp L⌉₊:ℕ)
    exact_mod_cast hgeom.1
  have hYX : (roundedFullY θ L:ℝ) ≤ (roundedFullX L:ℝ) := by
    exact_mod_cast hgeom.2.1
  have hatom := prime_block_atom_bound_of_progression_sum (roundedFullX L:ℝ)
    (roundedFullY θ L:ℝ) 1 1 0 hX hY hYX (by norm_num) (by norm_num) (by simpa [roundedFullPrimes] using hsave)
  have result := hobs H D (selectedShiftClasses H L C₀) M w χ a b 4
    hD hshift hY ha hb (by norm_num) hsize hatom hgap hfourth
  norm_num at result ⊢
  exact result

#print axioms small_radius_selected_moment_obstruction
end PrimeShifts
