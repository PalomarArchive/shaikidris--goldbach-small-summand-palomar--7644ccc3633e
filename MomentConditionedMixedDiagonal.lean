module
public import MomentConditionedMixedActual
public import MomentMarkedIntegrate
public import PrimorialGivenWeight
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The actual class-conditioned diagonal mixed correlation has the
paper's square integral as its coefficient, with both errors explicit. -/
theorem conditioned_marked_diagonal_correlation (M j : ℕ)
    (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (a : ℤ) (f : Fin j → ℤ) (D : ℤ) (N : ℕ)
      (P : Finset ℕ) (Y B : ℝ) (b : ℕ),
      Function.Injective f → (∀ i, f i ≠ a) →
      let h := markedShift a f
      1 ≤ D → (D:ℝ) ≤ L^2 → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ N → 0 < Y → 0 ≤ B →
      (∀ d ∈ boundedCorrelationTuples ((1+1)+(j+j)) N, |markedCorrelationTest M j w χ G L d| ≤ B) →
      (∀ p ∈ P, p.Prime ∧ N < p) →
      let W := primorial (smallRadiusCutoff L)
      b < W → b.Coprime W →
      let T := (boundedCorrelationTuples ((1+1)+(j+j)) N).filter (fun d => ∀ i, (d i).Coprime W)
      let Q := (squarefreeCorrelationModuli N).filter (fun q => q.Coprime W)
      let F : ℂ := ((W:ℂ)/(Nat.totient W:ℂ))^(shiftValues h).card
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      |divisorCorrelation (P.filter (fun p => p%W=b)) T h (markedCorrelationTest M j w χ G L) /
        (Y/(Nat.totient W:ℝ)) - ((scale*F)*(markedSquareCoefficient M j w χ G:ℂ)).re| ≤
        B*(∑ q ∈ Q, ((2^((1+1)+(j+j)))^q.primeFactors.card:ℕ) *
          maxReducedProgressionError P Y (q*W))/(Y/(Nat.totient W:ℝ)) + ‖scale*F‖*ε := by
  obtain ⟨F,Z,hF,hFc,hrep,hFs,hmatch,hoff,hdiag⟩ :=
    mixed_actual_weight_diagonal_square M j w χ G ρ r hρ hr hw hwcompact hχ hcut hvanish hG hGc hGs
  have hcorr := simplex_conditioned_small_radius_correlation_given F Z hrep ((ρ+ρ)+(ρ+ρ)) hFs
  intro ε hε
  filter_upwards [hcorr ε hε, eventually_gt_atTop (0:ℝ)] with L hL hLpos
  intro a f D N P Y B b hinj ha
  dsimp only
  intro hD hDle hnz hbound hN hY hB hFbound hp hb hbc
  have hh := hL (markedShift a f) D N P (markedCorrelationTest M j w χ G L) Y B b
    hD hDle hnz hbound hN hY hB
    (fun d => by simpa only [markedCorrelationTest] using (hmatch L hLpos d).symm)
    hFbound hp hb hbc
  dsimp only at hh ⊢
  rw [show (∫ y, Z y * repeatedCoordinateKernel (markedShift a f) y) =
      (markedSquareCoefficient M j w χ G:ℂ) by
        simpa only [markedShift,markedSquareCoefficient] using hdiag a f hinj ha] at hh
  exact hh

#print axioms conditioned_marked_diagonal_correlation
end PrimeShifts
