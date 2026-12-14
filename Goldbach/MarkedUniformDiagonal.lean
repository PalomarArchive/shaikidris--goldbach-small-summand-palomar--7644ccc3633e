module
public import Goldbach.MarkedIntegerDiagonal
public import Goldbach.UniformSelection
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter MeasureTheory PrimeShifts
open scoped Topology SchwartzMap ContDiff

/-- A common threshold for the actual marked integer count, with both
unequal-subset cancellation and the diagonal coefficient. -/
theorem marked_integer_count_uniform_diagonal (σ σ₁ θ τ : ℝ)
    (hσ : 0 < σ) (hσσ : σ < σ₁) (hστ : σ₁ < τ)
    (hτ : 0 < τ) (hτθ : τ < θ) (hθ : θ ≤ 1)
    (M j : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hχ : ContDiff ℝ ∞ χ)
    (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0) (hbudget : (ρ+ρ)+(ρ+ρ) ≤ σ) :
    ∃ A : 𝓢((Fin ((1+1)+(j+j)) → ℝ), ℂ),
      (∀ (a : ℤ) (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = j),
        a ∉ S → a ∉ T → S ≠ T →
        (∫ y, A y * repeatedCoordinateKernel
          (Fin.append (fun _ : Fin (1+1) => a) (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht))) y) = 0) ∧
      (∀ (a : ℤ) (f : Fin j → ℤ), Function.Injective f → (∀ i, f i ≠ a) →
        (∫ y, A y * repeatedCoordinateKernel (Fin.append (fun _ : Fin (1+1) => a) (Fin.append f f)) y) =
          (((∫ x : ℝ in Set.Ioi (0:ℝ), (deriv G x)^2) *
            (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
              (lightTruncatedSimplexIntegrand M j w χ u +
                ∫ x in Set.Ici (0:ℝ), lightTruncatedSimplexIntegrand M (j+1) w χ (Fin.snoc u x))^2) : ℝ) : ℂ)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (b : ℕ) (h : Fin ((1+1)+(j+j)) → ℤ) (D : ℤ),
      b < primorial (smallRadiusCutoff L) →
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (D : ℝ) ≤ L^4 →
      (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
        let W := primorial (smallRadiusCutoff L)
        let P := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
          (fun n => n % W = b)
        let T := (boundedCorrelationTuples ((1+1)+(j+j)) ⌈Real.exp (σ*L)⌉₊).filter
          (fun d => ∀ i, (d i).Coprime W)
        let g := markedPairTest M j j w χ G L
        let B : ℂ := ((W : ℂ) / (Nat.totient W : ℂ)) ^ (shiftValues h).card
        let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
        let main : ℂ := (scale*B) * ∫ y, A y * repeatedCoordinateKernel h y
        |(∑ n ∈ P, ∑ d ∈ T.filter (fun d => correlationCompatible h d n),
          divisorCoefficient g d) / (P.card:ℝ) - main.re| ≤ ‖scale*B‖ * ε := by
  classical
  obtain ⟨A,hzero,hdiag,hall⟩ := marked_integer_count_with_diagonal
    σ σ₁ θ τ hσ hσσ hστ hτ hτθ hθ M j w χ G ρ r hρ hr hw hwc hχ hcut hvanish hG hGc hGs hbudget
  refine ⟨A,hzero,hdiag,?_⟩
  intro ε hε
  let Choice := ℕ × (Fin ((1+1)+(j+j)) → ℤ) × ℤ
  let admissible : ℝ → Choice → Prop := fun L x =>
    x.1 < primorial (smallRadiusCutoff L) ∧
    1 ≤ x.2.2 ∧ (x.2.2 : ℝ) ≤ Real.exp L ∧ (x.2.2 : ℝ) ≤ L^4 ∧
    (∀ i, x.2.1 i ≠ 0) ∧ (∀ i, |x.2.1 i| ≤ x.2.2)
  let good : ℝ → Choice → Prop := fun L x =>
    let W := primorial (smallRadiusCutoff L)
    let P := (Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L)).filter
      (fun n => n % W = x.1)
    let T := (boundedCorrelationTuples ((1+1)+(j+j)) ⌈Real.exp (σ*L)⌉₊).filter
      (fun d => ∀ i, (d i).Coprime W)
    let g := markedPairTest M j j w χ G L
    let B : ℂ := ((W : ℂ) / (Nat.totient W : ℂ)) ^ (shiftValues x.2.1).card
    let scale : ℂ := (L:ℂ)^(-((shiftValues x.2.1).card:ℤ))
    let main : ℂ := (scale*B) * ∫ y, A y * repeatedCoordinateKernel x.2.1 y
    |(∑ n ∈ P, ∑ d ∈ T.filter (fun d => correlationCompatible x.2.1 d n),
      divisorCoefficient g d) / (P.card:ℝ) - main.re| ≤ ‖scale*B‖ * ε
  let fallback : ℝ → Choice := fun _ => (0, (fun _ => 1), 1)
  have hfallback : ∀ᶠ L : ℝ in atTop, admissible L (fallback L) := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
    have hexp : (1:ℝ) ≤ Real.exp L := by
      have he := Real.add_one_le_exp L
      linarith
    have hsq : (1:ℝ) ≤ L^4 := by nlinarith [sq_nonneg (L^2 - 1)]
    dsimp [admissible,fallback]
    exact ⟨primorial_pos _, by norm_num, by exact_mod_cast hexp,
      by exact_mod_cast hsq, by simp, by simp⟩
  have hselect : ∀ f : ℝ → Choice,
      (∀ᶠ L : ℝ in atTop, admissible L (f L)) → ∀ᶠ L : ℝ in atTop, good L (f L) := by
    intro f hf
    have hb : ∀ᶠ L : ℝ in atTop, (f L).1 < primorial (smallRadiusCutoff L) := by
      filter_upwards [hf] with L hL
      exact hL.1
    have hh : ∀ᶠ L : ℝ in atTop,
      1 ≤ (f L).2.2 ∧ ((f L).2.2 : ℝ) ≤ Real.exp L ∧ ((f L).2.2 : ℝ) ≤ L^4 ∧
      (∀ i, (f L).2.1 i ≠ 0) ∧ (∀ i, |(f L).2.1 i| ≤ (f L).2.2) := by
      filter_upwards [hf] with L hL
      exact hL.2
    exact hall (fun L => (f L).1) (fun L => (f L).2.1) (fun L => (f L).2.2) hb hh ε hε
  have hu := eventually_uniform_of_eventually_eligible_selections atTop admissible good fallback hfallback hselect
  filter_upwards [hu] with L hL
  intro b h D hb hD hDexp hDsq hnz hbound
  exact hL (b,h,D) ⟨hb,hD,hDexp,hDsq,hnz,hbound⟩

#print axioms marked_integer_count_uniform_diagonal
end GoldbachEvenClasses
