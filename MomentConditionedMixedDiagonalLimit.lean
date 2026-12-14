module
public import MomentConditionedMixedDiagonalMarkers
public import MomentConditionedMixedLimit
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

noncomputable def conditionedMarkedDiagonalTotal (M j : ℕ) (w χ G : ℝ → ℝ)
    (J : Finset ℤ) (N : ℕ) (P : Finset ℕ) (Y L : ℝ) (b : ℕ) : ℝ :=
  let W := primorial (smallRadiusCutoff L)
  let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
  (∑ a ∈ J, ∑ S ∈ (J.erase a).powersetCard j,
    conditionedMarkedAllPair M N w χ G L Y P b a (S,S)) -
    (j+1:ℝ)*((J.card.choose (j+1):ℕ):ℝ)*d^(j+1)*markedSquareCoefficient M j w χ G

/-- The total conditioned diagonal correlation has its exact marked-binomial
main term under the displayed class budget and weighted progression saving. -/
theorem conditioned_marked_diagonal_total_tendsto
    (M j : ℕ) (w χ G : ℝ → ℝ) (ρ r C₀ : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ) (Y : ℝ → ℝ) (b : ℝ → ℕ)
    (hdata : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧
      (∀ a ∈ J L, ∀ S ∈ ((J L).erase a).powersetCard j,
        (∀ i, markedShift a (markedSubsetList j S) i ≠ 0) ∧
        (∀ i, |markedShift a (markedSubsetList j S) i| ≤ D L)) ∧
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ (((N L)^4:ℕ):ℝ) ∧ 0 < Y L ∧
      (∀ p ∈ P L, p.Prime ∧ (N L)^4 < p) ∧
      b L < primorial (smallRadiusCutoff L) ∧ (b L).Coprime (primorial (smallRadiusCutoff L)) ∧
      (J L).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀)
    (hprog : Tendsto (fun L : ℝ => ((J L).card:ℝ)^(j+1) *
      conditionedMarkedProgressionError ((1+1)+(j+j)) ((N L)^4) (P L) (Y L) L) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ => conditionedMarkedDiagonalTotal M j w χ G (J L) (N L) (P L) (Y L) L (b L)) atTop (𝓝 0) := by
  classical
  obtain ⟨B,hB,hbound⟩ := conditioned_marked_diagonal_all_markers M j w χ G ρ r hρ hr
    hw hwcompact hχ hcut hvanish hG hGc hGs
  let K : ℝ := (j+1:ℝ)*C₀^(j+1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  apply tendsto_zero_of_vanishing_plus_small _
    (fun L => (j+1:ℝ)*B * (((J L).card:ℝ)^(j+1) *
      conditionedMarkedProgressionError ((1+1)+(j+j)) ((N L)^4) (P L) (Y L) L)) K hK
  · simpa using (tendsto_const_nhds (x := (j+1:ℝ)*B)).mul hprog
  intro ε hε
  filter_upwards [hdata,hbound ε hε] with L hd he
  rcases hd with ⟨hL,hD,hDle,hshift,hN,hY,hP,hb,hbc,hbudget⟩
  have hh := he (J L) (D L) (N L) (P L) (Y L) (b L) hD hDle hshift hN hY hP hb hbc
  let d : ℝ := ((primorial (smallRadiusCutoff L):ℝ) /
    (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L
  let E : ℝ := conditionedMarkedProgressionError ((1+1)+(j+j)) ((N L)^4) (P L) (Y L) L
  let R : ℝ := (j+1:ℝ)*(((J L).card.choose (j+1):ℕ):ℝ)
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hE : 0 ≤ E := by
    dsimp [E,conditionedMarkedProgressionError]
    apply div_nonneg _ (by positivity)
    apply Finset.sum_nonneg
    intro q hq
    exact mul_nonneg (by positivity) (maxReducedProgressionError_nonneg (P L) (Y L) _)
  have hchoose : (((J L).card.choose (j+1):ℕ):ℝ) ≤ ((J L).card:ℝ)^(j+1) := by
    exact_mod_cast Nat.choose_le_pow (J L).card (j+1)
  have hR : R ≤ (j+1:ℝ)*((J L).card:ℝ)^(j+1) := by
    dsimp [R]; gcongr
  have hpow : (((J L).card:ℝ)*d)^(j+1) ≤ C₀^(j+1) :=
    pow_le_pow_left₀ (by positivity) hbudget _
  have hcoeff : R*d^(j+1) ≤ K := by
    dsimp [K,R]
    calc
      _ = (j+1:ℝ)*((((J L).card.choose (j+1):ℕ):ℝ)*d^(j+1)) := by ring
      _ ≤ (j+1:ℝ)*(((J L).card:ℝ)^(j+1)*d^(j+1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hchoose (pow_nonneg hd0 _)) (by positivity)
      _ = (j+1:ℝ)*((((J L).card:ℝ)*d)^(j+1)) := by rw [mul_pow]
      _ ≤ (j+1:ℝ)*C₀^(j+1) := mul_le_mul_of_nonneg_left hpow (by positivity)
  change |conditionedMarkedDiagonalTotal M j w χ G (J L) (N L) (P L) (Y L) L (b L)| ≤ _
  dsimp only [conditionedMarkedDiagonalTotal, conditionedMarkedProgressionError]
  have hh' : |conditionedMarkedDiagonalTotal M j w χ G (J L) (N L) (P L) (Y L) L (b L)| ≤
      R*(B*E+d^(j+1)*ε) := by simpa only [conditionedMarkedDiagonalTotal,R,E,conditionedMarkedProgressionError,d, mul_div_assoc] using hh
  have hp1 := mul_le_mul_of_nonneg_right hR (mul_nonneg hB hE)
  have hp2 := mul_le_mul_of_nonneg_right hcoeff hε.le
  dsimp only [conditionedMarkedDiagonalTotal, E, conditionedMarkedProgressionError] at hh'
  dsimp only [E,conditionedMarkedProgressionError] at hp1
  nlinarith

#print axioms conditioned_marked_diagonal_total_tendsto
end PrimeShifts
