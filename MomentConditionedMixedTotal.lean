module
public import MomentConditionedMixedLimit
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Summing over all marked shifts preserves the vanishing off-diagonal
bound: the marker density pays for the number of markers. -/
theorem conditioned_marked_offtotal_tendsto
    (M j k : ℕ) (w χ G : ℝ → ℝ) (ρ r C₀ : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (J : ℝ → Finset ℤ) (Q : ℝ → ℤ → Finset (Finset ℤ × Finset ℤ))
    (D : ℝ → ℤ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ) (Y : ℝ → ℝ) (b : ℝ → ℕ)
    (hdata : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ N L ∧ 0 < Y L ∧
      (∀ p ∈ P L, p.Prime ∧ N L < p) ∧
      b L < primorial (smallRadiusCutoff L) ∧ (b L).Coprime (primorial (smallRadiusCutoff L)) ∧
      (J L).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀ ∧
      (∀ a ∈ J L, Q L a ⊆ (J L).powerset.product (J L).powerset ∧
        (∀ p ∈ Q L a, p.1.card = j ∧ p.2.card = k ∧ a ∉ p.1 ∧ a ∉ p.2 ∧ p.1 ≠ p.2) ∧
        (∀ p ∈ Q L a, (∀ t, markedPairShift j k a p t ≠ 0) ∧
          (∀ t, |markedPairShift j k a p t| ≤ D L))))
    (hprog : Tendsto (fun L : ℝ => ((J L).card:ℝ)^(j+k+1) *
      conditionedMarkedProgressionError ((1+1)+(j+k)) (N L) (P L) (Y L) L) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ => ∑ a ∈ J L, conditionedMarkedOffSum M j k w χ G (Q L a) a
      (N L) (P L) (Y L) L (b L)) atTop (𝓝 0) := by
  classical
  obtain ⟨B,hB,hbound⟩ := marked_pair_test_uniform_bound M j k w χ G ρ r hρ hr
    hw hwcompact hχ hcut hvanish hG hGc hGs
  let K : ℝ := C₀ * ∑ t ∈ Finset.range (j+k+1), (4*C₀)^t
  have hK : 0 ≤ K := by dsimp [K]; positivity
  apply tendsto_zero_of_vanishing_plus_small _
    (fun L => B * (((J L).card:ℝ)^(j+k+1) *
      conditionedMarkedProgressionError ((1+1)+(j+k)) (N L) (P L) (Y L) L)) K hK
  · simpa using (tendsto_const_nhds (x := B)).mul hprog
  intro ε hε
  have hbnd := conditioned_marked_offdiagonal_bounded M j k w χ G ρ r hρ hr
    hw hwcompact hχ hcut hvanish hG hGc hGs ε hε
  filter_upwards [hdata,hbnd] with L hd he
  rcases hd with ⟨hL,hD,hDle,hN,hY,hP,hb,hbc,hbudget,hfamily⟩
  let d : ℝ := ((primorial (smallRadiusCutoff L):ℝ) /
    (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L
  let E : ℝ := conditionedMarkedProgressionError ((1+1)+(j+k)) (N L) (P L) (Y L) L
  let T : ℝ := ∑ t ∈ Finset.range (j+k+1), (4*((J L).card:ℝ)*d)^t
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hbase : 4*((J L).card:ℝ)*d ≤ 4*C₀ := by nlinarith
  have hbase0 : 0 ≤ 4*((J L).card:ℝ)*d := by positivity
  have hgeom : T ≤ ∑ t ∈ Finset.range (j+k+1), (4*C₀)^t := by
    dsimp [T]
    exact Finset.sum_le_sum (fun t ht => pow_le_pow_left₀ hbase0 hbase t)
  have hrem : ((J L).card:ℝ)*d*T ≤ K := by
    dsimp [K]
    gcongr
  have hpoint : ∀ a ∈ J L, |conditionedMarkedOffSum M j k w χ G (Q L a) a
      (N L) (P L) (Y L) L (b L)| ≤ ((J L).card:ℝ)^(j+k)*(B*E) + ε*d*T := by
    intro a ha
    obtain ⟨hQ,hdim,hshift⟩ := hfamily a ha
    have hh := he (J L) (Q L a) a (D L) (N L) (P L) (Y L) B (b L)
      hQ hdim hD hDle hshift hN hY hB (fun q _ => hbound L hL q) hP hb hbc
    dsimp only [conditionedMarkedOffSum, E, conditionedMarkedProgressionError, d, T]
    dsimp only at hh
    convert hh using 1; ring
  have hsum : |∑ a ∈ J L, conditionedMarkedOffSum M j k w χ G (Q L a) a
      (N L) (P L) (Y L) L (b L)| ≤
      ((J L).card:ℝ)*(((J L).card:ℝ)^(j+k)*(B*E) + ε*d*T) := by
    calc
      _ ≤ ∑ a ∈ J L, |conditionedMarkedOffSum M j k w χ G (Q L a) a
          (N L) (P L) (Y L) L (b L)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ J L, (((J L).card:ℝ)^(j+k)*(B*E) + ε*d*T) := Finset.sum_le_sum hpoint
      _ = _ := by simp; ring
  have halg : ((J L).card:ℝ)*(((J L).card:ℝ)^(j+k)*(B*E) + ε*d*T) =
      B*(((J L).card:ℝ)^(j+k+1)*E) + ε*(((J L).card:ℝ)*d*T) := by rw [pow_succ]; ring
  rw [halg] at hsum
  have hr := mul_le_mul_of_nonneg_left hrem hε.le
  have hh : |∑ a ∈ J L, conditionedMarkedOffSum M j k w χ G (Q L a) a
      (N L) (P L) (Y L) L (b L)| ≤ B*(((J L).card:ℝ)^(j+k+1)*E) + ε*K := by linarith
  simpa only [E] using hh

#print axioms conditioned_marked_offtotal_tendsto
end PrimeShifts
