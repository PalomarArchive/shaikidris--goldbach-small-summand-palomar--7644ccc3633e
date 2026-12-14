module
public import MomentConditionedPointBound
public import MomentUnionBounded
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Summing unequal conditioned correlations charges Fourier error by the
union of the two subsets, and keeps the actual qW progression error. -/
theorem conditioned_offdiagonal_sum_bound
    (M j k : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (J : Finset ℤ) (Q : Finset (Finset ℤ × Finset ℤ))
      (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y : ℝ) (b : ℕ),
      Q ⊆ J.powerset.product J.powerset →
      (∀ p ∈ Q, p.1.card = j ∧ p.2.card = k ∧ p.1 ≠ p.2) →
      1 ≤ D → (D:ℝ) ≤ L^2 → Real.exp ((ρ+ρ)*L) ≤ N → 0 < Y →
      (∀ p ∈ P, p.Prime ∧ N < p) →
      (∀ (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = k), (S,T) ∈ Q →
        (∀ i, (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i ≠ 0) ∧
        (∀ i, |(Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i| ≤ D)) →
      let W := primorial (smallRadiusCutoff L)
      b < W → b.Coprime W →
      let QW := (squarefreeCorrelationModuli N).filter (fun q => q.Coprime W)
      let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
      |∑ p ∈ Q, conditionedFixedCorrelation M j k w χ L N P Y b p.1 p.2| ≤
        (J.card : ℝ)^(j+k) *
          (H * (∑ q ∈ QW, ((2 ^ (j+k)) ^ q.primeFactors.card : ℕ) *
            maxReducedProgressionError P Y (q*W)) / (Y / (Nat.totient W : ℝ))) +
        ε * ∑ t ∈ Finset.range (j+k+1), (4*(J.card:ℝ)*d)^t := by
  classical
  obtain ⟨H,hH,hpoint⟩ := conditioned_unequal_subset_point_bound
    M j k w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  refine ⟨H,hH,?_⟩
  intro ε hε
  filter_upwards [hpoint ε hε, eventually_gt_atTop (0:ℝ)] with L hL hLpos
  intro J Q D N P Y b hQ hdim hD hDle hN hY hp hshift W hb hbc
  let QW := (squarefreeCorrelationModuli N).filter (fun q => q.Coprime W)
  let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
  let A : ℝ := H * (∑ q ∈ QW, ((2 ^ (j+k)) ^ q.primeFactors.card : ℕ) *
    maxReducedProgressionError P Y (q*W)) / (Y / (Nat.totient W : ℝ))
  have hW : 0 < W := primorial_pos _
  have hφ : 0 < (Nat.totient W:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW
  have hd : 0 < d := by dsimp [d]; positivity
  have hA : 0 ≤ A := by
    dsimp [A]
    apply div_nonneg (mul_nonneg hH ?_) (div_nonneg hY.le hφ.le)
    apply Finset.sum_nonneg
    intro q hq
    exact mul_nonneg (by positivity) (maxReducedProgressionError_nonneg P Y _)
  have hK : ∀ p ∈ Q, (p.1 ∪ p.2).card ≤ j+k := by
    intro p hp'
    obtain ⟨hs,ht,_⟩ := hdim p hp'
    simpa [hs,ht] using Finset.card_union_le p.1 p.2
  let e : Finset ℤ × Finset ℤ → ℝ := fun p =>
    conditionedFixedCorrelation M j k w χ L N P Y b p.1 p.2
  have hpoint' : ∀ p ∈ Q, |e p| ≤ A + ε * (1/d)^(-((p.1 ∪ p.2).card : ℤ)) := by
    intro p hp'
    obtain ⟨hs,ht,hne⟩ := hdim p hp'
    obtain ⟨hnz,hbound⟩ := hshift p.1 p.2 hs ht hp'
    have he := hL p.1 p.2 hs ht hne D N P Y b hD hDle hnz hbound hN hY hp hb hbc
    dsimp only at he
    change |e p| ≤ A + d^((p.1 ∪ p.2).card) * ε at he
    have hinv : (1/d)^(-((p.1 ∪ p.2).card : ℤ)) = d^((p.1 ∪ p.2).card) := by
      simp [one_div, zpow_neg, zpow_natCast, ← inv_pow]
    rw [hinv]
    simpa only [mul_comm] using he
  have hsum := subsetPairs_total_error_bound_bounded J Q (j+k) hQ hK (1/d) A ε
    (one_div_pos.mpr hd) hε.le e hpoint'
  have hcard : (Q.card : ℝ) ≤ (J.card : ℝ)^(j+k) := by
    exact_mod_cast subsetPairs_fixed_dimensions_card_le J Q j k hQ (fun p hp' => ⟨(hdim p hp').1,(hdim p hp').2.1⟩)
  have hfinal : |∑ p ∈ Q, e p| ≤ (J.card : ℝ)^(j+k)*A +
      ε * ∑ t ∈ Finset.range (j+k+1), ((4*(J.card:ℝ))/(1/d))^t := by
    calc
      _ ≤ (Q.card : ℝ)*A + ε * ∑ t ∈ Finset.range (j+k+1), ((4*(J.card:ℝ))/(1/d))^t := hsum
      _ ≤ _ := by gcongr
  simpa only [e,A,QW,d,one_div,div_eq_mul_inv,one_mul,inv_inv] using hfinal

#print axioms conditioned_offdiagonal_sum_bound
end PrimeShifts
