module
public import MomentUniformActual
public import ProgressionWeightedSaving
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped SchwartzMap ContDiff Topology

/-- The fixed-dimension off-diagonal sum consumes an unweighted progression
saving and obtains the corresponding weighted saving. -/
theorem fixed_dimension_offdiagonal_unweighted_saving
    (M j k : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) :
    ∃ C B Cd : ℝ, ∃ b : ℕ, 0 ≤ C ∧ 0 ≤ B ∧ 0 ≤ Cd ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (J : Finset ℤ) (Q : Finset (Finset ℤ × Finset ℤ))
      (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y A z : ℝ) (E : ℕ → ℝ) (s R : ℕ),
      Q ⊆ J.powerset.product J.powerset →
      (∀ p ∈ Q, p.1.card = j ∧ p.2.card = k ∧ p.1 ≠ p.2) →
      1 ≤ D → (D : ℝ) ≤ Real.exp L → Real.exp ((ρ+ρ)*L) ≤ N →
      2 ≤ N → 1 ≤ Real.log N → 0 < Y → 1 ≤ z → Real.log N ≤ z →
      0 ≤ A → A ≤ Y*z^R → (∀ q, 0 ≤ E q) →
      (∀ q ∈ squarefreeCorrelationModuli N, E q ≤ A/q) →
      (∑ q ∈ squarefreeCorrelationModuli N, E q) ≤
        Y / z^(2*s+R+⌈((2:ℝ)^(j+k))^2⌉₊) →
      (∀ p ∈ P, p.Prime ∧ N < p) →
      (∀ q ∈ squarefreeCorrelationModuli N, ∀ a < q, a.Coprime q →
        |logPrimeResidue P q a - Y / q.totient| ≤ E q) →
      (∀ (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = k), (S,T) ∈ Q →
        (∀ i, (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i ≠ 0) ∧
        (∀ i, |(Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i| ≤ D)) →
      |∑ p ∈ Q, fixedDimensionCorrelation M j k w χ L N P Y p| ≤
        ((J.card : ℝ)^(j+k)) * (B * Real.sqrt Cd / z^s) +
        (C * (Real.log L)^b / Real.sqrt L) *
          ∑ t ∈ Finset.range (j+k+1), ((4 * J.card : ℝ) / L)^t := by
  obtain ⟨C,B,b,hC,hB,hcorr⟩ := fixed_dimension_offdiagonal_uniform_sum_bound
    M j k w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  obtain ⟨Cd,hCd,hsaving⟩ := correlation_progression_error_saving (j+k)
  refine ⟨C,B,Cd,b,hC,hB,hCd,?_⟩
  filter_upwards [hcorr] with L hL
  intro J Q D N P Y A z E s R hQ hdim hD hDexp hN hN2 hlog hY hz hlogz hA hAbound hE hpoint hsum hP hAP hshift
  have hb := hL J Q D N P Y E hQ hdim hD hDexp hN hY hE hP hAP hshift
  have hsaving' := hsaving N E Y A z s R hN2 hlog hY hz hlogz hA hAbound
    (fun q _ => hE q) hpoint hsum
  have hscale : 0 ≤ (J.card : ℝ)^(j+k) := by positivity
  have hm := mul_le_mul_of_nonneg_left hsaving' hB
  have hm' := mul_le_mul_of_nonneg_left hm hscale
  have heq : (J.card : ℝ)^(j+k) *
      (B * (∑ q ∈ squarefreeCorrelationModuli N,
        (((2^(j+k))^q.primeFactors.card : ℕ) : ℝ) * E q) / Y) =
      (J.card : ℝ)^(j+k) *
      (B * ((∑ q ∈ squarefreeCorrelationModuli N,
        (((2^(j+k))^q.primeFactors.card : ℕ) : ℝ) * E q) / Y)) := by ring
  rw [heq] at hb
  have ht := add_le_add_right hm' ((C * (Real.log L)^b / Real.sqrt L) *
    ∑ t ∈ Finset.range (j+k+1), ((4 * J.card : ℝ) / L)^t)
  exact hb.trans (by convert ht using 1 <;> ring)

#print axioms fixed_dimension_offdiagonal_unweighted_saving
end PrimeShifts
