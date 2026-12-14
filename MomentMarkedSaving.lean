module
public import MomentMarkedUnionScale
public import MomentOffdiagLimit
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- A compact mixed test gives a uniform coefficient bound at fixed
dimensions, independent of the scale and divisor tuple. -/
theorem marked_pair_test_uniform_bound (M j k : ℕ) (w χ G : ℝ → ℝ)
    (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (L : ℝ), 0 < L → ∀ d : Fin ((1+1)+(j+k)) → ℕ,
      |markedPairTest M j k w χ G L d| ≤ B := by
  obtain ⟨F,W,hF,hFc,hrep,hFs,hmatch,hl,hright⟩ :=
    exists_mixed_common_weight_faces M j k w χ G ρ r hρ hr hw hwcompact hχ hcut hvanish hG hGc hGs
  obtain ⟨B,hB⟩ := hF.continuous.bounded_above_of_compact_support hFc
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro L hL d
  have hh := hB (WithLp.toLp 2 (fun i => Real.log (d i) / L))
  rw [hmatch L hL d] at hh
  simp only [Complex.norm_real, Real.norm_eq_abs] at hh
  exact hh.trans (le_max_left _ _)

/-- Under an explicit progression-saving input, the unequal marked
correlations have a fixed-dimension vanishing envelope. -/
theorem marked_offdiagonal_vanishing_envelope
    (M j k : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C B Cd : ℝ, ∃ b : ℕ, 0 ≤ C ∧ 0 ≤ B ∧ 0 ≤ Cd ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (J : Finset ℤ) (Q : Finset (Finset ℤ × Finset ℤ)) (a : ℤ)
      (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y A z : ℝ) (E : ℕ → ℝ) (R : ℕ),
      a ∉ J → Q ⊆ J.powerset.product J.powerset →
      (∀ p ∈ Q, p.1.card = j ∧ p.2.card = k ∧ a ∉ p.1 ∧ a ∉ p.2 ∧ p.1 ≠ p.2) →
      (J.card : ℝ) ≤ C₀*L → L ≤ z →
      1 ≤ D → (D : ℝ) ≤ Real.exp L →
      (∀ p ∈ Q, (∀ t, markedPairShift j k a p t ≠ 0) ∧ (∀ t, |markedPairShift j k a p t| ≤ D)) →
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ ((N^4 : ℕ) : ℝ) →
      2 ≤ N^4 → 1 ≤ Real.log ((N^4 : ℕ) : ℝ) → 0 < Y → 1 ≤ z → Real.log ((N^4 : ℕ) : ℝ) ≤ z →
      0 ≤ A → A ≤ Y*z^R → (∀ q, 0 ≤ E q) →
      (∀ q ∈ squarefreeCorrelationModuli (N^4), E q ≤ A/q) →
      (∑ q ∈ squarefreeCorrelationModuli (N^4), E q) ≤
        Y / z^(2*(j+k+1)+R+⌈((2:ℝ)^((1+1)+(j+k)))^2⌉₊) →
      (∀ p ∈ P, p.Prime ∧ N^4 < p) →
      (∀ q ∈ squarefreeCorrelationModuli (N^4), ∀ c < q, c.Coprime q →
        |logPrimeResidue P q c - Y / q.totient| ≤ E q) →
      |∑ p ∈ Q, markedAllPairCorrelation M N w χ G L Y P a p| ≤
        (C₀^(j+k) * (B * Real.sqrt Cd)) / L +
        (C * ∑ t ∈ Finset.range (j+k+1), (4*C₀)^t) * ((Real.log L)^b / Real.sqrt L) := by
  obtain ⟨C,b,hC,hcorr⟩ := marked_offdiagonal_block_union_bound
    M j k w χ G ρ r hρ hr hw hwcompact hχ hcut hvanish hG hGc hGs
  obtain ⟨B,hB,hbound⟩ := marked_pair_test_uniform_bound M j k w χ G ρ r hρ hr
    hw hwcompact hχ hcut hvanish hG hGc hGs
  obtain ⟨Cd,hCd,hsaving⟩ := correlation_progression_error_saving ((1+1)+(j+k))
  refine ⟨C,B,Cd,b,hC,hB,hCd,?_⟩
  filter_upwards [hcorr, eventually_ge_atTop (1:ℝ)] with L hL hLone
  intro J Q a D N P Y A z E R ha hQ hdim hKL hLz hD hDexp hshift hN hN2 hlog hY hz hlogz hA hAbound hE hpoint hsum hP hAP
  have hLpos : 0 < L := by linarith
  have hb := hL J Q a D N P Y B E ha hQ hdim hD hDexp hshift hN hY hB
    (fun d _ => hbound L hLpos d) hE hP hAP
  have hsaving' := hsaving (N^4) E Y A z (j+k+1) R hN2 hlog hY hz hlogz hA hAbound
    (fun q _ => hE q) hpoint hsum
  have hm := mul_le_mul_of_nonneg_left hsaving' hB
  have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ (J.card : ℝ)^(j+k) by positivity)
  have hgeom : 0 ≤ ∑ t ∈ Finset.range (j+k+1), ((4 * J.card : ℝ) / L)^t := by positivity
  have hR : 0 ≤ C * (Real.log L)^b / Real.sqrt L := by
    have hlog0 := Real.log_nonneg hLone
    positivity
  have hinv : L⁻¹ ≤ 1 := (inv_le_one₀ hLpos).2 hLone
  have hdrop : (C * (Real.log L)^b / Real.sqrt L) * L⁻¹ *
      (∑ t ∈ Finset.range (j+k+1), ((4 * J.card : ℝ) / L)^t) ≤
      (C * (Real.log L)^b / Real.sqrt L) *
      (∑ t ∈ Finset.range (j+k+1), ((4 * J.card : ℝ) / L)^t) := by
    have hh : (C * (Real.log L)^b / Real.sqrt L) * L⁻¹ ≤
        C * (Real.log L)^b / Real.sqrt L := by nlinarith
    exact mul_le_mul_of_nonneg_right hh hgeom
  have hraw : |∑ p ∈ Q, markedAllPairCorrelation M N w χ G L Y P a p| ≤
      (J.card : ℝ)^(j+k) * ((B * Real.sqrt Cd) / z^(j+k+1)) +
      (C * (Real.log L)^b / Real.sqrt L) *
        (∑ t ∈ Finset.range (j+k+1), ((4 * J.card : ℝ) / L)^t) := by
    have hprogress : (J.card : ℝ)^(j+k) * (B * (∑ q ∈ squarefreeCorrelationModuli (N^4),
      (((2^((1+1)+(j+k)))^q.primeFactors.card : ℕ) : ℝ) * E q) / Y) ≤
      (J.card : ℝ)^(j+k) * ((B * Real.sqrt Cd) / z^(j+k+1)) := by
      convert hm' using 1 <;> ring
    exact hb.trans (add_le_add hprogress hdrop)
  have he := offdiagonal_fixed_dimension_envelope (j+k) b L (J.card : ℝ) z C (B*Real.sqrt Cd) C₀
    hLone (by positivity) hLz hC (by positivity) hC₀ hKL
  exact hraw.trans (by convert he using 1 <;> ring)

#print axioms marked_offdiagonal_vanishing_envelope
#print axioms marked_pair_test_uniform_bound
end PrimeShifts
