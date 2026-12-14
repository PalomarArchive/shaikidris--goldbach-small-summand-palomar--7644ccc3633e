module
public import MomentMarkedDiagonalScale
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- The actual fixed-dimensional diagonal sum has a vanishing error envelope
under the explicit progression-saving input. -/
theorem marked_diagonal_vanishing_envelope
    (M j : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C B Cd : ℝ, ∃ b : ℕ, 0 ≤ C ∧ 0 ≤ B ∧ 0 ≤ Cd ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (J : Finset ℤ) (a : ℤ) (D : ℤ) (N : ℕ) (P : Finset ℕ)
      (Y A z : ℝ) (E : ℕ → ℝ) (R : ℕ),
      a ∉ J → (J.card : ℝ) ≤ C₀*L → L ≤ z →
      1 ≤ D → (D : ℝ) ≤ Real.exp L →
      (∀ S ∈ J.powersetCard j, (∀ t, markedShift a (markedSubsetList j S) t ≠ 0) ∧
        (∀ t, |markedShift a (markedSubsetList j S) t| ≤ D)) →
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ ((N^4 : ℕ) : ℝ) →
      2 ≤ N^4 → 1 ≤ Real.log ((N^4 : ℕ) : ℝ) → 0 < Y → 1 ≤ z → Real.log ((N^4 : ℕ) : ℝ) ≤ z →
      0 ≤ A → A ≤ Y*z^R → (∀ q, 0 ≤ E q) →
      (∀ q ∈ squarefreeCorrelationModuli (N^4), E q ≤ A/q) →
      (∑ q ∈ squarefreeCorrelationModuli (N^4), E q) ≤
        Y / z^(2*(j+1)+R+⌈((2:ℝ)^((1+1)+(j+j)))^2⌉₊) →
      (∀ p ∈ P, p.Prime ∧ N^4 < p) →
      (∀ q ∈ squarefreeCorrelationModuli (N^4), ∀ c < q, c.Coprime q →
        |logPrimeResidue P q c - Y / q.totient| ≤ E q) →
      |(∑ S ∈ J.powersetCard j, markedAllPairCorrelation M N w χ G L Y P a (S,S)) -
        (∑ S ∈ J.powersetCard j, ((markedScale L a (markedSubsetList j S) * markedSingular a (markedSubsetList j S)) * (markedSquareCoefficient M j w χ G : ℂ)).re)| ≤
        (C₀^j * (B * Real.sqrt Cd)) / L +
        (C * C₀^j) * ((Real.log L)^b / Real.sqrt L) := by
  classical
  obtain ⟨C,b,hC,hcorr⟩ := marked_diagonal_actual_block
    M j w χ G ρ r hρ hr hw hwcompact hχ hcut hvanish hG hGc hGs
  obtain ⟨B,hB,hbound⟩ := marked_pair_test_uniform_bound M j j w χ G ρ r hρ hr
    hw hwcompact hχ hcut hvanish hG hGc hGs
  obtain ⟨Cd,hCd,hsaving⟩ := correlation_progression_error_saving ((1+1)+(j+j))
  refine ⟨C,B,Cd,b,hC,hB,hCd,?_⟩
  filter_upwards [hcorr, eventually_ge_atTop (1:ℝ)] with L hL hLone
  intro J a D N P Y A z E R ha hKL hLz hD hDexp hshift hN hN2 hlog hY hz hlogz hA hAbound hE hpoint hsum hP hAP
  have hLpos : 0 < L := by linarith
  have hb := hL J a D N P Y B E ha hD hDexp hshift hN hY hB
    (fun d _ => hbound L hLpos d) hE hP hAP
  have hsaving' := hsaving (N^4) E Y A z (j+1) R hN2 hlog hY hz hlogz hA hAbound
    (fun q _ => hE q) hpoint hsum
  let U : ℝ := B * (∑ q ∈ squarefreeCorrelationModuli (N^4),
    ((2 ^ ((1+1)+(j+j))) ^ q.primeFactors.card : ℕ) * E q) / Y
  let R' : ℝ := C * (Real.log L)^b / Real.sqrt L
  have hU : 0 ≤ U := by
    dsimp [U]
    have hs : 0 ≤ ∑ q ∈ squarefreeCorrelationModuli (N^4),
        (((2 ^ ((1+1)+(j+j))) ^ q.primeFactors.card : ℕ) : ℝ) * E q := by
      apply Finset.sum_nonneg
      intro q hq
      exact mul_nonneg (by positivity) (hE q)
    exact div_nonneg (mul_nonneg hB hs) hY.le
  have hR : 0 ≤ R' := by
    dsimp [R']
    have hlog0 := Real.log_nonneg hLone
    positivity
  have hcard : ((J.card.choose j : ℕ) : ℝ) ≤ (J.card : ℝ)^j := by
    exact_mod_cast Nat.choose_le_pow J.card j
  have hscale := marked_diagonal_scale_sum_linear j J a ha L C₀ hLone hC₀ hKL
  have hm := mul_le_mul_of_nonneg_left hsaving' hB
  have hm' := mul_le_mul_of_nonneg_left hm (show 0 ≤ (J.card : ℝ)^j by positivity)
  have hprogress : ((J.card.choose j : ℕ) : ℝ) * U ≤
      (J.card : ℝ)^j * ((B * Real.sqrt Cd) / z^(j+1)) := by
    calc
      _ ≤ (J.card : ℝ)^j * U := mul_le_mul_of_nonneg_right hcard hU
      _ ≤ _ := by dsimp [U]; convert hm' using 1 <;> ring
  have hfourier : R' * (∑ S ∈ J.powersetCard j, ‖markedScale L a (markedSubsetList j S)‖) ≤ R' * (C₀^j / L) :=
    mul_le_mul_of_nonneg_left hscale hR
  have hinv : L⁻¹ ≤ 1 := (inv_le_one₀ hLpos).2 hLone
  have hdrop : R' * (C₀^j / L) ≤ R' * C₀^j := by
    have hh : C₀^j / L ≤ C₀^j := by
      rw [div_eq_mul_inv]
      nlinarith [pow_nonneg hC₀ j]
    exact mul_le_mul_of_nonneg_left hh hR
  have he : (∑ S ∈ J.powersetCard j, (U + C * (Real.log L)^b *
      (‖markedScale L a (markedSubsetList j S)‖ / Real.sqrt L))) =
      ((J.card.choose j : ℕ) : ℝ) * U + R' * (∑ S ∈ J.powersetCard j, ‖markedScale L a (markedSubsetList j S)‖) := by
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_powersetCard,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro S hS
    dsimp [R']
    ring
  change |(∑ S ∈ J.powersetCard j, markedAllPairCorrelation M N w χ G L Y P a (S,S)) -
        (∑ S ∈ J.powersetCard j, ((markedScale L a (markedSubsetList j S) * markedSingular a (markedSubsetList j S)) * (markedSquareCoefficient M j w χ G : ℂ)).re)| ≤
      ∑ S ∈ J.powersetCard j, (U + C * (Real.log L)^b * (‖markedScale L a (markedSubsetList j S)‖ / Real.sqrt L)) at hb
  rw [he] at hb
  have hraw := hb.trans (add_le_add hprogress (hfourier.trans hdrop))
  have hfirst : (J.card : ℝ)^j * ((B * Real.sqrt Cd) / z^(j+1)) ≤ (C₀^j * (B * Real.sqrt Cd)) / L := by
    have hh := offdiagonal_fixed_dimension_envelope j 0 L (J.card : ℝ) z 0 (B*Real.sqrt Cd) C₀
      hLone (by positivity) hLz (by positivity) (by positivity) hC₀ hKL
    simpa using hh
  apply hraw.trans
  have hres := add_le_add_right hfirst (R' * C₀^j)
  convert hres using 1 <;> dsimp [R'] <;> ring

#print axioms marked_diagonal_vanishing_envelope
end PrimeShifts
