module
public import MomentConditionedDiagonal
public import MomentConditionedPointBound
public import MomentIntervalSecond
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The complex conditioned scale is the real density parameter to the
number of distinct shifts. -/
theorem conditioned_scale_eq_real (L : ℝ) (W t : ℕ) :
    (L:ℂ)^(-(t:ℤ)) * ((W:ℂ)/(Nat.totient W:ℂ))^t =
      (((((W:ℝ)/(Nat.totient W:ℝ))/L)^t : ℝ) : ℂ) := by
  push_cast
  simp only [zpow_neg,zpow_natCast,div_pow]
  ring

/-- Every diagonal conditioned subset correlation has the square-integral
main term, with qW progression error and relative Fourier error explicit. -/
theorem conditioned_diagonal_subset_point_bound
    (M j : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (S : Finset ℤ) (hs : S.card = j)
      (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y : ℝ) (b : ℕ),
      1 ≤ D → (D:ℝ) ≤ L^2 →
      (∀ i, (Fin.append (S.orderEmbOfFin hs) (S.orderEmbOfFin hs)) i ≠ 0) →
      (∀ i, |(Fin.append (S.orderEmbOfFin hs) (S.orderEmbOfFin hs)) i| ≤ D) →
      Real.exp ((ρ+ρ)*L) ≤ N → 0 < Y → (∀ p ∈ P, p.Prime ∧ N < p) →
      let W := primorial (smallRadiusCutoff L)
      b < W → b.Coprime W →
      let Q := (squarefreeCorrelationModuli N).filter (fun q => q.Coprime W)
      let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
      |conditionedFixedCorrelation M j j w χ L N P Y b S S - d^j *
        (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
          (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ)| ≤
        H * (∑ q ∈ Q, ((2 ^ (j+j)) ^ q.primeFactors.card : ℕ) *
          maxReducedProgressionError P Y (q*W)) / (Y / (Nat.totient W : ℝ)) + d^j * ε := by
  classical
  obtain ⟨Z,hsquare,_,_,hcorr⟩ := diagonal_conditioned_correlation_with_square
    M j w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  obtain ⟨H,hH,huniform⟩ := canonical_paired_test_uniform_bound
    M j j w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  refine ⟨H,hH,?_⟩
  intro ε hε
  filter_upwards [hcorr ε hε, eventually_gt_atTop (0:ℝ)] with L hL hLpos
  intro S hs D N P Y b hD hDle hnz hbound hN hY hp W hb hbc
  have h := hL (Fin.append (S.orderEmbOfFin hs) (S.orderEmbOfFin hs)) D N P Y H b
    hD hDle hnz hbound hN hY hH (fun d _ => huniform L hLpos d) hp hb hbc
  dsimp only at h
  rw [hsquare (S.orderEmbOfFin hs) (S.orderEmbOfFin hs).injective] at h
  have hcard : (shiftValues (Fin.append (S.orderEmbOfFin hs) (S.orderEmbOfFin hs))).card = j := by
    rw [paired_shiftValues_eq_union S S hs hs, Finset.union_self, hs]
  rw [hcard, conditioned_scale_norm L W j hLpos, conditioned_scale_eq_real] at h
  simpa only [conditionedFixedCorrelation, dite_eq_left hs,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using h

/-- Diagonal correlations aggregate to the class binomial coefficient times
the square integral, with explicit progression and relative Fourier errors. -/
theorem conditioned_diagonal_sum_bound
    (M j : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (J : Finset ℤ) (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y : ℝ) (b : ℕ),
      1 ≤ D → (D:ℝ) ≤ L^2 → (∀ a ∈ J, a ≠ 0) → (∀ a ∈ J, |a| ≤ D) →
      Real.exp ((ρ+ρ)*L) ≤ N → 0 < Y → (∀ p ∈ P, p.Prime ∧ N < p) →
      let W := primorial (smallRadiusCutoff L)
      b < W → b.Coprime W →
      let Q := (squarefreeCorrelationModuli N).filter (fun q => q.Coprime W)
      let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
      |(∑ S ∈ J.powersetCard j, conditionedFixedCorrelation M j j w χ L N P Y b S S) -
        ((J.card.choose j:ℕ):ℝ) * d^j *
          (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
            (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ)| ≤
        ((J.card.choose j:ℕ):ℝ) *
          (H * (∑ q ∈ Q, ((2 ^ (j+j)) ^ q.primeFactors.card : ℕ) *
            maxReducedProgressionError P Y (q*W)) / (Y / (Nat.totient W : ℝ))) +
        ((J.card.choose j:ℕ):ℝ) * d^j * ε := by
  classical
  obtain ⟨H,hH,hpoint⟩ := conditioned_diagonal_subset_point_bound
    M j w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  refine ⟨H,hH,?_⟩
  intro ε hε
  filter_upwards [hpoint ε hε] with L hL
  intro J D N P Y b hD hDle hnz hbound hN hY hp W hb hbc
  let Q := (squarefreeCorrelationModuli N).filter (fun q => q.Coprime W)
  let d : ℝ := ((W:ℝ)/(Nat.totient W:ℝ))/L
  let A : ℝ := H * (∑ q ∈ Q, ((2 ^ (j+j)) ^ q.primeFactors.card : ℕ) *
    maxReducedProgressionError P Y (q*W)) / (Y / (Nat.totient W : ℝ))
  let q : ℝ := ∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
    (lightTruncatedSimplexIntegrand M j w χ u)^2
  have hpoint' : ∀ S ∈ J.powersetCard j,
      |conditionedFixedCorrelation M j j w χ L N P Y b S S - d^j*q| ≤ A + d^j*ε := by
    intro S hS
    obtain ⟨hSJ,hs⟩ := Finset.mem_powersetCard.mp hS
    obtain ⟨hnz',hbound'⟩ := appended_subset_shifts_bounded J S S D hs hs hSJ hSJ hnz hbound
    have hh := hL S hs D N P Y b hD hDle hnz' hbound' hN hY hp hb hbc
    exact hh
  have hsum := Finset.abs_sum_le_sum_abs (s := J.powersetCard j)
    (f := fun S => conditionedFixedCorrelation M j j w χ L N P Y b S S - d^j*q)
  have hmajor : (∑ S ∈ J.powersetCard j,
      |conditionedFixedCorrelation M j j w χ L N P Y b S S - d^j*q|) ≤
      ∑ _S ∈ J.powersetCard j, (A + d^j*ε) := Finset.sum_le_sum hpoint'
  have hresult := hsum.trans hmajor
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_powersetCard] at hresult
  dsimp [Q,d,A,q] at *
  convert hresult using 1 <;> ring

#print axioms conditioned_scale_eq_real
#print axioms conditioned_diagonal_subset_point_bound
#print axioms conditioned_diagonal_sum_bound
end PrimeShifts
