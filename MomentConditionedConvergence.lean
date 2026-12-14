module
public import MomentConditionedLimits
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Arbitrarily small uniform remainders combine with a vanishing error. -/
theorem tendsto_zero_of_vanishing_plus_small (f g : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hg : Tendsto g atTop (𝓝 0))
    (hb : ∀ ε > 0, ∀ᶠ L in atTop, |f L| ≤ g L + ε*C) :
    Tendsto f atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let ε := δ / (2 * (C+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall := (Metric.tendsto_nhds.mp hg) (δ/2) (by positivity)
  filter_upwards [hb ε hε, hsmall] with L hbound hgs
  simp only [Real.dist_eq, sub_zero] at hgs ⊢
  have hg' : g L < δ/2 := lt_of_le_of_lt (le_abs_self _) hgs
  have hpart : ε*C ≤ δ/2 := by
    dsimp [ε]
    have hc : 0 < 2*(C+1) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hc]
    nlinarith
  linarith

noncomputable def conditionedProgressionError (s : ℕ) (N : ℕ) (P : Finset ℕ)
    (Y L : ℝ) : ℝ :=
  let W := primorial (smallRadiusCutoff L)
  (∑ q ∈ (squarefreeCorrelationModuli (N*N)).filter (fun q => q.Coprime W),
    ((2^s)^q.primeFactors.card : ℕ) * maxReducedProgressionError P Y (q*W)) /
      (Y / (Nat.totient W : ℝ))

/-- A concrete conditioned block vanishes if its actual weighted progression
error vanishes and the total class-density parameter stays bounded. -/
theorem conditioned_off_block_tendsto
    (M j k : ℕ) (w χ : ℝ → ℝ) (ρ r C₀ : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (N : ℝ → ℕ)
    (P : ℝ → Finset ℕ) (Y : ℝ → ℝ) (b : ℝ → ℕ)
    (hdata : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L : ℝ) ≤ L^2 ∧
      (∀ a ∈ J L, a ≠ 0 ∧ |a| ≤ D L) ∧
      Real.exp ((ρ+ρ)*L) ≤ (N L)*(N L) ∧ 0 < Y L ∧
      (∀ p ∈ P L, p.Prime ∧ N L*N L < p) ∧
      b L < primorial (smallRadiusCutoff L) ∧
      (b L).Coprime (primorial (smallRadiusCutoff L)) ∧
      (J L).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀)
    (hprog : Tendsto (fun L : ℝ => ((J L).card : ℝ)^(j+k) *
      conditionedProgressionError (j+k) (N L) (P L) (Y L) L) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ => conditionedOffBlock M j k w χ (J L) (N L) (P L) (Y L) L (b L)) atTop (𝓝 0) := by
  classical
  obtain ⟨H,hH,hest⟩ := conditioned_offdiagonal_sum_bound M j k w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  let G : ℝ := ∑ t ∈ Finset.range (j+k+1), (4*C₀)^t
  have hG : 0 ≤ G := by dsimp [G]; positivity
  apply tendsto_zero_of_vanishing_plus_small _ (fun L => H * (((J L).card:ℝ)^(j+k) * conditionedProgressionError (j+k) (N L) (P L) (Y L) L)) G hG
  · simpa using (tendsto_const_nhds (x := H)).mul hprog
  intro ε hε
  filter_upwards [hdata,hest ε hε] with L hd he
  rcases hd with ⟨hL,hD,hDle,hshift,hN,hY,hP,hb,hbc,hbudget⟩
  let Q := ((J L).powerset.filter (fun S => S.card = j)).product
    ((J L).powerset.filter (fun T => T.card = k)) |>.filter (fun p => p.1 ≠ p.2)
  have hQ : Q ⊆ (J L).powerset.product (J L).powerset := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).1
    have ⟨hs,ht⟩ := Finset.mem_product.mp hp'
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hs).1,(Finset.mem_filter.mp ht).1⟩
  have hdim : ∀ p ∈ Q, p.1.card = j ∧ p.2.card = k ∧ p.1 ≠ p.2 := by
    intro p hp
    have ⟨hp',hne⟩ := Finset.mem_filter.mp hp
    have ⟨hs,ht⟩ := Finset.mem_product.mp hp'
    exact ⟨(Finset.mem_filter.mp hs).2,(Finset.mem_filter.mp ht).2,hne⟩
  have hsh : ∀ (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = k), (S,T) ∈ Q →
      (∀ i, (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i ≠ 0) ∧
      (∀ i, |(Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i| ≤ D L) := by
    intro S T hs ht hp
    have hp' := hQ hp
    have ⟨hS,hT⟩ := Finset.mem_product.mp hp'
    exact appended_subset_shifts_bounded (J L) S T (D L) hs ht
      (Finset.mem_powerset.mp hS) (Finset.mem_powerset.mp hT)
      (fun a ha => (hshift a ha).1) (fun a ha => (hshift a ha).2)
  have hh := he (J L) Q (D L) (N L*N L) (P L) (Y L) (b L) hQ hdim hD hDle
    (by simpa only [Nat.cast_mul] using hN) hY hP hsh hb hbc
  let d : ℝ := ((primorial (smallRadiusCutoff L):ℝ) /
    (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hbase : 4*(J L).card*d ≤ 4*C₀ := by nlinarith
  have hbase0 : 0 ≤ 4*((J L).card:ℝ)*d := by positivity
  have hgeom : (∑ t ∈ Finset.range (j+k+1), (4*((J L).card:ℝ)*d)^t) ≤ G := by
    dsimp [G]
    exact Finset.sum_le_sum (fun t ht => pow_le_pow_left₀ hbase0 hbase t)
  have hh' : |conditionedOffBlock M j k w χ (J L) (N L) (P L) (Y L) L (b L)| ≤
      H * (((J L).card:ℝ)^(j+k) * conditionedProgressionError (j+k) (N L) (P L) (Y L) L) + ε*G := by
    dsimp only [conditionedOffBlock, conditionedProgressionError]
    dsimp only [Q, d] at hh hgeom
    have halg : ((J L).card:ℝ)^(j+k) * (H * (∑ q ∈ (squarefreeCorrelationModuli (N L*N L)).filter (fun q => q.Coprime (primorial (smallRadiusCutoff L))), ((2^(j+k))^q.primeFactors.card : ℕ) * maxReducedProgressionError (P L) (Y L) (q * primorial (smallRadiusCutoff L))) / (Y L / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))) = H * (((J L).card:ℝ)^(j+k) * ((∑ q ∈ (squarefreeCorrelationModuli (N L*N L)).filter (fun q => q.Coprime (primorial (smallRadiusCutoff L))), ((2^(j+k))^q.primeFactors.card : ℕ) * maxReducedProgressionError (P L) (Y L) (q * primorial (smallRadiusCutoff L))) / (Y L / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)))) := by ring
    rw [halg] at hh
    apply hh.trans
    gcongr
  exact hh'

/-- The diagonal block has its prescribed class main term in the same
weighted-progression regime. -/
theorem conditioned_diag_block_tendsto
    (M j : ℕ) (w χ : ℝ → ℝ) (ρ r C₀ : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (N : ℝ → ℕ)
    (P : ℝ → Finset ℕ) (Y : ℝ → ℝ) (b : ℝ → ℕ)
    (hdata : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L : ℝ) ≤ L^2 ∧
      (∀ a ∈ J L, a ≠ 0 ∧ |a| ≤ D L) ∧
      Real.exp ((ρ+ρ)*L) ≤ (N L)*(N L) ∧ 0 < Y L ∧
      (∀ p ∈ P L, p.Prime ∧ N L*N L < p) ∧
      b L < primorial (smallRadiusCutoff L) ∧
      (b L).Coprime (primorial (smallRadiusCutoff L)) ∧
      (J L).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀)
    (hprog : Tendsto (fun L : ℝ => (((J L).card.choose j : ℕ):ℝ) *
      conditionedProgressionError (j+j) (N L) (P L) (Y L) L) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ => conditionedDiagBlock M j w χ (J L) (N L) (P L) (Y L) L (b L) -
      conditionedClassMain M j w χ (J L) L) atTop (𝓝 0) := by
  classical
  obtain ⟨H,hH,hest⟩ := conditioned_diagonal_sum_bound M j w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  apply tendsto_zero_of_vanishing_plus_small _ (fun L => H * ((((J L).card.choose j : ℕ):ℝ) *
    conditionedProgressionError (j+j) (N L) (P L) (Y L) L)) (C₀^j) (by positivity)
  · simpa using (tendsto_const_nhds (x := H)).mul hprog
  intro ε hε
  filter_upwards [hdata,hest ε hε] with L hd he
  rcases hd with ⟨hL,hD,hDle,hshift,hN,hY,hP,hb,hbc,hbudget⟩
  have hh := he (J L) (D L) (N L*N L) (P L) (Y L) (b L) hD hDle
    (fun a ha => (hshift a ha).1) (fun a ha => (hshift a ha).2)
    (by simpa only [Nat.cast_mul] using hN) hY hP hb hbc
  let d : ℝ := ((primorial (smallRadiusCutoff L):ℝ) /
    (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hchoose : (((J L).card.choose j : ℕ):ℝ) ≤ ((J L).card:ℝ)^j := by
    exact_mod_cast Nat.choose_le_pow (J L).card j
  have hp : (((J L).card.choose j : ℕ):ℝ) * d^j ≤ C₀^j := by
    calc
      _ ≤ ((J L).card:ℝ)^j*d^j := mul_le_mul_of_nonneg_right hchoose (pow_nonneg hd0 _)
      _ = (((J L).card:ℝ)*d)^j := by rw [mul_pow]
      _ ≤ C₀^j := pow_le_pow_left₀ (mul_nonneg (by positivity) hd0) hbudget j
  have hh' : |conditionedDiagBlock M j w χ (J L) (N L) (P L) (Y L) L (b L) -
      conditionedClassMain M j w χ (J L) L| ≤
      H * ((((J L).card.choose j:ℕ):ℝ) * conditionedProgressionError (j+j) (N L) (P L) (Y L) L) + ε*C₀^j := by
    dsimp only [conditionedDiagBlock, conditionedClassMain, conditionedProgressionError]
    dsimp only [d] at hp
    have halg : (((J L).card.choose j:ℕ):ℝ) * (H * (∑ q ∈ (squarefreeCorrelationModuli (N L*N L)).filter (fun q => q.Coprime (primorial (smallRadiusCutoff L))), ((2^(j+j))^q.primeFactors.card : ℕ) * maxReducedProgressionError (P L) (Y L) (q * primorial (smallRadiusCutoff L))) / (Y L / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))) = H * ((((J L).card.choose j:ℕ):ℝ) * ((∑ q ∈ (squarefreeCorrelationModuli (N L*N L)).filter (fun q => q.Coprime (primorial (smallRadiusCutoff L))), ((2^(j+j))^q.primeFactors.card : ℕ) * maxReducedProgressionError (P L) (Y L) (q * primorial (smallRadiusCutoff L))) / (Y L / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)))) := by ring
    dsimp only at hh
    rw [halg] at hh
    apply hh.trans
    nlinarith [mul_le_mul_of_nonneg_right hp hε.le]
  exact hh'

/-- The actual conditioned second moment has the finite class main term,
provided the weighted qW progression discrepancies vanish. -/
theorem conditioned_second_moment_of_progression_errors
    (M : ℕ) (w χ : ℝ → ℝ) (ρ r C₀ : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (N : ℝ → ℕ)
    (P : ℝ → Finset ℕ) (Y : ℝ → ℝ) (b : ℝ → ℕ)
    (hbase : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ a ∈ J L, shiftGoodInClass (primorial (smallRadiusCutoff L)) (b L) a) ∧
      (∀ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
        ∀ a ∈ J L, (n:ℤ)+a ≠ 0))
    (hdata : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L : ℝ) ≤ L^2 ∧
      (∀ a ∈ J L, a ≠ 0 ∧ |a| ≤ D L) ∧
      Real.exp ((ρ+ρ)*L) ≤ (N L)*(N L) ∧ 0 < Y L ∧
      (∀ p ∈ P L, p.Prime ∧ N L*N L < p) ∧
      b L < primorial (smallRadiusCutoff L) ∧
      (b L).Coprime (primorial (smallRadiusCutoff L)) ∧
      (J L).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀)
    (hdiag : ∀ j ≤ M, Tendsto (fun L : ℝ => (((J L).card.choose j : ℕ):ℝ) *
      conditionedProgressionError (j+j) (N L) (P L) (Y L) L) atTop (𝓝 0))
    (hoff : ∀ j ≤ M, ∀ k ≤ M, Tendsto (fun L : ℝ => ((J L).card : ℝ)^(j+k) *
      conditionedProgressionError (j+k) (N L) (P L) (Y L) L) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ =>
      (∑ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b L),
        Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^2) /
          (Y L / (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) -
      ∑ j ∈ Finset.range (M+1), conditionedClassMain M j w χ (J L) L) atTop (𝓝 0) := by
  apply conditioned_second_moment_of_block_limits M w χ ρ J N P Y b hcut hbase
  · intro j hj
    exact conditioned_diag_block_tendsto M j w χ ρ r C₀ hρ hr hC₀ hw hwcompact hχ hcut hvanish J D N P Y b hdata (hdiag j hj)
  · intro j hj k hk
    exact conditioned_off_block_tendsto M j k w χ ρ r C₀ hρ hr hC₀ hw hwcompact hχ hcut hvanish J D N P Y b hdata (hoff j hj k hk)

#print axioms conditioned_second_moment_of_progression_errors

#print axioms conditioned_diag_block_tendsto

#print axioms tendsto_zero_of_vanishing_plus_small
#print axioms conditioned_off_block_tendsto
end PrimeShifts
