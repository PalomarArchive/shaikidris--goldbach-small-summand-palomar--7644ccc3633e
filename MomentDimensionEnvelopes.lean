module
public import MomentSecondMomentLimits
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

noncomputable def dimensionPairFamily (J : Finset ℤ) (j k : ℕ) :
    Finset (Finset ℤ × Finset ℤ) := by
  classical
  exact (J.powerset.filter (fun S => S.card = j)).product
    (J.powerset.filter (fun T => T.card = k))

theorem dimension_pair_family_subset (J : Finset ℤ) (j k : ℕ) :
    dimensionPairFamily J j k ⊆ J.powerset.product J.powerset := by
  classical
  intro p hp
  have ⟨hs,ht⟩ := Finset.mem_product.mp hp
  exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hs).1,(Finset.mem_filter.mp ht).1⟩

theorem dimension_pair_family_offdiagonal (J : Finset ℤ) (j k : ℕ) (hjk : j ≠ k) :
    ∀ p ∈ dimensionPairFamily J j k, p.1.card = j ∧ p.2.card = k ∧ p.1 ≠ p.2 := by
  classical
  intro p hp
  have ⟨hs,ht⟩ := Finset.mem_product.mp hp
  have hs' := (Finset.mem_filter.mp hs).2
  have ht' := (Finset.mem_filter.mp ht).2
  refine ⟨hs',ht',?_⟩
  intro he
  exact hjk (hs'.symm.trans (he ▸ ht'))

theorem moment_dimension_block_eq_pair_sum (M j k : ℕ) (w χ : ℝ → ℝ)
    (J : Finset ℤ) (N : ℕ) (P : Finset ℕ) (Y L : ℝ) :
    momentDimensionBlock M j k w χ J N P Y L =
      ∑ p ∈ dimensionPairFamily J j k, fixedDimensionCorrelation M j k w χ L (N*N) P Y p := by
  classical
  simp only [momentDimensionBlock, dimensionPairFamily, Finset.product_eq_sprod, Finset.sum_product]

/-- The off-diagonal dimension block has the same vanishing envelope as the
general subset-pair theorem, with the combined divisor cutoff N². -/
theorem moment_dimension_block_offdiagonal_envelope
    (M j k : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) (hjk : j ≠ k) :
    ∃ C B Cd : ℝ, ∃ b : ℕ, 0 ≤ C ∧ 0 ≤ B ∧ 0 ≤ Cd ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (J : Finset ℤ) (D : ℤ) (N : ℕ) (P : Finset ℕ)
      (Y A z : ℝ) (E : ℕ → ℝ) (R : ℕ),
      (J.card : ℝ) ≤ C₀*L → L ≤ z →
      1 ≤ D → (D : ℝ) ≤ Real.exp L → Real.exp ((ρ+ρ)*L) ≤ N*N →
      2 ≤ N*N → 1 ≤ Real.log (N*N) → 0 < Y → 1 ≤ z → Real.log (N*N) ≤ z →
      0 ≤ A → A ≤ Y*z^R → (∀ q, 0 ≤ E q) →
      (∀ q ∈ squarefreeCorrelationModuli (N*N), E q ≤ A/q) →
      (∑ q ∈ squarefreeCorrelationModuli (N*N), E q) ≤
        Y / z^(2*(j+k+1)+R+⌈((2:ℝ)^(j+k))^2⌉₊) →
      (∀ p ∈ P, p.Prime ∧ N*N < p) →
      (∀ q ∈ squarefreeCorrelationModuli (N*N), ∀ a < q, a.Coprime q →
        |logPrimeResidue P q a - Y / q.totient| ≤ E q) →
      (∀ (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = k), S ⊆ J → T ⊆ J →
        (∀ i, (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i ≠ 0) ∧
        (∀ i, |(Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i| ≤ D)) →
      |momentDimensionBlock M j k w χ J N P Y L| ≤
        (C₀^(j+k) * (B * Real.sqrt Cd)) / L +
        (C * ∑ t ∈ Finset.range (j+k+1), (4*C₀)^t) * ((Real.log L)^b / Real.sqrt L) := by
  classical
  obtain ⟨C,B,Cd,b,hC,hB,hCd,hcorr⟩ := fixed_dimension_offdiagonal_vanishing_envelope
    M j k w χ ρ r hρ hr hw hwcompact hχ hcut hvanish C₀ hC₀
  refine ⟨C,B,Cd,b,hC,hB,hCd,?_⟩
  filter_upwards [hcorr] with L hL
  intro J D N P Y A z E R hKL hLz hD hDexp hN hN2 hlog hY hz hlogz hA hAbound hE hpoint hsum hP hAP hshift
  have hN' : Real.exp ((ρ+ρ)*L) ≤ ((N*N:ℕ):ℝ) := by simpa only [Nat.cast_mul] using hN
  have hlog' : 1 ≤ Real.log ((N*N:ℕ):ℝ) := by simpa only [Nat.cast_mul] using hlog
  have hlogz' : Real.log ((N*N:ℕ):ℝ) ≤ z := by simpa only [Nat.cast_mul] using hlogz
  rw [moment_dimension_block_eq_pair_sum]
  apply hL J (dimensionPairFamily J j k) D (N*N) P Y A z E R
    (dimension_pair_family_subset J j k) (dimension_pair_family_offdiagonal J j k hjk)
    hKL hLz hD hDexp hN' hN2 hlog' hY hz hlogz' hA hAbound hE hpoint hsum hP hAP
  intro S T hs ht hp
  have ⟨hS,hT⟩ := Finset.mem_product.mp hp
  exact hshift S T hs ht (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
    (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)

#print axioms moment_dimension_block_offdiagonal_envelope

theorem moment_dimension_block_diagonal_envelope
    (M j : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C B Cd : ℝ, ∃ b : ℕ, 0 ≤ C ∧ 0 ≤ B ∧ 0 ≤ Cd ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (J : Finset ℤ) (D : ℤ) (N : ℕ) (P : Finset ℕ)
      (Y A z : ℝ) (E : ℕ → ℝ) (R : ℕ),
      (J.card : ℝ) ≤ C₀*L → L ≤ z →
      1 ≤ D → (D : ℝ) ≤ Real.exp L → Real.exp ((ρ+ρ)*L) ≤ N*N →
      2 ≤ N*N → 1 ≤ Real.log (N*N) → 0 < Y → 1 ≤ z → Real.log (N*N) ≤ z →
      0 ≤ A → A ≤ Y*z^R → (∀ q, 0 ≤ E q) →
      (∀ q ∈ squarefreeCorrelationModuli (N*N), E q ≤ A/q) →
      (∑ q ∈ squarefreeCorrelationModuli (N*N), E q) ≤
        Y / z^(2*(j+j+1)+R+⌈((2:ℝ)^(j+j))^2⌉₊) →
      (∀ p ∈ P, p.Prime ∧ N*N < p) →
      (∀ q ∈ squarefreeCorrelationModuli (N*N), ∀ a < q, a.Coprime q →
        |logPrimeResidue P q a - Y / q.totient| ≤ E q) →
      (∀ (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = j), S ⊆ J → T ⊆ J →
        (∀ i, (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i ≠ 0) ∧
        (∀ i, |(Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i| ≤ D)) →
      |momentDimensionBlock M j j w χ J N P Y L - momentDimensionMain M j w χ J L| ≤
        (C₀^(j+j) * (B * Real.sqrt Cd)) / L +
        (C * ∑ t ∈ Finset.range (j+j+1), (4*C₀)^t) * ((Real.log L)^b / Real.sqrt L) := by
  obtain ⟨C,B,Cd,b,hC,hB,hCd,hcorr⟩ := fixed_dimension_prime_source_vanishing_envelope
    M j w χ ρ r hρ hr hw hwcompact hχ hcut hvanish C₀ hC₀
  refine ⟨C,B,Cd,b,hC,hB,hCd,?_⟩
  filter_upwards [hcorr] with L hL
  intro J D N P Y A z E R hKL hLz hD hDexp hN hN2 hlog hY hz hlogz hA hAbound hE hpoint hsum hP hAP hshift
  have hN' : Real.exp ((ρ+ρ)*L) ≤ ((N*N:ℕ):ℝ) := by simpa only [Nat.cast_mul] using hN
  have hlog' : 1 ≤ Real.log ((N*N:ℕ):ℝ) := by simpa only [Nat.cast_mul] using hlog
  have hlogz' : Real.log ((N*N:ℕ):ℝ) ≤ z := by simpa only [Nat.cast_mul] using hlogz
  simpa only [momentDimensionBlock, momentDimensionMain] using
    hL J D (N*N) P Y A z E R hKL hLz hD hDexp hN' hN2 hlog' hY hz hlogz'
      hA hAbound hE hpoint hsum hP hAP hshift

#print axioms moment_dimension_block_diagonal_envelope
end PrimeShifts
