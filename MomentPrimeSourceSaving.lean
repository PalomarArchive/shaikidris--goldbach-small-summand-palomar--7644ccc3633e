module
public import MomentPrimeSourceUniform
public import MomentOffdiagLimit
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The actual diagonal prime-source moment has a vanishing envelope under
explicit unweighted progression-saving hypotheses. -/
theorem fixed_dimension_prime_source_vanishing_envelope
    (M j : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C B Cd : ℝ, ∃ b : ℕ, 0 ≤ C ∧ 0 ≤ B ∧ 0 ≤ Cd ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (J : Finset ℤ)
      (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y A z : ℝ) (E : ℕ → ℝ) (R : ℕ),
      (J.card : ℝ) ≤ C₀*L → L ≤ z →
      1 ≤ D → (D : ℝ) ≤ Real.exp L → Real.exp ((ρ+ρ)*L) ≤ N →
      2 ≤ N → 1 ≤ Real.log N → 0 < Y → 1 ≤ z → Real.log N ≤ z →
      0 ≤ A → A ≤ Y*z^R → (∀ q, 0 ≤ E q) →
      (∀ q ∈ squarefreeCorrelationModuli N, E q ≤ A/q) →
      (∑ q ∈ squarefreeCorrelationModuli N, E q) ≤
        Y / z^(2*(j+j+1)+R+⌈((2:ℝ)^(j+j))^2⌉₊) →
      (∀ p ∈ P, p.Prime ∧ N < p) →
      (∀ q ∈ squarefreeCorrelationModuli N, ∀ a < q, a.Coprime q →
        |logPrimeResidue P q a - Y / q.totient| ≤ E q) →
      (∀ (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = j), S ⊆ J → T ⊆ J →
        (∀ i, (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i ≠ 0) ∧
        (∀ i, |(Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i| ≤ D)) →
      |(∑ S ∈ J.powerset.filter (fun S => S.card = j),
        ∑ T ∈ J.powerset.filter (fun T => T.card = j),
          fixedDimensionCorrelation M j j w χ L N P Y (S,T)) -
        (∑ S ∈ J.powerset.filter (fun S => S.card = j),
          (fixedDimensionWeight j L S S).re) *
        (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
          (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ)| ≤
        (C₀^(j+j) * (B * Real.sqrt Cd)) / L +
        (C * ∑ t ∈ Finset.range (j+j+1), (4*C₀)^t) * ((Real.log L)^b / Real.sqrt L) := by
  obtain ⟨C,B,b,hC,hB,hcorr⟩ := fixed_dimension_prime_source_uniform_bound
    M j w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  obtain ⟨Cd,hCd,hsaving⟩ := correlation_progression_error_saving (j+j)
  refine ⟨C,B,Cd,b,hC,hB,hCd,?_⟩
  filter_upwards [hcorr, eventually_ge_atTop (1:ℝ)] with L hL hLone
  intro J D N P Y A z E R hKL hLz hD hDexp hN hN2 hlog hY hz hlogz hA hAbound hE hpoint hsum hP hAP hshift
  have hb := hL J D N P Y E hD hDexp hN hY hE hP hAP hshift
  dsimp only at hb
  have hsaving' := hsaving N E Y A z (j+j+1) R hN2 hlog hY hz hlogz hA hAbound
    (fun q _ => hE q) hpoint hsum
  have hscale : 0 ≤ (J.card : ℝ)^(j+j) := by positivity
  have hm := mul_le_mul_of_nonneg_left hsaving' hB
  have hm' := mul_le_mul_of_nonneg_left hm hscale
  have heq : (J.card : ℝ)^(j+j) *
      (B * (∑ q ∈ squarefreeCorrelationModuli N,
        (((2^(j+j))^q.primeFactors.card : ℕ) : ℝ) * E q) / Y) =
      (J.card : ℝ)^(j+j) *
      (B * ((∑ q ∈ squarefreeCorrelationModuli N,
        (((2^(j+j))^q.primeFactors.card : ℕ) : ℝ) * E q) / Y)) := by ring
  rw [heq] at hb
  have ht := add_le_add_right hm' ((C * (Real.log L)^b / Real.sqrt L) *
    ∑ t ∈ Finset.range (j+j+1), ((4 * J.card : ℝ) / L)^t)
  have hraw : _ := hb.trans (by convert ht using 1 <;> ring)
  have he := offdiagonal_fixed_dimension_envelope (j+j) b L (J.card : ℝ) z C (B*Real.sqrt Cd) C₀
    hLone (by positivity) hLz hC (by positivity) hC₀ hKL
  exact hraw.trans (by convert he using 1 <;> ring)

#print axioms fixed_dimension_prime_source_vanishing_envelope
end PrimeShifts
