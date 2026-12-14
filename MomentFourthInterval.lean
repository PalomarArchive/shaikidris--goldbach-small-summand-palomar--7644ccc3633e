module
public import MomentFourthMaxSaving
public import MomentProgressionInput
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The standard reduced-class maximum error supplies the pointwise and
normalization hypotheses at any explicit modulus cutoff. -/
theorem fourth_interval_max_error_envelope :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q X Y : ℕ) (P : Finset ℕ) (z : ℝ),
      2 ≤ Q → 1 ≤ Real.log (Q:ℝ) → 1 ≤ z → C ≤ z →
      Real.log (Q:ℝ) ≤ z → Real.log (X+Y) ≤ z → Q ≤ Y →
      (∀ p ∈ P, p.Prime ∧ X ≤ p ∧ p ≤ X+Y) →
      0 < (Y:ℝ) ∧ 0 ≤ C*(Y:ℝ)*z^2 ∧ C*(Y:ℝ)*z^2 ≤ (Y:ℝ)*z^3 ∧
      (∀ q, 0 ≤ maxReducedProgressionError P Y q) ∧
      (∀ q ∈ squarefreeCorrelationModuli Q,
        maxReducedProgressionError P Y q ≤ (C*(Y:ℝ)*z^2)/q) ∧
      (∀ q ∈ squarefreeCorrelationModuli Q, ∀ a < q, a.Coprime q →
        |logPrimeResidue P q a - (Y:ℝ)/q.totient| ≤ maxReducedProgressionError P Y q) := by
  obtain ⟨C,hC,hpoint⟩ := maxReducedProgressionError_pointwise
  refine ⟨C,hC,?_⟩
  intro Q X Y P z hQ hlog hz hCz hlogz htop hQY hP
  have hY : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hA : 0 ≤ C*(Y:ℝ)*z^2 := by positivity
  have hAbound : C*(Y:ℝ)*z^2 ≤ (Y:ℝ)*z^3 := by
    have hh := mul_le_mul_of_nonneg_right hCz (show 0 ≤ (Y:ℝ)*z^2 by positivity)
    nlinarith
  refine ⟨hY,hA,hAbound,?_,?_,?_⟩
  · intro q
    exact maxReducedProgressionError_nonneg P Y q
  · intro q hq
    have hq' := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    exact hpoint X Y Q q P z hQ hlog hz hlogz htop hq'.1 hq'.2 (hq'.2.trans hQY) hP
  · intro q hq a ha hac
    exact reduced_progression_error_le_max P Y q a ha hac

/-- The normalized fourth moment is uniformly bounded when the actual
interval's maximum reduced-class discrepancy has one displayed saving. -/
theorem normalized_fourth_moment_of_interval_saving
    (M : ℕ) (w χ : ℝ → ℝ) (ρ A C₀ : ℝ)
    (hρ : 0 < ρ) (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ L : ℝ in atTop, ∀ (J : Finset ℤ) (D : ℤ) (K N X Y : ℕ)
      (P : Finset ℕ) (z : ℝ),
      (∀ a ∈ J, a ≠ 0) → 1 ≤ D → (∀ a ∈ J, |a| ≤ D) → (D:ℝ) ≤ Real.exp L →
      3 ≤ K → 1 ≤ Real.log K → Real.log (2*(D:ℝ)) ≤ A*K →
      (J.card:ℝ) * ((∏ p ∈ primeCutoff K, (p:ℝ)/((p:ℝ)-1))/L) ≤ C₀ →
      (J.card:ℝ) ≤ C₀*L → L ≤ z → 0 < L → Real.exp (ρ*L) ≤ N →
      2 ≤ N^4 → 1 ≤ Real.log ((N^4:ℕ):ℝ) → 1 ≤ z →
      Real.log ((N^4:ℕ):ℝ) ≤ z → Real.log (X+Y) ≤ z → N^4 ≤ Y →
      (∀ p ∈ P, p.Prime ∧ X ≤ p ∧ p ≤ X+Y ∧ N^4 < p) →
      (∀ n ∈ P, ∀ a ∈ J, (n:ℤ)+a ≠ 0) →
      (∑ q ∈ squarefreeCorrelationModuli (N^4), maxReducedProgressionError P Y q) ≤
        (Y:ℝ) / z^(2*(4*M+1)+3+⌈((2:ℝ)^(4*M))^2⌉₊) →
      |(∑ n ∈ P, Real.log n * (fullSimplexDivisorWeight n M w χ L J)^4) / (Y:ℝ)| ≤ H := by
  obtain ⟨H,hH,hbound⟩ := normalized_fourth_moment_of_max_saving M w χ ρ A C₀ hρ hA hC₀ hw hwcompact hχ hcut
  obtain ⟨C,hC,hpoint⟩ := fourth_interval_max_error_envelope
  refine ⟨H,hH,?_⟩
  filter_upwards [hbound,eventually_ge_atTop C] with L hLbound hLC
  intro J D K N X Y P z hnz hD hsh hDexp hK hlogK hscale hsize hKL hLz hL hN hN2 hlogN hz hlogz htop hNY hP htarget hsum
  have hp : ∀ p ∈ P, p.Prime ∧ X ≤ p ∧ p ≤ X+Y := by
    intro p hp
    exact ⟨(hP p hp).1,(hP p hp).2.1,(hP p hp).2.2.1⟩
  obtain ⟨hY,hA,hAbound,hE,hEpoint,hAP⟩ :=
    hpoint (N^4) X Y P z hN2 hlogN hz (le_trans hLC hLz) hlogz htop hNY hp
  apply hLbound J D K N P (Y:ℝ) (C*(Y:ℝ)*z^2) z (maxReducedProgressionError P Y) 3
    hnz hD hsh hDexp hK hlogK hscale hsize hKL hLz hL hN hN2 hlogN hY hz hlogz hA hAbound hE hEpoint hsum
  · intro p hp
    exact ⟨(hP p hp).1,(hP p hp).2.2.2⟩
  · exact htarget
  · exact hAP

#print axioms normalized_fourth_moment_of_interval_saving
#print axioms fourth_interval_max_error_envelope
end PrimeShifts
