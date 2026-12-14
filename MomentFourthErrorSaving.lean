module
public import MomentFourthDimensionCorrelation
public import MomentOffdiagLimit
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped SchwartzMap ContDiff Topology

/-- For each fixed four-block dimension, an unweighted progression saving
and a linear shift budget give an explicit vanishing error envelope. -/
theorem four_dimension_correlation_unweighted_envelope
    (M j k l m : ℕ) (w χ : ℝ → ℝ) (ρ A C₀ : ℝ)
    (hρ : 0 < ρ) (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0) :
    ∃ H B C Cd : ℝ, ∃ b : ℕ, 0 ≤ H ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ Cd ∧
      ∀ᶠ L : ℝ in atTop, ∀ (J : Finset ℤ) (D : ℤ) (K N : ℕ)
      (P : Finset ℕ) (Y A₀ z : ℝ) (E : ℕ → ℝ) (R : ℕ),
      (∀ a ∈ J, a ≠ 0) → 1 ≤ D → (∀ a ∈ J, |a| ≤ D) → (D:ℝ) ≤ Real.exp L →
      3 ≤ K → 1 ≤ Real.log K → Real.log (2*(D:ℝ)) ≤ A*K →
      (J.card:ℝ) * ((∏ p ∈ primeCutoff K, (p:ℝ)/((p:ℝ)-1))/L) ≤ C₀ →
      (J.card:ℝ) ≤ C₀*L → L ≤ z →
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ N → 2 ≤ N → 1 ≤ Real.log N →
      0 < Y → 1 ≤ z → Real.log N ≤ z → 0 ≤ A₀ → A₀ ≤ Y*z^R →
      (∀ q, 0 ≤ E q) → (∀ q ∈ squarefreeCorrelationModuli N, E q ≤ A₀/q) →
      (∑ q ∈ squarefreeCorrelationModuli N, E q) ≤
        Y / z^(2*(((j+k)+(l+m))+1)+R+⌈((2:ℝ)^((j+k)+(l+m)))^2⌉₊) →
      (∀ p ∈ P, p.Prime ∧ N < p) →
      (∀ q ∈ squarefreeCorrelationModuli N, ∀ a < q, a.Coprime q →
        |logPrimeResidue P q a - Y / q.totient| ≤ E q) →
      |∑ p ∈ fourDimensionFamily J j k l m, fourDimensionCorrelation M j k l m w χ L N P Y p| ≤
        H + ((4*C₀)^((j+k)+(l+m)) * (B*Real.sqrt Cd))/L +
          (C * ∑ t ∈ Finset.range (((j+k)+(l+m))+1), (4*(4*C₀))^t) *
            ((Real.log L)^b / Real.sqrt L) := by
  obtain ⟨H,B,C,b,hH,hB,hC,hcorr⟩ := four_dimension_correlation_uniform_bound
    M j k l m w χ ρ A C₀ hρ hA hC₀ hw hwcompact hχ hcut
  obtain ⟨Cd,hCd,hsaving⟩ := correlation_progression_error_saving ((j+k)+(l+m))
  refine ⟨H,B,C,Cd,b,hH,hB,hC,hCd,?_⟩
  filter_upwards [hcorr,eventually_ge_atTop (1:ℝ)] with L hcorrL hL
  intro J D K N P Y A₀ z E R hnz hD hsh hDexp hK hlogK hscale hsize hKL hLz hN hN2 hlogN hY hz hlogz hA₀ hA₀bound hE hpoint hsum hP hAP
  have hc := hcorrL J D K N P Y E hnz hD hsh hDexp hK hlogK hscale hsize hN hY hE hP hAP
  have hs := hsaving N E Y A₀ z (((j+k)+(l+m))+1) R hN2 hlogN hY hz hlogz hA₀ hA₀bound
    (fun q _ => hE q) hpoint hsum
  let n := (j+k)+(l+m)
  let G : ℝ := ∑ t ∈ Finset.range (n+1), ((16*J.card:ℝ)/L)^t
  have hpow : (J.card:ℝ)^n ≤ (4*(J.card:ℝ))^n := by
    apply pow_le_pow_left₀ (by positivity)
    have hj : (0:ℝ) ≤ J.card := by positivity
    nlinarith
  have hs' := mul_le_mul_of_nonneg_left hs hB
  have hs'' := mul_le_mul_of_nonneg_left hs' (show (0:ℝ) ≤ (J.card:ℝ)^n by positivity)
  have hz0 : 0 < z := by linarith
  have hfactor : 0 ≤ B*Real.sqrt Cd / z^(n+1) := by positivity
  have hp := mul_le_mul_of_nonneg_right hpow hfactor
  have hh : |∑ p ∈ fourDimensionFamily J j k l m, fourDimensionCorrelation M j k l m w χ L N P Y p| ≤
      H + (4*(J.card:ℝ))^n * (B*Real.sqrt Cd / z^(n+1)) +
      (C*(Real.log L)^b / Real.sqrt L) * G := by
    dsimp [n,G] at *
    have hstep : (J.card:ℝ)^((j+k)+(l+m)) *
        (B * (∑ q ∈ squarefreeCorrelationModuli N,
          ((2^((j+k)+(l+m)))^q.primeFactors.card : ℕ) * E q) / Y) ≤
        (4*(J.card:ℝ))^((j+k)+(l+m)) *
          (B*Real.sqrt Cd / z^(((j+k)+(l+m))+1)) := by
      calc
        _ = (J.card:ℝ)^((j+k)+(l+m)) *
            (B * ((∑ q ∈ squarefreeCorrelationModuli N,
              ((2^((j+k)+(l+m)))^q.primeFactors.card : ℕ) * E q) / Y)) := by ring
        _ ≤ (J.card:ℝ)^((j+k)+(l+m)) * (B * (Real.sqrt Cd / z^(((j+k)+(l+m))+1))) := hs''
        _ = (J.card:ℝ)^((j+k)+(l+m)) * (B*Real.sqrt Cd / z^(((j+k)+(l+m))+1)) := by ring
        _ ≤ _ := hp
    exact hc.trans (by gcongr)
  have hKL' : 4*(J.card:ℝ) ≤ (4*C₀)*L := by nlinarith
  have he := offdiagonal_fixed_dimension_envelope n b L (4*(J.card:ℝ)) z C (B*Real.sqrt Cd) (4*C₀)
    hL (by positivity) hLz hC (by positivity) (by positivity) hKL'
  have hgeom : (∑ t ∈ Finset.range (n+1), (4*(4*(J.card:ℝ))/L)^t) = G := by
    dsimp [G]
    apply Finset.sum_congr rfl
    intro t ht
    congr 1
    ring
  rw [hgeom] at he
  dsimp [n] at *
  linarith

#print axioms four_dimension_correlation_unweighted_envelope
end PrimeShifts
