module
public import MomentFourthBound
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology ContDiff SchwartzMap

/-- A single-block exponential cutoff automatically supplies the four-block cutoff. -/
theorem fourth_cutoff_of_single (ρ L : ℝ) (N : ℕ)
    (hN : Real.exp (ρ*L) ≤ (N:ℝ)) :
    Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ ((N^4:ℕ):ℝ) := by
  have h := pow_le_pow_left₀ (Real.exp_pos (ρ*L)).le hN 4
  have heq : (((ρ+ρ)+(ρ+ρ))*L) = (4:ℕ)*(ρ*L) := by push_cast; ring
  rw [heq, Real.exp_nat_mul]
  exact_mod_cast h

/-- A single saving at the largest dimension exponent supplies every block. -/
theorem fourth_dimension_saving_of_max (M R : ℕ) (z Y S : ℝ)
    (hz : 1 ≤ z) (hY : 0 ≤ Y)
    (hS : S ≤ Y / z^(2*(4*M+1)+R+⌈((2:ℝ)^(4*M))^2⌉₊)) :
    ∀ j ≤ M, ∀ k ≤ M, ∀ l ≤ M, ∀ m ≤ M,
      S ≤ Y / z^(2*(((j+k)+(l+m))+1)+R+⌈((2:ℝ)^((j+k)+(l+m)))^2⌉₊) := by
  intro j hj k hk l hl m hm
  have hdim : (j+k)+(l+m) ≤ 4*M := by omega
  have hpow : (2:ℝ)^((j+k)+(l+m)) ≤ (2:ℝ)^(4*M) := pow_le_pow_right₀ (by norm_num) hdim
  have hsquare : ((2:ℝ)^((j+k)+(l+m)))^2 ≤ ((2:ℝ)^(4*M))^2 := by exact pow_le_pow_left₀ (by positivity) hpow 2
  have hceil : ⌈((2:ℝ)^((j+k)+(l+m)))^2⌉₊ ≤ ⌈((2:ℝ)^(4*M))^2⌉₊ := Nat.ceil_mono hsquare
  have hexp : 2*(((j+k)+(l+m))+1)+R+⌈((2:ℝ)^((j+k)+(l+m)))^2⌉₊ ≤
      2*(4*M+1)+R+⌈((2:ℝ)^(4*M))^2⌉₊ := by omega
  have hden : z^(2*(((j+k)+(l+m))+1)+R+⌈((2:ℝ)^((j+k)+(l+m)))^2⌉₊) ≤
      z^(2*(4*M+1)+R+⌈((2:ℝ)^(4*M))^2⌉₊) := pow_le_pow_right₀ hz hexp
  have hpos : 0 < z^(2*(((j+k)+(l+m))+1)+R+⌈((2:ℝ)^((j+k)+(l+m)))^2⌉₊) := by positivity
  exact hS.trans (div_le_div_of_nonneg_left hY hpos hden)

theorem normalized_fourth_moment_of_max_saving
    (M : ℕ) (w χ : ℝ → ℝ) (ρ A C₀ : ℝ)
    (hρ : 0 < ρ) (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ L : ℝ in atTop, ∀ (J : Finset ℤ) (D : ℤ) (K N : ℕ)
      (P : Finset ℕ) (Y A₀ z : ℝ) (E : ℕ → ℝ) (R : ℕ),
      (∀ a ∈ J, a ≠ 0) → 1 ≤ D → (∀ a ∈ J, |a| ≤ D) → (D:ℝ) ≤ Real.exp L →
      3 ≤ K → 1 ≤ Real.log K → Real.log (2*(D:ℝ)) ≤ A*K →
      (J.card:ℝ) * ((∏ p ∈ primeCutoff K, (p:ℝ)/((p:ℝ)-1))/L) ≤ C₀ →
      (J.card:ℝ) ≤ C₀*L → L ≤ z → 0 < L →
      Real.exp (ρ*L) ≤ N →
      2 ≤ N^4 → 1 ≤ Real.log ((N^4:ℕ):ℝ) →
      0 < Y → 1 ≤ z → Real.log ((N^4:ℕ):ℝ) ≤ z → 0 ≤ A₀ → A₀ ≤ Y*z^R →
      (∀ q, 0 ≤ E q) → (∀ q ∈ squarefreeCorrelationModuli (N^4), E q ≤ A₀/q) →
      (∑ q ∈ squarefreeCorrelationModuli (N^4), E q) ≤
        Y / z^(2*(4*M+1)+R+⌈((2:ℝ)^(4*M))^2⌉₊) →
      (∀ p ∈ P, p.Prime ∧ N^4 < p) →
      (∀ n ∈ P, ∀ a ∈ J, (n:ℤ)+a ≠ 0) →
      (∀ q ∈ squarefreeCorrelationModuli (N^4), ∀ a < q, a.Coprime q →
        |logPrimeResidue P q a - Y / q.totient| ≤ E q) →
      |(∑ n ∈ P, Real.log n * (fullSimplexDivisorWeight n M w χ L J)^4) / Y| ≤ H := by
  obtain ⟨H,hH,hbound⟩ := normalized_fourth_moment_eventual_bound M w χ ρ A C₀ hρ hA hC₀ hw hwcompact hχ hcut
  refine ⟨H,hH,?_⟩
  filter_upwards [hbound] with L hLbound
  intro J D K N P Y A₀ z E R hnz hD hsh hDexp hK hlogK hscale hsize hKL hLz hL hN hN2 hlogN hY hz hlogz hA₀ hA₀bound hE hpoint hsum hP htarget hAP
  exact hLbound J D K N P Y A₀ z E R hnz hD hsh hDexp hK hlogK hscale hsize hKL hLz hL hN (fourth_cutoff_of_single ρ L N hN) hN2 hlogN hY hz hlogz hA₀ hA₀bound hE hpoint
    (fourth_dimension_saving_of_max M R z Y _ hz hY.le hsum) hP htarget hAP

#print axioms fourth_cutoff_of_single
#print axioms normalized_fourth_moment_of_max_saving
#print axioms fourth_dimension_saving_of_max
end PrimeShifts
