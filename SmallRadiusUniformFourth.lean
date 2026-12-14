module
public import MomentConditionedFourthBound
public import ConditionedWeightedTransfer
public import SmallRadiusUniformClasses
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- A common unweighted progression saving controls the fourth moment
uniformly over an eventually nonempty family of selected classes. -/
theorem uniform_conditioned_fourth_of_unweighted_savings
    (M : ℕ) (w χ : ℝ → ℝ) (ρ C₀ : ℝ) (hρ : 0 < ρ) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (J : ℝ → ℕ → Finset ℤ) (C : ℝ → Finset ℕ) (D : ℝ → ℤ)
    (N X Y K : ℝ → ℕ) (P : ℝ → Finset ℕ) (z : ℝ → ℝ) (budget : ℕ → ℕ)
    (hz : Tendsto z atTop atTop)
    (hne : ∀ᶠ L : ℝ in atTop, (C L).Nonempty)
    (hdata : ∀ᶠ L : ℝ in atTop, ∀ b ∈ C L,
      let W := primorial (smallRadiusCutoff L)
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧
      (∀ a ∈ J L b, a ≠ 0 ∧ |a| ≤ D L) ∧
      Real.exp (ρ*L) ≤ N L ∧ Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ (((N L)^4:ℕ):ℝ) ∧
      0 < (Y L:ℝ) ∧ (∀ p ∈ P L, p.Prime ∧ (N L)^4 < p) ∧
      b < W ∧ b.Coprime W ∧ (∀ a ∈ J L b, shiftGoodInClass W b a) ∧
      (∀ n ∈ (P L).filter (fun n => n%W=b), ∀ a ∈ J L b, (n:ℤ)+a ≠ 0) ∧
      (J L b).card * (((W:ℝ)/(Nat.totient W:ℝ))/L) ≤ C₀)
    (hsaving : ∀ s ≤ 4*M, ∀ᶠ L : ℝ in atTop, ∀ b ∈ C L,
      let W := primorial (smallRadiusCutoff L)
      2 ≤ K L ∧ 1 ≤ Real.log (K L) ∧ 1 ≤ z L ∧
      Real.log (K L) ≤ z L ∧ Real.log (X L+Y L) ≤ z L ∧ K L ≤ Y L ∧
      (N L)^4*W ≤ K L ∧
      (∀ p ∈ P L, p.Prime ∧ X L ≤ p ∧ p ≤ X L+Y L) ∧
      (∑ q ∈ squarefreeCorrelationModuli (K L), maxReducedProgressionError (P L) (Y L) q) ≤
        (Y L:ℝ) / (z L)^(2*(budget s+1)+3+⌈((2:ℝ)^s)^2⌉₊) ∧
      ((J L b).card:ℝ)^s * (Nat.totient W:ℝ) ≤ (z L)^(budget s)) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ L : ℝ in atTop, ∀ b ∈ C L,
      |(∑ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b),
        Real.log n * (fullSimplexDivisorWeight n M w χ L (J L b))^4) /
          ((Y L:ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))| ≤ H := by
  classical
  have hs (s : ℕ) (hsM : s ≤ 4*M) : ∀ᶠ L : ℝ in atTop, ∀ b ∈ C L,
      |((J L b).card:ℝ)^s * conditionedMarkedProgressionError s ((N L)^4) (P L) (Y L) L| < 1 := by
    let f : ℝ → ℕ → ℝ := fun L b => ((J L b).card:ℝ)^s *
      conditionedMarkedProgressionError s ((N L)^4) (P L) (Y L) L
    have hu := selector_tendsto_implies_uniform atTop C f hne
    refine hu ?_ 1 (by norm_num)
    intro b hb
    obtain ⟨K₀,hK₀,htransfer⟩ := conditioned_pair_saving_of_unweighted s (budget s)
    have hpair : Tendsto (fun L : ℝ => ((J L (b L)).card:ℝ)^s *
        conditionedProgressionError s ((N L)^2) (P L) (Y L) L) atTop (𝓝 0) := by
      apply htransfer (fun L => J L (b L)) X Y K (fun L => (N L)^2) P z hz
      filter_upwards [hsaving s hsM,hb,hz.eventually (eventually_ge_atTop K₀)] with L hd hbL hKz
      obtain ⟨hK,hlog,hz1,hlogz,htop,hKY,hNK,hP,hsum,hscale⟩ := hd (b L) hbL
      refine ⟨hK,hlog,hz1,hKz,hlogz,htop,hKY,?_,hP,hsum,hscale⟩
      convert hNK using 1 <;> ring
    apply hpair.congr'
    filter_upwards [] with L
    have heq : conditionedMarkedProgressionError s ((N L)^4) (P L) (Y L) L =
        conditionedProgressionError s ((N L)^2) (P L) (Y L) L := by
      simp only [conditionedMarkedProgressionError, conditionedProgressionError, ← pow_two, ← pow_mul]
      norm_num
    simp only [f, heq]
  have hall : ∀ᶠ L : ℝ in atTop, ∀ s : Fin (4*M+1), ∀ b ∈ C L,
      |((J L b).card:ℝ)^(s:ℕ) * conditionedMarkedProgressionError (s:ℕ) ((N L)^4) (P L) (Y L) L| < 1 := by
    apply Filter.eventually_all.mpr
    intro s
    exact hs s (Nat.le_of_lt_succ s.isLt)
  obtain ⟨H,hH,hbound⟩ := conditioned_fourth_moment_eventual_bound M w χ ρ C₀ hρ hC₀ hw hwcompact hχ hcut
  refine ⟨H,hH,?_⟩
  filter_upwards [hbound,hall,hdata] with L hboundL hallL hdataL
  intro b hbmem
  obtain ⟨hL,hD,hDle,hshift,hN,hN4,hY,hP,hb,hbc,hgood,hnz,hsize⟩ := hdataL b hbmem
  apply hboundL (J L b) (D L) (N L) (P L) (Y L) b hL hD hDle hshift hN hN4 hY hP hb hbc hgood hnz hsize
  intro j hj k hk l hl m hm
  let s : Fin (4*M+1) := ⟨(j+k)+(l+m), by omega⟩
  exact le_of_lt ((le_abs_self _).trans_lt (hallL s b hbmem))

#print axioms uniform_conditioned_fourth_of_unweighted_savings
end PrimeShifts
