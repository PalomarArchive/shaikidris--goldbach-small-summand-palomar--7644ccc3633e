module
public import MomentConditionedMixedBounded
public import MomentConditionedConvergence
public import MomentMarkedSaving
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

noncomputable def conditionedMarkedProgressionError (s N : ℕ) (P : Finset ℕ) (Y L : ℝ) : ℝ :=
  let W := primorial (smallRadiusCutoff L)
  (∑ q ∈ (squarefreeCorrelationModuli N).filter (fun q => q.Coprime W),
    ((2^s)^q.primeFactors.card : ℕ) * maxReducedProgressionError P Y (q*W)) /
      (Y / (Nat.totient W : ℝ))

noncomputable def conditionedMarkedOffSum (M j k : ℕ) (w χ G : ℝ → ℝ)
    (Q : Finset (Finset ℤ × Finset ℤ)) (a : ℤ) (N : ℕ) (P : Finset ℕ) (Y L : ℝ) (b : ℕ) : ℝ :=
  let W := primorial (smallRadiusCutoff L)
  let T := (boundedCorrelationTuples ((1+1)+(j+k)) N).filter (fun d => ∀ i, (d i).Coprime W)
  ∑ p ∈ Q, divisorCorrelation (P.filter (fun n => n%W=b)) T
    (markedPairShift j k a p) (markedPairTest M j k w χ G L) / (Y/(Nat.totient W:ℝ))

/-- For a selected class containing the marker, the complete unequal-pair
correlation sum vanishes under its explicit qW progression-saving input. -/
theorem conditioned_marked_offsum_tendsto
    (M j k : ℕ) (w χ G : ℝ → ℝ) (ρ r C₀ : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (J : ℝ → Finset ℤ) (Q : ℝ → Finset (Finset ℤ × Finset ℤ)) (a : ℝ → ℤ)
    (D : ℝ → ℤ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ) (Y : ℝ → ℝ) (b : ℝ → ℕ)
    (hdata : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ a L ∈ J L ∧ Q L ⊆ (J L).powerset.product (J L).powerset ∧
      (∀ p ∈ Q L, p.1.card = j ∧ p.2.card = k ∧ a L ∉ p.1 ∧ a L ∉ p.2 ∧ p.1 ≠ p.2) ∧
      1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧
      (∀ p ∈ Q L, (∀ t, markedPairShift j k (a L) p t ≠ 0) ∧
        (∀ t, |markedPairShift j k (a L) p t| ≤ D L)) ∧
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ N L ∧ 0 < Y L ∧
      (∀ p ∈ P L, p.Prime ∧ N L < p) ∧
      b L < primorial (smallRadiusCutoff L) ∧ (b L).Coprime (primorial (smallRadiusCutoff L)) ∧
      (J L).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀)
    (hprog : Tendsto (fun L : ℝ => ((J L).card:ℝ)^(j+k) *
      conditionedMarkedProgressionError ((1+1)+(j+k)) (N L) (P L) (Y L) L) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ => conditionedMarkedOffSum M j k w χ G (Q L) (a L)
      (N L) (P L) (Y L) L (b L)) atTop (𝓝 0) := by
  classical
  obtain ⟨B,hB,hbound⟩ := marked_pair_test_uniform_bound M j k w χ G ρ r hρ hr
    hw hwcompact hχ hcut hvanish hG hGc hGs
  let K : ℝ := C₀ * ∑ t ∈ Finset.range (j+k+1), (4*C₀)^t
  have hK : 0 ≤ K := by dsimp [K]; positivity
  apply tendsto_zero_of_vanishing_plus_small _
    (fun L => B * (((J L).card:ℝ)^(j+k) *
      conditionedMarkedProgressionError ((1+1)+(j+k)) (N L) (P L) (Y L) L)) K hK
  · simpa using (tendsto_const_nhds (x := B)).mul hprog
  intro ε hε
  have hbnd := conditioned_marked_offdiagonal_bounded M j k w χ G ρ r hρ hr
    hw hwcompact hχ hcut hvanish hG hGc hGs ε hε
  filter_upwards [hdata,hbnd] with L hd he
  rcases hd with ⟨hL,ha,hQ,hdim,hD,hDle,hshift,hN,hY,hP,hb,hbc,hbudget⟩
  have hh := he (J L) (Q L) (a L) (D L) (N L) (P L) (Y L) B (b L)
    hQ hdim hD hDle hshift hN hY hB (fun d _ => hbound L hL d) hP hb hbc
  let d : ℝ := ((primorial (smallRadiusCutoff L):ℝ) /
    (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hc1 : (1:ℝ) ≤ (J L).card := by exact_mod_cast Finset.card_pos.mpr ⟨a L,ha⟩
  have hdle : d ≤ C₀ := by nlinarith
  have hbase : 4*((J L).card:ℝ)*d ≤ 4*C₀ := by nlinarith
  have hbase0 : 0 ≤ 4*((J L).card:ℝ)*d := by positivity
  have hgeom : (∑ t ∈ Finset.range (j+k+1), (4*((J L).card:ℝ)*d)^t) ≤
      ∑ t ∈ Finset.range (j+k+1), (4*C₀)^t :=
    Finset.sum_le_sum (fun t ht => pow_le_pow_left₀ hbase0 hbase t)
  have hrem : d * (∑ t ∈ Finset.range (j+k+1), (4*((J L).card:ℝ)*d)^t) ≤ K := by
    dsimp [K]
    gcongr
  change |conditionedMarkedOffSum M j k w χ G (Q L) (a L) (N L) (P L) (Y L) L (b L)| ≤ _
  dsimp only [conditionedMarkedOffSum, conditionedMarkedProgressionError]
  dsimp only [d] at hrem
  have halg : ((J L).card:ℝ)^(j+k) *
      (B * (∑ q ∈ (squarefreeCorrelationModuli (N L)).filter (fun q => q.Coprime (primorial (smallRadiusCutoff L))),
        ((2^((1+1)+(j+k)))^q.primeFactors.card : ℕ) * maxReducedProgressionError (P L) (Y L) (q*primorial (smallRadiusCutoff L))) /
        (Y L/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))) =
      B * (((J L).card:ℝ)^(j+k) *
        ((∑ q ∈ (squarefreeCorrelationModuli (N L)).filter (fun q => q.Coprime (primorial (smallRadiusCutoff L))),
          ((2^((1+1)+(j+k)))^q.primeFactors.card : ℕ) * maxReducedProgressionError (P L) (Y L) (q*primorial (smallRadiusCutoff L))) /
          (Y L/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ)))) := by ring
  dsimp only at hh
  rw [halg] at hh
  apply hh.trans
  have hr := mul_le_mul_of_nonneg_left hrem hε.le
  nlinarith

#print axioms conditioned_marked_offsum_tendsto
end PrimeShifts
