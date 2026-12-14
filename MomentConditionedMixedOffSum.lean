module
public import MomentConditionedMixedFourier
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Uniform primorial-conditioned bound for a finite sum of unequal
marked subset correlations, retaining every progression and Fourier error. -/
theorem conditioned_marked_offdiagonal_sum
    (M j k : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ (Q : Finset (Finset ℤ × Finset ℤ)) (a : ℤ)
      (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y B : ℝ) (b : ℕ),
      (∀ p ∈ Q, p.1.card = j ∧ p.2.card = k ∧ a ∉ p.1 ∧ a ∉ p.2 ∧ p.1 ≠ p.2) →
      1 ≤ D → (D : ℝ) ≤ L^2 →
      (∀ p ∈ Q, (∀ t, markedPairShift j k a p t ≠ 0) ∧ (∀ t, |markedPairShift j k a p t| ≤ D)) →
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ N → 0 < Y → 0 ≤ B →
      (∀ d ∈ boundedCorrelationTuples ((1+1)+(j+k)) N, |markedPairTest M j k w χ G L d| ≤ B) →
      (∀ p ∈ P, p.Prime ∧ N < p) →
      let W := primorial (smallRadiusCutoff L)
      b < W → b.Coprime W →
      let T := (boundedCorrelationTuples ((1+1)+(j+k)) N).filter (fun d => ∀ i, (d i).Coprime W)
      let R := (squarefreeCorrelationModuli N).filter (fun q => q.Coprime W)
      |∑ p ∈ Q, divisorCorrelation (P.filter (fun n => n%W=b)) T
          (markedPairShift j k a p) (markedPairTest M j k w χ G L) / (Y/(Nat.totient W:ℝ))| ≤
      ∑ p ∈ Q, (B * (∑ q ∈ R, ((2 ^ ((1+1)+(j+k))) ^ q.primeFactors.card : ℕ) *
          maxReducedProgressionError P Y (q*W)) / (Y/(Nat.totient W:ℝ)) +
          ‖(L:ℂ)^(-((shiftValues (markedPairShift j k a p)).card:ℤ)) *
            ((W:ℂ)/(Nat.totient W:ℂ)) ^ (shiftValues (markedPairShift j k a p)).card‖ * ε) := by
  classical
  obtain ⟨Z,hzero,hcorr⟩ := mixed_conditioned_correlation_with_offdiagonal_zero M j k w χ G ρ r hρ hr
    hw hwcompact hχ hcut hvanish hG hGc hGs
  intro ε hε
  filter_upwards [hcorr ε hε] with L hL
  intro Q a D N P Y B b hdim hD hDle hshift hN hY hB hbound hP
  dsimp only
  intro hb hbc
  calc
    _ ≤ ∑ p ∈ Q, |divisorCorrelation (P.filter (fun n => n % primorial (smallRadiusCutoff L) = b))
          ((boundedCorrelationTuples ((1+1)+(j+k)) N).filter (fun d => ∀ i, (d i).Coprime (primorial (smallRadiusCutoff L))))
          (markedPairShift j k a p) (markedPairTest M j k w χ G L) /
          (Y/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hs,ht,haS,haT,hne⟩ := hdim p hp
      obtain ⟨hnz,hsize⟩ := hshift p hp
      have hnz' : ∀ t, (Fin.append (fun _ : Fin (1+1) => a) (Fin.append (p.1.orderEmbOfFin hs) (p.2.orderEmbOfFin ht))) t ≠ 0 := by
        simpa only [markedPairShift,dite_eq_left hs,dite_eq_left ht] using hnz
      have hsize' : ∀ t, |(Fin.append (fun _ : Fin (1+1) => a) (Fin.append (p.1.orderEmbOfFin hs) (p.2.orderEmbOfFin ht))) t| ≤ D := by
        simpa only [markedPairShift,dite_eq_left hs,dite_eq_left ht] using hsize
      have hh := hL (Fin.append (fun _ : Fin (1+1) => a) (Fin.append (p.1.orderEmbOfFin hs) (p.2.orderEmbOfFin ht))) D N P Y B b
        hD hDle hnz' hsize' hN hY hB hbound hP hb hbc
      have hz := hzero a p.1 p.2 hs ht haS haT hne
      simp only [hz, mul_zero, Complex.zero_re, sub_zero] at hh
      simpa only [markedPairShift,dite_eq_left hs,dite_eq_left ht] using hh

#print axioms conditioned_marked_offdiagonal_sum
end PrimeShifts
