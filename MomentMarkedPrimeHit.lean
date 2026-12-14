module
public import MomentMarkedClassAssembled
public import MomentMixedMajorant
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Under explicit uniform analytic and prime-event inputs, the actual
prime-hit moment is eventually at most the reduced-class main sum plus ε. -/
theorem prime_hit_moment_class_upper_eventually
    (M : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (C₀ Ksize A₀ : ℝ) (hC₀ : 0 ≤ C₀) (hKsize : 0 ≤ Ksize) (hA₀ : 0 ≤ A₀)
    (J : ℝ → Finset ℤ) (D : ℝ → ℤ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ)
    (Y A z : ℝ → ℝ) (E : ℝ → ℕ → ℝ) (R : ℕ) (target : ℝ → ℤ → ℕ → ℕ)
    (K : ℝ → ℕ) (hK : Tendsto K atTop atTop)
    (hbase : ∀ᶠ L : ℝ in atTop, 0 < L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ d : ℕ, N L < d → G (Real.log d / L) = 0) ∧
      (∀ a ∈ J L, (∀ n ∈ P L, (n:ℤ)+a = (target L a n:ℤ)) ∧
        (∀ n ∈ P L, target L a n ≠ 0)))
    (hsize : ∀ᶠ L : ℝ in atTop, ((J L).card : ℝ) ≤ Ksize*L)
    (hoff : ∀ j ≤ M, ∀ k ≤ M, markedTotalOffConditions j k ρ C₀ J D N P Y A z E R)
    (hdiag : ∀ j ≤ M, markedTotalDiagConditions j ρ C₀ J D N P Y A z E R)
    (haverage : ∀ j ≤ M, ∃ B : ℝ, ∀ᶠ L : ℝ in atTop, ∃ D' : ℤ,
      (∀ a ∈ J L, a ≠ 0) ∧ 1 ≤ D' ∧ (∀ a ∈ J L, |a| ≤ D') ∧
      3 ≤ K L ∧ Real.log (2*(D':ℝ)) ≤ A₀*(K L) ∧ 0 < L ∧
      momentClassCoefficient (J L) (K L) (j+1) L ≤ B)
    (hG0 : G 0 = 1)
    (hgeometry : ∀ᶠ L : ℝ in atTop, 1 ≤ N L ∧ 0 < Y L ∧
      (∀ n ∈ P L, 1 ≤ n) ∧ (∀ n ∈ P L, ∀ a ∈ J L, N L < target L a n)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      (∑ n ∈ P L, Real.log n *
        ((((J L).filter (fun a => (target L a n).Prime)).card:ℕ):ℝ) *
          (fullSimplexDivisorWeight n M w χ L (J L))^2) / Y L ≤
      (∑ j ∈ Finset.range (M+1), (j+1 : ℝ) * markedSquareCoefficient M j w χ G *
        momentClassCoefficient (J L) (K L) (j+1) L) + ε := by
  have hmajor := marked_total_moment_with_class_coefficients M w χ G ρ r hρ hr hw hwcompact hχ hcut hvanish hG hGc hGs
    C₀ Ksize A₀ hC₀ hKsize hA₀ J D N P Y A z E R target K hK hbase hsize hoff hdiag haverage
  intro ε hε
  have herr := (Metric.tendsto_nhds.mp hmajor) ε hε
  filter_upwards [herr,hbase,hgeometry] with L herrL hbaseL hgeomL
  obtain ⟨hL,hNexp,hGsupport,htarget⟩ := hbaseL
  obtain ⟨hN,hY,hsource,htargetcut⟩ := hgeomL
  have htarget' : ∀ n ∈ P L, ∀ a ∈ J L, (n:ℤ)+a = (target L a n:ℤ) := by
    intro n hn a ha
    exact (htarget a ha).1 n hn
  have hineq := full_hit_count_moment_le_marker_moments (N := N L) (M := M)
    (P L) (J L) (fun n a => target L a n) w χ L ρ (Y L) G
    hN hL hY hNexp hcut hG0 hGsupport hsource htarget' htargetcut
  conv at hineq => rhs; rw [Finset.sum_div]
  have herr' : |(∑ a ∈ J L, (∑ n ∈ P L, Real.log n *
      ((fullPrimeMarker (target L a n) L G)^2 * (simplexDeletedWeight (N L) n M w χ L (J L) a)^2)) / Y L) -
      ∑ j ∈ Finset.range (M+1), (j+1 : ℝ) * markedSquareCoefficient M j w χ G *
        momentClassCoefficient (J L) (K L) (j+1) L| < ε := by
    simpa [Real.dist_eq] using herrL
  linarith [(abs_lt.mp herr').2]

#print axioms prime_hit_moment_class_upper_eventually
end PrimeShifts
