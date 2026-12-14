module
public import MomentConditionedMixedActual
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

theorem conditioned_marked_actual_offtotal_tendsto
    (M j k : ℕ) (w χ G : ℝ → ℝ) (ρ r C₀ : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (J : ℝ → Finset ℤ) (Q : ℝ → ℤ → Finset (Finset ℤ × Finset ℤ))
    (D : ℝ → ℤ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ) (Y : ℝ → ℝ) (b : ℝ → ℕ)
    (hdata : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ ((N L)^4 : ℕ) ∧ 0 < Y L ∧
      (∀ p ∈ P L, p.Prime ∧ (N L)^4 < p) ∧
      b L < primorial (smallRadiusCutoff L) ∧ (b L).Coprime (primorial (smallRadiusCutoff L)) ∧
      (J L).card * (((primorial (smallRadiusCutoff L):ℝ) /
        (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L) ≤ C₀ ∧
      (∀ a ∈ J L, Q L a ⊆ (J L).powerset.product (J L).powerset ∧
        (∀ p ∈ Q L a, p.1.card = j ∧ p.2.card = k ∧ a ∉ p.1 ∧ a ∉ p.2 ∧ p.1 ≠ p.2) ∧
        (∀ p ∈ Q L a, (∀ t, markedPairShift j k a p t ≠ 0) ∧
          (∀ t, |markedPairShift j k a p t| ≤ D L))))
    (hprog : Tendsto (fun L : ℝ => ((J L).card:ℝ)^(j+k+1) *
      conditionedMarkedProgressionError ((1+1)+(j+k)) ((N L)^4) (P L) (Y L) L) atTop (𝓝 0)) :
    Tendsto (fun L : ℝ => ∑ a ∈ J L, ∑ p ∈ Q L a,
      conditionedMarkedAllPair M (N L) w χ G L (Y L) (P L) (b L) a p) atTop (𝓝 0) := by
  have hh := conditioned_marked_offtotal_tendsto M j k w χ G ρ r C₀ hρ hr hC₀
    hw hwcompact hχ hcut hvanish hG hGc hGs J Q D (fun L => (N L)^4) P Y b hdata hprog
  apply hh.congr'
  filter_upwards [hdata] with L hd
  rcases hd with ⟨_,_,_,_,_,_,_,_,_,hfamily⟩
  apply Finset.sum_congr rfl
  intro a ha
  apply conditioned_marked_offsum_eq_actual
  intro p hp
  exact ⟨(hfamily a ha).2.1 p hp |>.1, (hfamily a ha).2.1 p hp |>.2.1⟩

#print axioms conditioned_marked_actual_offtotal_tendsto
end PrimeShifts
