module
public import SmallRadiusClassObstruction
@[expose] public section
namespace PrimeShifts
open Finset Filter

/-- Uniform class-normalized moment bounds on at least half the classes
force a positive missed-source fraction, with arbitrary class-specific weights. -/
theorem selected_classes_missed_fraction {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (C : Finset β) (res : α → β) (miss : α → Prop) [DecidablePred miss]
    (w : α → ℝ) (z : β → α → ℝ) (hits : β → α → ℕ) (a b φ A : ℝ)
    (ha : 0 ≤ a) (hb : 0 < b) (hφ : 0 < φ) (hA : 0 < A)
    (hsize : φ ≤ 2*(C.card:ℝ))
    (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ A / P.card)
    (hzero : ∀ c ∈ C, ∀ p ∈ P, res p = c → (hits c p = 0 ↔ miss p))
    (hgap : ∀ c ∈ C, a/φ ≤
      (∑ p ∈ P.filter (fun p => res p = c), w p * (z c p)^2) -
      ∑ p ∈ P.filter (fun p => res p = c), w p * (hits c p : ℝ) * (z c p)^2)
    (hfourth : ∀ c ∈ C,
      (∑ p ∈ P.filter (fun p => res p = c), w p * (z c p)^4) ≤ b/φ) :
    a^2 / b / (2*A) ≤ ((P.filter miss).card:ℝ) / P.card := by
  classical
  have hc := selected_classes_moment_obstruction P C res miss w z hits (a/φ) (b/φ)
    (fun p hp => (hw p hp).1) (div_nonneg ha hφ.le) (div_pos hb hφ) hzero hgap hfourth
  have heq : (a/φ)^2 / (b/φ) = (a^2/b)/φ := by field_simp
  rw [heq] at hc
  have hn : 0 ≤ a^2/b := div_nonneg (sq_nonneg _) hb.le
  have hs := mul_le_mul_of_nonneg_right hsize hn
  have hlow : (a^2/b)/2 ≤ ∑ p ∈ P.filter miss, w p := by
    have hc' : ((C.card:ℝ)*(a^2/b))/φ ≤ ∑ p ∈ P.filter miss, w p := by
      simpa only [mul_div_assoc] using hc
    have ht := (div_le_iff₀ hφ).mp hc'
    nlinarith
  have hup : (∑ p ∈ P.filter miss, w p) ≤ (((P.filter miss).card:ℝ)/P.card)*A := by
    calc
      _ ≤ ∑ _ ∈ P.filter miss, A / P.card := by
        apply Finset.sum_le_sum
        intro p hp
        exact (hw p (Finset.mem_filter.mp hp).1).2
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  apply (div_le_iff₀ (by positivity : 0 < 2*A)).2
  have ht := hlow.trans hup
  nlinarith

#print axioms selected_classes_missed_fraction
end PrimeShifts
