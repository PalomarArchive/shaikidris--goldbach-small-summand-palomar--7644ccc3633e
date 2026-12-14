module
public import MomentMarkedSaving
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology SchwartzMap ContDiff

/-- A diagonal marked subset of size j has exactly j+1 distinct shifts. -/
theorem marked_diagonal_scale_norm (j : ℕ) (a : ℤ) (S : Finset ℤ)
    (hs : S.card = j) (ha : a ∉ S) (L : ℝ) (hL : 0 ≤ L) :
    ‖markedScale L a (markedSubsetList j S)‖ = L⁻¹ * L^(-(j : ℤ)) := by
  have hh := marked_pair_scale_norm a S S hs hs ha ha L hL
  simpa only [markedScale,markedShift,markedSubsetList,dite_eq_left hs,dite_true,Finset.union_self,hs] using hh

/-- Summing diagonal marked Fourier scales over size-j subsets retains the
marker factor and is bounded by a power of the list-size ratio. -/
theorem marked_diagonal_scale_sum_bound (j : ℕ) (J : Finset ℤ) (a : ℤ)
    (ha : a ∉ J) (L : ℝ) (hL : 0 < L) :
    (∑ S ∈ J.powersetCard j, ‖markedScale L a (markedSubsetList j S)‖) ≤
      (J.card : ℝ)^j * (L⁻¹ * L^(-(j : ℤ))) := by
  have he : (∑ S ∈ J.powersetCard j, ‖markedScale L a (markedSubsetList j S)‖) =
      ((J.card.choose j : ℕ) : ℝ) * (L⁻¹ * L^(-(j : ℤ))) := by
    calc
      _ = ∑ _S ∈ J.powersetCard j, (L⁻¹ * L^(-(j : ℤ))) := by
        apply Finset.sum_congr rfl
        intro S hS
        obtain ⟨hSJ,hs⟩ := Finset.mem_powersetCard.mp hS
        exact marked_diagonal_scale_norm j a S hs (fun h => ha (hSJ h)) L hL.le
      _ = _ := by simp
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (inv_nonneg.mpr hL.le) (zpow_nonneg hL.le _))
  exact_mod_cast Nat.choose_le_pow J.card j

/-- If the list has O(L) elements, the sum of its marked diagonal scales
is O(1/L), for each fixed dimension. -/
theorem marked_diagonal_scale_sum_linear (j : ℕ) (J : Finset ℤ) (a : ℤ)
    (ha : a ∉ J) (L C₀ : ℝ) (hL : 1 ≤ L) (hC₀ : 0 ≤ C₀)
    (hsize : (J.card : ℝ) ≤ C₀*L) :
    (∑ S ∈ J.powersetCard j, ‖markedScale L a (markedSubsetList j S)‖) ≤ C₀^j / L := by
  have hLpos : 0 < L := by linarith
  have hs := marked_diagonal_scale_sum_bound j J a ha L hLpos
  have he := offdiagonal_fixed_dimension_envelope j 0 L (J.card : ℝ) L 0 1 C₀
    hL (by positivity) le_rfl (by positivity) (by positivity) hC₀ hsize
  have he' : (J.card : ℝ)^j * (L⁻¹ * L^(-(j : ℤ))) ≤ C₀^j / L := by
    have h : (J.card : ℝ)^j * (1 / L^(j+1)) ≤ C₀^j / L := by simpa using he
    convert h using 1
    simp only [zpow_neg,zpow_natCast,pow_succ,div_eq_mul_inv,mul_inv_rev]
    ring
  exact hs.trans he'

#print axioms marked_diagonal_scale_sum_linear
#print axioms marked_diagonal_scale_sum_bound
#print axioms marked_diagonal_scale_norm
end PrimeShifts
