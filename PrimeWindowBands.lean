module
public import PrimeWindowZeroIntegral

@[expose] public section

/-! # The unit-pair count for zeros with bounded absolute-ordinate bands -/

namespace PrimeShifts
open Finset Real
open scoped Classical

/-- Each occurrence can interact with at most three bands of width one.
This counts multiplicities, without a distinct-ordinate hypothesis. -/
theorem window_zero_energy_of_bands {ι : Type} (s : Finset ι) (z : ι → ℂ)
    {T A : ℝ} (hT : 1 ≤ T) (hA : 0 ≤ A) (hheight : ∀ i ∈ s, |(z i).im| ≤ T)
    (hband : ∀ k : ℕ, (k:ℝ) ≤ T →
      ((s.filter fun i => (k:ℝ) ≤ |(z i).im| ∧ |(z i).im| < (k:ℝ)+1).card : ℝ) ≤ A) :
    windowZeroEnergy s z ≤ 6 * T * A^2 := by
  let b : ι → ℕ := fun i => ⌊|(z i).im|⌋₊
  have hb (i : ι) : (b i:ℝ) ≤ |(z i).im| ∧ |(z i).im| < (b i:ℝ)+1 :=
    ⟨Nat.floor_le (abs_nonneg _),Nat.lt_floor_add_one _⟩
  have hcover (F : Finset ι) (R : Finset ℕ) (hF : F ⊆ s) (hR : ∀ i ∈ F, b i ∈ R) :
      (F.card:ℝ) ≤ R.card * A := by
    have hc (k : ℕ) : ((F.filter fun i => b i = k).card:ℝ) ≤ A := by
      by_cases hk : (k:ℝ) ≤ T
      · refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hband k hk)
        intro i hi
        obtain ⟨hiF,he⟩ := mem_filter.mp hi
        subst k
        exact mem_filter.mpr ⟨hF hiF,hb i⟩
      have hempty : F.filter (fun i => b i = k) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        obtain ⟨hiF,he⟩ := mem_filter.mp hi
        subst k
        exact hk ((hb i).1.trans (hheight i (hF hiF)))
      simpa [hempty] using hA
    have he : (F.card:ℝ) = ∑ k ∈ R, ((F.filter fun i => b i = k).card : ℝ) := by
      simp_rw [← sum_boole]
      rw [sum_comm]
      simp [sum_ite_eq]
      rw [filter_true_of_mem hR]
    rw [he]
    exact (sum_le_sum fun k _ => hc k).trans_eq (by rw [sum_const,nsmul_eq_mul])
  have hs : (s.card:ℝ) ≤ (2*T)*A := by
    refine (hcover s (range (⌊T⌋₊+1)) Subset.rfl ?_).trans ?_
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ((hb i).1.trans (hheight i hi))))
    rw [card_range,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.floor_le (show 0 ≤ T by linarith)]) hA
  have hlocal (i : ι) :
      (∑ j ∈ s, if |(z i).im-(z j).im| ≤ 1 then (1:ℝ) else 0) ≤ 3*A := by
    rw [sum_boole]
    refine (hcover _ (Icc (b i-1) (b i+1)) (filter_subset _ _) ?_).trans ?_
    · intro j hj
      have he := abs_le.mp ((abs_abs_sub_abs_le_abs_sub (z i).im (z j).im).trans (mem_filter.mp hj).2)
      have h₁ : b i < b j + 2 := by
        exact_mod_cast (show (b i:ℝ) < (b j:ℝ) + 2 by linarith [(hb i).1,(hb j).2])
      have h₂ : b j < b i + 2 := by
        exact_mod_cast (show (b j:ℝ) < (b i:ℝ) + 2 by linarith [(hb i).2,(hb j).1])
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    rw [Nat.card_Icc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show b i+1+1-(b i-1) ≤ 3 by omega)) hA
  refine (sum_le_sum fun i (_ : i ∈ s) => hlocal i).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 3*A)).trans_eq (by ring)

end PrimeShifts
