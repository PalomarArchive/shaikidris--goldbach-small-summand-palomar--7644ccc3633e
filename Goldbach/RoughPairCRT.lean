module
public import Goldbach.RoughPairDensity
public import Mathlib.Data.Nat.ModEq
@[expose] public section

/-!
# Exact shifted congruence counts on complete periods
-/

namespace Goldbach
open Finset

theorem rough_residue_count (Q m z : ℕ) (hm : 0 < m) (hd : m ∣ Q) (hz : z < m) :
    ((range Q).filter fun n => n ≡ z [MOD m]).card = Q/m := by
  have hset : ((range Q).filter fun n => n ≡ z [MOD m]) =
      (range (Q/m)).image (fun i => z + m*i) := by
    ext n
    rw [mem_filter,mem_image,mem_range]
    constructor
    · rintro ⟨hn,hnz⟩
      have hr : n % m = z := (show n % m = z % m from hnz).trans (Nat.mod_eq_of_lt hz)
      refine ⟨n/m,mem_range.mpr ?_,by rw [← hr,Nat.mod_add_div]⟩
      apply (Nat.mul_lt_mul_left hm).mp
      rw [Nat.mul_div_cancel' hd]
      exact (Nat.mul_div_le n m).trans_lt hn
    · rintro ⟨i,hi,rfl⟩
      have h := Nat.mul_le_mul_left m (Nat.succ_le_of_lt (mem_range.mp hi))
      rw [Nat.mul_div_cancel' hd,Nat.mul_succ] at h
      exact ⟨by omega,by simp [Nat.ModEq]⟩
  rw [hset,card_image_of_injective,card_range]
  exact fun i j h => Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel h)

theorem rough_shift_count (Q d e k : ℕ) (hd : 0 < d) (he : 0 < e)
    (hdQ : d ∣ Q) (heQ : e ∣ Q) :
    ((range Q).filter fun n => d ∣ n ∧ e ∣ n+k).card =
      if d.gcd e ∣ k then Q / d.lcm e else 0 := by
  by_cases h : d.gcd e ∣ k
  · rw [ite_eq_left h]
    have hg : 0 ≡ (e-1)*k [MOD d.gcd e] :=
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h (e-1))).symm
    let z := (Nat.chineseRemainder' hg).val
    have hz : z ≡ 0 [MOD d] := (Nat.chineseRemainder' hg).property.1
    have hz' : z+k ≡ 0 [MOD e] := by
      refine ((Nat.chineseRemainder' hg).property.2.add_right k).trans ?_
      rw [show (e-1)*k+k = e*k by rw [← Nat.succ_mul, show (e-1).succ = e by omega]]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    have heq : ∀ n, d ∣ n ∧ e ∣ n+k ↔ n ≡ z [MOD d.lcm e] := by
      intro n
      rw [← Nat.modEq_zero_iff_dvd,← Nat.modEq_zero_iff_dvd]
      constructor
      · rintro ⟨hn,hn'⟩
        exact Nat.mod_lcm (hn.trans hz.symm)
          (Nat.ModEq.add_right_cancel' k (hn'.trans hz'.symm))
      intro hn
      exact ⟨(hn.of_dvd (Nat.dvd_lcm_left d e)).trans hz,
        ((hn.of_dvd (Nat.dvd_lcm_right d e)).add_right k).trans hz'⟩
    simp_rw [heq]
    exact rough_residue_count Q _ z (Nat.lcm_pos hd he) (Nat.lcm_dvd hdQ heQ)
      (Nat.chineseRemainder'_lt_lcm hg hd.ne' he.ne')
  rw [ite_eq_right h,card_eq_zero,filter_eq_empty_iff]
  rintro n _ ⟨hn,hn'⟩
  exact h ((Nat.dvd_add_iff_right ((Nat.gcd_dvd_left d e).trans hn)).mpr
    ((Nat.gcd_dvd_right d e).trans hn'))

end Goldbach
