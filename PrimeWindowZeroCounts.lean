module
public import PrimeWindowEnergy
public import PrimeWindowBands
public import PrimeOrdinaryHeightBand
public import CompleteShiftGRH
public import BombieriVinogradov.Assembly.SiegelWalfisz.ExplicitFormula.RetainedBandCardBound

@[expose] public section

/-! # Signed zero increments for the conductor-one and primitive formulas -/

namespace PrimeShifts
open Finset Real Complex.Hadamard
open BombieriVinogradov.SiegelWalfisz
open scoped Classical

private theorem window_log_size {X T : ℝ} (hx : 3 ≤ X) (ht : 1 ≤ T) (htx : T ≤ X) :
    log (T+3) ≤ 2*log X := by
  have h := log_le_log (show (0:ℝ)<T+3 by linarith)
    (show T+3 ≤ X^2 by nlinarith)
  rwa [log_pow,Nat.cast_ofNat] at h

private theorem ordinary_window_band_count :
    ∃ B : ℝ, 0 < B ∧ ∀ X T : ℝ, 3 ≤ X → 1 ≤ log X → 1 ≤ T → T ≤ X →
      ∀ k : ℕ, (k:ℝ) ≤ T →
      (((ordinaryClosedZeroIndices T).filter fun i =>
        (k:ℝ) ≤ |(divisorZeroIndex₀_val i).im| ∧
        |(divisorZeroIndex₀_val i).im| < (k:ℝ)+1).card : ℝ) ≤ B * log X := by
  obtain ⟨B,D,hB,hD,hc⟩ := ordinary_local_count
  refine ⟨16*(B+2*D),by positivity,?_⟩
  intro X T hx hL ht htx k hk
  let F := (ordinaryClosedZeroIndices T).filter fun i =>
    (k:ℝ) ≤ |(divisorZeroIndex₀_val i).im| ∧ |(divisorZeroIndex₀_val i).im| < (k:ℝ)+1
  let G := fun t : ℝ => F.filter fun p => |t-(divisorZeroIndex₀_val p).im| < 1
  let u := (k:ℝ)+1/2
  have hup (t : ℝ) (ht' : |t| ≤ T+1) : ((G t).card:ℝ) ≤ 8*(B+2*D)*log X := by
    have h := hc (T+1) t (G t) (fun i hi =>
      (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).1) (fun i hi => (mem_filter.mp hi).2)
    have hm := (log_le_log (show (0:ℝ) < |t|+2 by positivity)
      (show |t|+2 ≤ T+3 by linarith)).trans (window_log_size hx ht htx)
    exact h.trans (by linarith only [mul_le_mul_of_nonneg_left hm hD.le,
      mul_le_mul_of_nonneg_left hL hB.le])
  have hu : |u| ≤ T+1 := by rw [abs_of_nonneg (by unfold u; positivity : 0 ≤ u)]; unfold u; linarith
  have hs : F ⊆ G u ∪ G (-u) := by
    intro i hi
    have hh := (mem_filter.mp hi).2
    rw [mem_union]
    by_cases he : 0 ≤ (divisorZeroIndex₀_val i).im
    · rw [abs_of_nonneg he] at hh
      exact Or.inl (mem_filter.mpr ⟨hi,by rw [abs_lt]; unfold u; constructor <;> linarith⟩)
    rw [abs_of_nonpos (le_of_not_ge he)] at hh
    exact Or.inr (mem_filter.mpr ⟨hi,by rw [abs_lt]; unfold u; constructor <;> linarith⟩)
  have hcard : (F.card:ℝ) ≤ ((G u).card:ℝ) + ((G (-u)).card:ℝ) := by
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  change (F.card:ℝ) ≤ _
  linarith only [hcard,hup u hu,hup (-u) (by rwa [abs_neg])]

theorem ordinary_window_zero_mean_square (hg : OrdinaryCriticalLine) :
    ∃ A : ℝ, 0 < A ∧ ∀ (X T : ℝ) (l r H : ℕ), 3 ≤ X → 1 ≤ log X →
      1 ≤ T → T ≤ X → l ≤ r → 0 < H → X ≤ (l:ℝ)+1 → ((r+H:ℕ):ℝ) ≤ 2*X →
      (∑ n ∈ Ioc l r,
        ‖(∑ p ∈ ordinaryClosedZeroIndices T, ordinaryZeroTerm (n+H) p) -
          ∑ p ∈ ordinaryClosedZeroIndices T, ordinaryZeroTerm n p‖^2) ≤
        A * (H:ℝ)^2 * T * log X^2 := by
  obtain ⟨C,hC,h⟩ := exists_window_zero_mean_square
  obtain ⟨B,hB,hb⟩ := ordinary_window_band_count
  refine ⟨6*C*B^2,by positivity,?_⟩
  intro X T l r H hx hL ht htx hl hh hlo hhi
  let s := ordinaryClosedZeroIndices T
  let z : OrdinaryZeroIndex → ℂ := divisorZeroIndex₀_val
  have hz (i : OrdinaryZeroIndex) (hi : i ∈ s) : (z i).re = 1/2 := by
    have hm : z i ∈ ordinaryCriticalZeroValues (T+1) :=
      mem_image_of_mem _ (mem_filter.mp hi).1
    obtain ⟨he,hl',hu',_⟩ := mem_ordinaryCriticalZeroValues_iff.mp hm
    exact hg _ hl' hu' he
  have he := window_zero_energy_of_bands s z ht
    (mul_nonneg hB.le (zero_le_one.trans hL))
    (fun p hp => (mem_ordinaryClosedZeroIndices.mp hp).2.2) (hb X T hx hL ht htx)
  exact (h s z hz X l r H (by linarith) hl hh hlo hhi).trans
    ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring))

theorem primitive_window_zero_mean_square (hg : DirichletGRH) :
    ∃ A : ℝ, 0 < A ∧ ∀ (X T : ℝ) (l r H : ℕ), 3 ≤ X → 1 ≤ log X →
      1 ≤ T → T ≤ X → l ≤ r → 0 < H → X ≤ (l:ℝ)+1 → ((r+H:ℕ):ℝ) ≤ 2*X →
      ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}, (q:ℝ) ≤ X →
        χ ≠ 1 → χ.IsPrimitive → ∀ e : Option ℂ,
        (∑ n ∈ Ioc l r, ‖truncatedCriticalZeroSum χ (n+H) T e -
          truncatedCriticalZeroSum χ n T e‖^2) ≤ A * (H:ℝ)^2 * T * log X^2 := by
  obtain ⟨C,hC,h⟩ := exists_window_zero_mean_square
  obtain ⟨B,hB,hb⟩ := exists_card_retainedCriticalZeroBand_le
  refine ⟨6*C*(3*B)^2,by positivity,?_⟩
  intro X T l r H hx hL ht htx hl hh hlo hhi q inst χ hq hn hp e
  let s := retainedCriticalZeroIndices χ T e
  let z : SymmetricCompletedZeroIndex χ → ℂ := symmetricCompletedZeroValue
  have hq3 := BombieriVinogradov.DirichletCharacter.three_le_level_of_ne_one χ hn
  have hz (i : SymmetricCompletedZeroIndex χ) (hi : i ∈ s) :
      (z i).re = 1/2 ∧ |(z i).im| ≤ T := by
    have hm := (mem_retainedCriticalZeroIndices_iff.mp hi).1
    obtain ⟨h₁,h₂,h₃⟩ := mem_criticalStripZeroTruncation_iff.mp hm
    exact ⟨hg q χ _ h₁ h₂ (LFunction_eq_zero_of_mem_criticalStripZeroTruncation hn hp hm),h₃.le⟩
  have he : windowZeroEnergy s z ≤ 6*T*(3*B*log X)^2 := by
    refine window_zero_energy_of_bands s z ht (mul_nonneg (by positivity) (zero_le_one.trans hL))
      (fun i hi => (hz i hi).2) ?_
    intro k hk
    have hb' := hb hq3 hn hp T e k
    have hq' := log_le_log (show (0:ℝ)<q by positivity) hq
    have hk' := (log_le_log (show (0:ℝ)<(k:ℝ)+2 by positivity)
      (show (k:ℝ)+2 ≤ T+3 by linarith)).trans (window_log_size hx ht htx)
    have hsize := hb'.trans (show B*(log q+log ((k:ℝ)+2)) ≤ 3*B*log X by
      linarith only [mul_le_mul_of_nonneg_left (add_le_add hq' hk') hB.le])
    simpa only [retainedCriticalZeroBand,Nat.cast_add,Nat.cast_one] using hsize
  simp_rw [truncatedCriticalZeroSum_eq_sum_symmetricCompletedZeroValue]
  exact (h s z (fun i hi => (hz i hi).1) X l r H (by linarith) hl hh hlo hhi).trans
    ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring))

end PrimeShifts
