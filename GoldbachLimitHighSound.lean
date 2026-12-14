module
public import GoldbachLimitHighStrip
@[expose] public section
namespace GoldbachLimit
open Goldbach

/-- In the high strip, a Huxley witness whose off-diagonal term is
nonpositive bounds the count by its diagonal term. -/
theorem high_strip_count_le_diagonal (τ s ν : ℝ) (k : ℕ)
    (hs0 : (97:ℝ)/100 ≤ s) (hs1 : s ≤ 1) (hν : 0 ≤ ν)
    (hk1 : 1 ≤ k) (hk36 : k ≤ 36)
    (hw : τ ≤ (k:ℝ)*(91/50)*ν) :
    zeroDensityCount τ s ν ≤ (k:ℝ)*(2*(1-s)*ν) := by
  have hk : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hscale : (91:ℝ)/50 ≤ 6*s-4 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hscale (mul_nonneg hk hν)
  have hoff : τ+(k:ℝ)*(4-6*s)*ν ≤ 0 := by nlinarith
  have hdiag : 0 ≤ (k:ℝ)*(2*(1-s)*ν) := by positivity
  have hmem : k ∈ List.range' 1 36 := by
    rw [List.mem_range']
    exact ⟨k-1,by omega,by omega⟩
  unfold zeroDensityCount
  have h := foldl_min_le_mem (fun k : ℕ =>
    let kr : ℝ := (k : ℝ)
    let off := min (τ+kr*(1-2*s)*ν)
      (min (τ+kr*(4-6*s)*ν)
        (max (kr*((18:ℝ)/5-4*s)*ν) (τ+kr*((12:ℝ)/5-4*s)*ν)))
    max (kr*(2*(1-s)*ν)) off) τ hmem
  refine h.trans ?_
  apply max_le (le_refl _)
  exact (min_le_right _ _).trans ((min_le_left _ _).trans (hoff.trans hdiag))

/-- The verified high-strip witness table implies a strict margin below
s=1 at the limiting height, uniformly across the stated length range. -/
theorem limiting_high_strip_margin (s ν : ℝ)
    (hs0 : (97:ℝ)/100 ≤ s) (hs1 : s < 1)
    (hν0 : (1:ℝ)/50 ≤ ν) (hν1 : ν ≤ 63/200) :
    0 < zeroDensityMargin (3/4) (63/100) s ν := by
  obtain ⟨ku,kd,hku,hku36,hkd,hkd36,hwu,hwd,hksum⟩ := limiting_high_strip_witnesses ν hν0 hν1
  have hν : 0 ≤ ν := by linarith
  have hn := high_strip_count_le_diagonal (63/100) s ν ku hs0 hs1.le hν hku hku36 hwu
  have hm := high_strip_count_le_diagonal (1/4) s ν kd hs0 hs1.le hν hkd hkd36 hwd
  have hpos : 0 < 2*(1-s) := by linarith
  have hstrict := mul_lt_mul_of_pos_left hksum hpos
  have hn' : min (zeroDensityCount (63/100) s ν) (zeroDensityGlobal (63/100) s) ≤
      (ku:ℝ)*(2*(1-s)*ν) := (min_le_left _ _).trans hn
  have hm' : min (min (zeroDensityCount (63/100) s ν) (zeroDensityGlobal (63/100) s))
      (zeroDensityCount (1/4) s ν) ≤ (kd:ℝ)*(2*(1-s)*ν) := (min_le_right _ _).trans hm
  unfold zeroDensityMargin
  norm_num only
  push_cast at hstrict
  nlinarith

#print axioms high_strip_count_le_diagonal
#print axioms limiting_high_strip_margin
end GoldbachLimit
