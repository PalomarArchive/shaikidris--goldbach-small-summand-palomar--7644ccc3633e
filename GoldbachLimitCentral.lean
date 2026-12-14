module
public import GoldbachLimitMonotone
public import GoldbachLimitingAffine
@[expose] public section
namespace GoldbachLimit
open Goldbach

/-- A mean-value branch controls the actual count envelope when it also
dominates its diagonal term. -/
theorem count_le_mean_branch (τ s ν : ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (hk36 : k ≤ 36)
    (hdiag : (k:ℝ)*(2*(1-s)*ν) ≤ τ+(k:ℝ)*(1-2*s)*ν) :
    zeroDensityCount τ s ν ≤ τ+(k:ℝ)*(1-2*s)*ν := by
  have hmem : k ∈ List.range' 1 36 := by rw [List.mem_range']; exact ⟨k-1,by omega,by omega⟩
  unfold zeroDensityCount
  have hh := foldl_min_le_mem (fun k : ℕ =>
    let kr : ℝ := k
    let off := min (τ+kr*(1-2*s)*ν)
      (min (τ+kr*(4-6*s)*ν)
        (max (kr*((18:ℝ)/5-4*s)*ν) (τ+kr*((12:ℝ)/5-4*s)*ν)))
    max (kr*(2*(1-s)*ν)) off) τ hmem
  exact hh.trans (max_le hdiag (min_le_left _ _))

/-- The Guth--Maynard branch controls the actual count envelope when its
height term dominates the diagonal. -/
theorem count_le_gm_branch (τ s ν : ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (hk36 : k ≤ 36)
    (hdiag : (k:ℝ)*(2*(1-s)*ν) ≤ τ+(k:ℝ)*((12:ℝ)/5-4*s)*ν) :
    zeroDensityCount τ s ν ≤ max ((k:ℝ)*((18:ℝ)/5-4*s)*ν)
      (τ+(k:ℝ)*((12:ℝ)/5-4*s)*ν) := by
  have hmem : k ∈ List.range' 1 36 := by rw [List.mem_range']; exact ⟨k-1,by omega,by omega⟩
  unfold zeroDensityCount
  have hh := foldl_min_le_mem (fun k : ℕ =>
    let kr : ℝ := k
    let off := min (τ+kr*(1-2*s)*ν)
      (min (τ+kr*(4-6*s)*ν)
        (max (kr*((18:ℝ)/5-4*s)*ν) (τ+kr*((12:ℝ)/5-4*s)*ν)))
    max (kr*(2*(1-s)*ν)) off) τ hmem
  refine hh.trans (max_le ?_ ((min_le_right _ _).trans (min_le_right _ _)))
  exact hdiag.trans (le_max_right _ _)

/-- The actual zero-density margin is strict inside the transition box
for every height in the range used by the limiting argument. -/
theorem limiting_central_box_margin (s ν u : ℝ)
    (hs0 : (69:ℝ)/100 ≤ s) (hs1 : s ≤ 71/100)
    (hν0 : (17:ℝ)/100 ≤ ν) (hν1 : ν ≤ 18/100)
    (hu0 : (62:ℝ)/100 < u) (hu1 : u < 63/100) :
    0 < zeroDensityMargin (3/4) u s ν := by
  have hν : 0 ≤ ν := by linarith
  have hthree : 3*ν ≤ u := by linarith
  have hfour : u ≤ 4*ν := by linarith
  have hd1 : (1:ℝ)*(2*(1-s)*ν) ≤ 1/4+(1:ℝ)*(1-2*s)*ν := by nlinarith
  have hd3 : (3:ℝ)*(2*(1-s)*ν) ≤ u+(3:ℝ)*(1-2*s)*ν := by nlinarith
  have hg3 := count_le_mean_branch u s ν 3 (by norm_num) (by norm_num) hd3
  let n := min (zeroDensityCount u s ν) (zeroDensityGlobal u s)
  let m := min n (zeroDensityCount (1/4) s ν)
  have hn3 : n ≤ u+3*(1-2*s)*ν := (min_le_left _ _).trans (by simpa using hg3)
  have hn4 : n ≤ 8*(1-s)*ν := by
    have hmem : 4 ∈ List.range' 1 36 := by rw [List.mem_range']; exact ⟨3,by norm_num,by norm_num⟩
    unfold zeroDensityCount at *
    have hh := foldl_min_le_mem (fun k : ℕ =>
      let kr : ℝ := k
      let off := min (u+kr*(1-2*s)*ν)
        (min (u+kr*(4-6*s)*ν)
          (max (kr*((18:ℝ)/5-4*s)*ν) (u+kr*((12:ℝ)/5-4*s)*ν)))
      max (kr*(2*(1-s)*ν)) off) u hmem
    have hdiag : u+4*(1-2*s)*ν ≤ 8*(1-s)*ν := by nlinarith
    have hmax : max (4*(2*(1-s)*ν))
      (min (u+4*(1-2*s)*ν)
        (min (u+4*(4-6*s)*ν)
          (max (4*((18:ℝ)/5-4*s)*ν) (u+4*((12:ℝ)/5-4*s)*ν)))) ≤ 8*(1-s)*ν :=
      max_le (by ring_nf; linarith) ((min_le_left _ _).trans hdiag)
    exact (min_le_left _ _).trans (hh.trans (by simpa using hmax))
  by_cases hlow : s ≤ 7/10
  · have hl := count_le_mean_branch (1/4) s ν 1 (by norm_num) (by norm_num) (by simpa using hd1)
    have hm : m ≤ 1/4+(1-2*s)*ν := (min_le_right _ _).trans (by simpa using hl)
    have hsum : n+m ≤ min (1/4+(1-2*s)*ν+8*(1-s)*ν)
        (1/4+(1-2*s)*ν+u+3*(1-2*s)*ν) := by
      apply le_min <;> linarith
    have hbranch := low_box_mean_value_branches s u ν hs0 hlow hu1
    have hnm : 0 < 2*(1-s)-n-m := by linarith
    simpa only [zeroDensityMargin, show (1:ℝ)-3/4 = 1/4 by norm_num, n,m] using hnm
  · have hs7 : (7:ℝ)/10 ≤ s := by linarith
    have hprod : (2*s-2/5)*ν ≤ (51:ℝ)/50*(18/100) := by
      exact mul_le_mul (by linarith) hν1 hν (by norm_num)
    have hdgm1 : (1:ℝ)*(2*(1-s)*ν) ≤ 1/4+(1:ℝ)*((12:ℝ)/5-4*s)*ν := by nlinarith
    have hoffgm1 : (1:ℝ)*((18:ℝ)/5-4*s)*ν ≤ 1/4+(1:ℝ)*((12:ℝ)/5-4*s)*ν := by nlinarith
    have hlocal := count_le_gm_branch (1/4) s ν 1 (by norm_num) (by norm_num) (by simpa using hdgm1)
    have hlocal' : zeroDensityCount (1/4) s ν ≤ 1/4+(12/5-4*s)*ν := by
      apply hlocal.trans
      apply max_le <;> norm_num at * <;> linarith
    have hm : m ≤ 1/4+(12/5-4*s)*ν := (min_le_right _ _).trans hlocal'
    have hdgm3 : (3:ℝ)*(2*(1-s)*ν) ≤ u+(3:ℝ)*((12:ℝ)/5-4*s)*ν := by nlinarith
    have hgm := count_le_gm_branch u s ν 3 (by norm_num) (by norm_num) hdgm3
    have hngm : n ≤ max (3*(18/5-4*s)*ν) (u+3*(12/5-4*s)*ν) :=
      (min_le_left _ _).trans (by simpa using hgm)
    have hn : n ≤ min (min (8*(1-s)*ν) (u+3*(1-2*s)*ν))
        (max (3*(18/5-4*s)*ν) (u+3*(12/5-4*s)*ν)) := le_min (le_min hn4 hn3) hngm
    have hbranch := high_box_source_minimum s u ν hs7 hs1 hu1
    have hsum : n+m ≤ min (min (1/4+(12/5-4*s)*ν+8*(1-s)*ν)
          (1/4+(12/5-4*s)*ν+u+3*(1-2*s)*ν))
        (max (1/4+(12/5-4*s)*ν+3*(18/5-4*s)*ν)
          (1/4+(12/5-4*s)*ν+u+3*(12/5-4*s)*ν)) := by
      have heq : (1/4+(12/5-4*s)*ν) +
          min (min (8*(1-s)*ν) (u+3*(1-2*s)*ν))
            (max (3*(18/5-4*s)*ν) (u+3*(12/5-4*s)*ν)) =
          min (min (1/4+(12/5-4*s)*ν+8*(1-s)*ν)
            (1/4+(12/5-4*s)*ν+u+3*(1-2*s)*ν))
          (max (1/4+(12/5-4*s)*ν+3*(18/5-4*s)*ν)
            (1/4+(12/5-4*s)*ν+u+3*(12/5-4*s)*ν)) := by simp [add_min,add_max,add_assoc]
      rw [← heq]
      linarith
    have hnm : 0 < 2*(1-s)-n-m := by linarith
    simpa only [zeroDensityMargin, show (1:ℝ)-3/4 = 1/4 by norm_num, n,m] using hnm

#print axioms count_le_mean_branch
#print axioms count_le_gm_branch
#print axioms limiting_central_box_margin
end GoldbachLimit
