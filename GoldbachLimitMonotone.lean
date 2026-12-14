module
public import GoldbachLimitExteriorSound
public import GoldbachLimitHighSound
@[expose] public section
namespace GoldbachLimit
open Goldbach

/-- Increasing the height parameter cannot decrease the polynomial-count
upper envelope. -/
theorem zero_density_count_mono_height (s ν u v : ℝ) (huv : u ≤ v) :
    zeroDensityCount u s ν ≤ zeroDensityCount v s ν := by
  unfold zeroDensityCount
  have hentry (k : ℕ) :
      max ((k:ℝ)*(2*(1-s)*ν))
        (min (u+(k:ℝ)*(1-2*s)*ν)
          (min (u+(k:ℝ)*(4-6*s)*ν)
            (max ((k:ℝ)*((18:ℝ)/5-4*s)*ν) (u+(k:ℝ)*((12:ℝ)/5-4*s)*ν)))) ≤
      max ((k:ℝ)*(2*(1-s)*ν))
        (min (v+(k:ℝ)*(1-2*s)*ν)
          (min (v+(k:ℝ)*(4-6*s)*ν)
            (max ((k:ℝ)*((18:ℝ)/5-4*s)*ν) (v+(k:ℝ)*((12:ℝ)/5-4*s)*ν)))) := by gcongr
  have hfold (l : List ℕ) : ∀ a b : ℝ, a ≤ b →
      l.foldl (fun acc k => min acc (max ((k:ℝ)*(2*(1-s)*ν))
        (min (u+(k:ℝ)*(1-2*s)*ν)
          (min (u+(k:ℝ)*(4-6*s)*ν)
            (max ((k:ℝ)*((18:ℝ)/5-4*s)*ν) (u+(k:ℝ)*((12:ℝ)/5-4*s)*ν)))))) a ≤
      l.foldl (fun acc k => min acc (max ((k:ℝ)*(2*(1-s)*ν))
        (min (v+(k:ℝ)*(1-2*s)*ν)
          (min (v+(k:ℝ)*(4-6*s)*ν)
            (max ((k:ℝ)*((18:ℝ)/5-4*s)*ν) (v+(k:ℝ)*((12:ℝ)/5-4*s)*ν)))))) b := by
    induction l with
    | nil => intro a b hab; exact hab
    | cons k ks ih =>
      intro a b hab
      exact ih _ _ (min_le_min hab (hentry k))
  exact hfold (List.range' 1 36) u v huv

/-- For s ≤ 1 the full exponent margin cannot increase when the height
parameter increases. -/
theorem zero_density_margin_antitone_height (θ s ν u v : ℝ)
    (hs : s ≤ 1) (huv : u ≤ v) :
    zeroDensityMargin θ v s ν ≤ zeroDensityMargin θ u s ν := by
  have hc := zero_density_count_mono_height s ν u v huv
  have hcoef : 0 ≤ min ((12:ℝ)/5) (3/(2-s)) :=
    le_min (by norm_num) (div_nonneg (by norm_num) (by linarith))
  have hglobal : zeroDensityGlobal u s ≤ zeroDensityGlobal v s := by
    unfold zeroDensityGlobal
    have hh := mul_le_mul_of_nonneg_left huv hcoef
    exact mul_le_mul_of_nonneg_right hh (by linarith)
  have hn := min_le_min hc hglobal
  have hm := min_le_min_right (zeroDensityCount (1-θ) s ν) hn
  unfold zeroDensityMargin
  linarith

/-- The verified exterior certificates persist at every smaller height. -/
theorem limiting_exterior_compact_margin_below (s ν u : ℝ)
    (hs0 : (1:ℝ)/2 ≤ s) (hs1 : s ≤ 97/100)
    (hν0 : (1:ℝ)/50 ≤ ν) (hν1 : ν ≤ 63/200)
    (hout : s ≤ 69/100 ∨ 71/100 ≤ s ∨ ν ≤ 17/100 ∨ 18/100 ≤ ν)
    (hu : u ≤ 63/100) : 0 < zeroDensityMargin (3/4) u s ν := by
  have hh := limiting_exterior_compact_margin s ν hs0 hs1 hν0 hν1 hout
  have hm := zero_density_margin_antitone_height (3/4) s ν u (63/100) (by linarith) hu
  linarith

/-- The verified high-strip margin also persists at smaller heights. -/
theorem limiting_high_strip_margin_below (s ν u : ℝ)
    (hs0 : (97:ℝ)/100 ≤ s) (hs1 : s < 1)
    (hν0 : (1:ℝ)/50 ≤ ν) (hν1 : ν ≤ 63/200)
    (hu : u ≤ 63/100) : 0 < zeroDensityMargin (3/4) u s ν := by
  have hh := limiting_high_strip_margin s ν hs0 hs1 hν0 hν1
  have hm := zero_density_margin_antitone_height (3/4) s ν u (63/100) hs1.le hu
  linarith

#print axioms zero_density_count_mono_height
#print axioms zero_density_margin_antitone_height
#print axioms limiting_exterior_compact_margin_below
#print axioms limiting_high_strip_margin_below
end GoldbachLimit
