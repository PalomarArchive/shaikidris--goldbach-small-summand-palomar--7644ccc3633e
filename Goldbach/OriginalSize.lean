module
public import Goldbach.OriginalEvent
public import Goldbach.PaddedTargetCutoff
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter PrimeShifts
open scoped Topology

/-- On the manuscript block, all original summands have complements larger
than the primorial modulus, eventually and uniformly over the list. -/
theorem manuscript_original_complement_large (θ : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      ∀ n ∈ Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L),
      ∀ p : ℕ, p ≤ ⌊L^2*Real.log L⌋₊ →
        p ≤ n ∧ primorial (smallRadiusCutoff L) < n-p := by
  have hexp : Tendsto (fun L : ℝ => Real.exp ((1/2:ℝ)*L) / (((1/2:ℝ)*L)^2)) atTop atTop :=
    (Real.tendsto_exp_div_pow_atTop 2).comp
      ((tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ)<1/2)).mpr tendsto_id)
  filter_upwards [padded_targets_above_marker_cutoff (1/2) θ (by norm_num) (by norm_num),
    manuscript_padding_radius_eventual 0 le_rfl,
    hexp.eventually_ge_atTop 8, eventually_ge_atTop (1:ℝ)] with L htarget hradius hexpL hL
  intro n hn p hp
  let W := primorial (smallRadiusCutoff L)
  have hW : (W:ℝ) ≤ L^2 := manuscript_primorial_le_square L hL
  have hH : ((⌊L^2*Real.log L⌋₊:ℕ):ℝ) < L^4 := by
    dsimp only at hradius
    have : (⌊L^2*Real.log L⌋₊:ℝ) ≤
        ((⌊L^2*Real.log L⌋₊ + (⌈4*(0+1)/(((primorial (smallRadiusCutoff L):ℝ) /
          (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)⌉₊+1)*
          primorial (smallRadiusCutoff L):ℕ):ℝ) := by exact_mod_cast (Nat.le_add_right _ _)
    linarith
  have hpbound : (p:ℤ) ≤ (⌊L^4⌋₊:ℤ) := by
    have hpR : (p:ℝ) ≤ (⌊L^2*Real.log L⌋₊:ℝ) := by exact_mod_cast hp
    have : p ≤ ⌊L^4⌋₊ := Nat.le_floor (le_of_lt (lt_of_le_of_lt hpR hH))
    exact_mod_cast this
  have ha : |(-(p:ℤ))| ≤ (⌊L^4⌋₊:ℤ) := by simpa using hpbound
  obtain ⟨heq,hcut⟩ := htarget n hn (-(p:ℤ)) ha
  have hLp : 0 < (1/2:ℝ)*L := by positivity
  have hbig : L^2 < Real.exp ((1/2:ℝ)*L) := by
    have h := (le_div_iff₀ (pow_pos hLp 2)).mp hexpL
    nlinarith [sq_nonneg L]
  have hWcut : W < ⌈Real.exp ((1/2:ℝ)*L)⌉₊ := by
    have hc := Nat.le_ceil (Real.exp ((1/2:ℝ)*L))
    have : (W:ℝ) < (⌈Real.exp ((1/2:ℝ)*L)⌉₊:ℝ) := lt_of_le_of_lt hW (lt_of_lt_of_le hbig hc)
    exact_mod_cast this
  have hnonneg : (0:ℤ) ≤ (n:ℤ)-(p:ℤ) := by
    rw [show (n:ℤ)-(p:ℤ) = (n:ℤ)+(-(p:ℤ)) by ring, heq]
    exact Int.natCast_nonneg _
  have hpn : p ≤ n := by exact_mod_cast (sub_nonneg.mp hnonneg)
  refine ⟨hpn,?_⟩
  have hcast : (((n:ℤ)+(-(p:ℤ))).toNat) = n-p := by
    rw [show (n:ℤ)+(-(p:ℤ)) = (n:ℤ)-(p:ℤ) by ring, ← Int.natCast_sub hpn, Int.toNat_natCast]
  simpa [hcast] using lt_trans hWcut hcut

#print axioms manuscript_original_complement_large
end GoldbachEvenClasses
