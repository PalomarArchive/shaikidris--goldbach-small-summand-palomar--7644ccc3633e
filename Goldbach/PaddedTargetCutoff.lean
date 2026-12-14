module
public import Goldbach.UniformTargetGeometry
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter PrimeShifts
open scoped Topology

/-- Every integer in the full source block stays above the marker cutoff
after a shift of manuscript radius, for any fixed 0 < ρ < 1. -/
theorem padded_targets_above_marker_cutoff (ρ θ : ℝ)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ᶠ L : ℝ in atTop,
      ∀ n ∈ Finset.Ioc ⌈Real.exp L⌉₊ (⌈Real.exp L⌉₊ + roundedFullY θ L),
      ∀ a : ℤ, |a| ≤ (⌊L^4⌋₊:ℤ) →
        (n:ℤ)+a = ((((n:ℤ)+a).toNat:ℕ):ℤ) ∧
        ⌈Real.exp (ρ*L)⌉₊ < ((n:ℤ)+a).toNat := by
  have hδ : 0 < 1-ρ := by linarith
  have hexp : Tendsto (fun L : ℝ => Real.exp ((1-ρ)*L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos hδ).mpr tendsto_id)
  filter_upwards [hexp.eventually_ge_atTop 8,
    (Real.tendsto_exp_div_pow_atTop 4).eventually_ge_atTop 8,
    eventually_ge_atTop (1:ℝ)] with L hmargin hpoly hL
  intro n hn a ha
  have hLpos : 0 < L := by linarith
  have hNhi : ((⌈Real.exp (ρ*L)⌉₊:ℕ):ℝ) ≤ Real.exp (ρ*L)+1 :=
    (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
  have hρexp : 1 ≤ Real.exp (ρ*L) := by
    simpa using Real.exp_le_exp.mpr (show (0:ℝ) ≤ ρ*L by positivity)
  have hfactor : 8*Real.exp (ρ*L) ≤ Real.exp L := by
    have hh := mul_le_mul_of_nonneg_left hmargin (Real.exp_pos (ρ*L)).le
    have hid : Real.exp (ρ*L)*Real.exp ((1-ρ)*L) = Real.exp L := by
      rw [← Real.exp_add]
      congr 1
      ring
    nlinarith [hid]
  have hpoly' : (8:ℝ)*L^4 ≤ Real.exp L := by
    exact (le_div_iff₀ (pow_pos hLpos 4)).mp hpoly
  have hfloor : (⌊L^4⌋₊:ℝ) ≤ L^4 := Nat.floor_le (by positivity)
  have hn : Real.exp L < n := lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (Finset.mem_Ioc.mp hn).1)
  have hnN : ((⌈Real.exp (ρ*L)⌉₊:ℕ):ℝ)+(⌊L^4⌋₊:ℝ) < n := by
    nlinarith [Real.exp_pos (ρ*L)]
  have hnint : (⌈Real.exp (ρ*L)⌉₊:ℤ)+(⌊L^4⌋₊:ℤ) < (n:ℤ) := by exact_mod_cast hnN
  have halo := (abs_le.mp ha).1
  have htarget : (⌈Real.exp (ρ*L)⌉₊:ℤ) < (n:ℤ)+a := by omega
  have hnonneg : (0:ℤ) ≤ (n:ℤ)+a := by omega
  have hcast := Int.toNat_of_nonneg hnonneg
  refine ⟨hcast.symm,?_⟩
  have hh : (⌈Real.exp (ρ*L)⌉₊:ℤ) < ((((n:ℤ)+a).toNat:ℕ):ℤ) := by simpa [hcast] using htarget
  exact_mod_cast hh

#print axioms padded_targets_above_marker_cutoff
end GoldbachEvenClasses
