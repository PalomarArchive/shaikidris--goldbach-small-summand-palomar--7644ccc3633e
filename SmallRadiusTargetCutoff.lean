module
public import SmallRadiusRoundedFourthGeometry
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- On rounded source intervals, all shifts of radius at most L² produce
positive targets strictly above the divisor level ceil(exp(ρL)). -/
theorem rounded_full_target_above_divisor_level (ρ θ : ℝ)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ᶠ L : ℝ in atTop, ∀ (D : ℤ) (H : Finset ℤ),
      (D:ℝ) ≤ L^2 → (∀ a ∈ H, |a| ≤ D) →
      ∀ n ∈ roundedFullPrimes θ L, ∀ a ∈ H,
        let N := ⌈Real.exp (ρ*L)⌉₊
        (n:ℤ)+a = ((((n:ℤ)+a).toNat:ℕ):ℤ) ∧ N < ((n:ℤ)+a).toNat := by
  have hδ : 0 < 1-ρ := by linarith
  have hexp : Tendsto (fun L : ℝ => Real.exp ((1-ρ)*L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos hδ).mpr tendsto_id)
  filter_upwards [hexp.eventually_ge_atTop 4,
    (Real.tendsto_exp_div_pow_atTop 2).eventually_ge_atTop 2,
    eventually_ge_atTop (1:ℝ)] with L hmargin hpoly hL
  intro D H hD hH n hn a ha
  let N : ℕ := ⌈Real.exp (ρ*L)⌉₊
  have hLpos : 0 < L := by linarith
  have hNhi : (N:ℝ) ≤ Real.exp (ρ*L)+1 := (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
  have hρexp : 1 ≤ Real.exp (ρ*L) := by
    simpa using Real.exp_le_exp.mpr (show (0:ℝ) ≤ ρ*L by positivity)
  have hN2 : (N:ℝ) ≤ 2*Real.exp (ρ*L) := by linarith
  have hfactor : 4*Real.exp (ρ*L) ≤ Real.exp L := by
    have hh := mul_le_mul_of_nonneg_left hmargin (Real.exp_pos (ρ*L)).le
    have hid : Real.exp (ρ*L)*Real.exp ((1-ρ)*L) = Real.exp L := by
      rw [← Real.exp_add]
      congr 1
      ring
    nlinarith [hid]
  have hpoly' : 2*L^2 ≤ Real.exp L := by
    exact (le_div_iff₀ (sq_pos_of_pos hLpos)).mp hpoly
  have hND : (N:ℝ)+(D:ℝ) ≤ Real.exp L := by nlinarith
  have hX : Real.exp L ≤ (roundedFullX L:ℝ) := Nat.le_ceil _
  have hn' := hn
  simp only [roundedFullPrimes,primesInBlock,Finset.mem_filter,Finset.mem_Ioc] at hn'
  have hfloor : ⌊(roundedFullX L:ℝ)⌋₊ = roundedFullX L := by simp
  rw [hfloor] at hn'
  have hnr : (N:ℝ)+(D:ℝ) < (n:ℝ) := by
    have hh : (roundedFullX L:ℝ) < n := by exact_mod_cast hn'.1.1
    linarith
  have hni : (N:ℤ)+D < (n:ℤ) := by exact_mod_cast hnr
  have halo := (abs_le.mp (hH a ha)).1
  have htarget : (N:ℤ) < (n:ℤ)+a := by omega
  have hnonneg : (0:ℤ) ≤ (n:ℤ)+a := by omega
  have hcast := Int.toNat_of_nonneg hnonneg
  refine ⟨hcast.symm,?_⟩
  have : (N:ℤ) < ((((n:ℤ)+a).toNat:ℕ):ℤ) := by simpa [hcast] using htarget
  exact_mod_cast this

#print axioms rounded_full_target_above_divisor_level
end PrimeShifts
