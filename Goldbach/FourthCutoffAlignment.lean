module
public import Goldbach.CutoffAlignment
@[expose] public section
namespace GoldbachEvenClasses
open Filter
open scoped Topology

/-- A strict four-test budget margin absorbs the ceiling operations in
the individual and combined divisor cutoffs. -/
theorem fourth_ceil_cutoff_le (ρ σ : ℝ) (hρ : 0 ≤ ρ)
    (hgap : (ρ+ρ)+(ρ+ρ) < σ) :
    ∀ᶠ L : ℝ in atTop,
      (⌈Real.exp (ρ*L)⌉₊)^4 ≤ ⌈Real.exp (σ*L)⌉₊ := by
  let gap := σ - ((ρ+ρ)+(ρ+ρ))
  have hg : 0 < gap := by dsimp [gap]; linarith
  filter_upwards [eventually_ge_atTop (max 1 (15/gap))] with L hL
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hLgap : 15/gap ≤ L := le_trans (le_max_right _ _) hL
  have hgapL : 15 ≤ gap*L := by
    simpa only [mul_comm] using (div_le_iff₀ hg).mp hLgap
  have hbase : 1 ≤ Real.exp (ρ*L) := by
    have hnon : 0 ≤ ρ*L := mul_nonneg hρ (by linarith)
    have hh := Real.add_one_le_exp (ρ*L)
    linarith
  have hceil : ((⌈Real.exp (ρ*L)⌉₊:ℕ):ℝ) ≤ 2*Real.exp (ρ*L) := by
    have hh := (Nat.ceil_lt_add_one (Real.exp_pos (ρ*L)).le).le
    linarith
  have hbig : 16 ≤ Real.exp (gap*L) := by
    have hh := Real.add_one_le_exp (gap*L)
    linarith
  have hid : (Real.exp (ρ*L))^4 * Real.exp (gap*L) = Real.exp (σ*L) := by
    calc
      _ = (Real.exp (ρ*L)*Real.exp (ρ*L)) *
            (Real.exp (ρ*L)*Real.exp (ρ*L)) * Real.exp (gap*L) := by ring
      _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        dsimp [gap]
        ring
  have hpow : (((⌈Real.exp (ρ*L)⌉₊:ℕ):ℝ)^4) ≤ 16*(Real.exp (ρ*L))^4 := by
    calc
      _ ≤ (2*Real.exp (ρ*L))^4 := pow_le_pow_left₀ (by positivity) hceil 4
      _ = _ := by ring
  have hmul := mul_le_mul_of_nonneg_left hbig (pow_nonneg (Real.exp_pos (ρ*L)).le 4)
  have hreal : (((⌈Real.exp (ρ*L)⌉₊:ℕ)^4:ℕ):ℝ) ≤ Real.exp (σ*L) := by
    push_cast
    rw [← hid]
    nlinarith
  have hlast : Real.exp (σ*L) ≤ ((⌈Real.exp (σ*L)⌉₊:ℕ):ℝ) := Nat.le_ceil _
  exact_mod_cast hreal.trans hlast

#print axioms fourth_ceil_cutoff_le
end GoldbachEvenClasses
