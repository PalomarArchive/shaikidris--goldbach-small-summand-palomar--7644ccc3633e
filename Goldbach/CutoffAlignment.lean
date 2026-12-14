module
public import SmallRadiusGeometricCutoff
@[expose] public section
namespace GoldbachEvenClasses
open Filter
open scoped Topology

/-- A strict simplex budget margin absorbs both ceiling operations: the
square of the individual cutoff is eventually below the paired cutoff. -/
theorem paired_ceil_cutoff_le (ρ σ : ℝ) (hρ : 0 ≤ ρ) (hgap : ρ+ρ < σ) :
    ∀ᶠ L : ℝ in atTop,
      (⌈Real.exp (ρ*L)⌉₊)^2 ≤ ⌈Real.exp (σ*L)⌉₊ := by
  have hg : 0 < σ - (ρ+ρ) := by linarith
  filter_upwards [eventually_ge_atTop (max 1 (3/(σ-(ρ+ρ))))] with L hL
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hLgap : 3/(σ-(ρ+ρ)) ≤ L := le_trans (le_max_right _ _) hL
  have hgapL : 3 ≤ (σ-(ρ+ρ))*L := by
    simpa only [mul_comm] using (div_le_iff₀ hg).mp hLgap
  have hbase : 1 ≤ Real.exp (ρ*L) := by
    have hnon : 0 ≤ ρ*L := mul_nonneg hρ (by linarith)
    have hh := Real.add_one_le_exp (ρ*L)
    linarith
  have hceil : ((⌈Real.exp (ρ*L)⌉₊:ℕ):ℝ) ≤ 2*Real.exp (ρ*L) := by
    have hh := (Nat.ceil_lt_add_one (Real.exp_pos (ρ*L)).le).le
    linarith
  have hbig : 4 ≤ Real.exp ((σ-(ρ+ρ))*L) := by
    have hh := Real.add_one_le_exp ((σ-(ρ+ρ))*L)
    linarith
  have hid : (Real.exp (ρ*L))^2 * Real.exp ((σ-(ρ+ρ))*L) = Real.exp (σ*L) := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hmul := mul_le_mul_of_nonneg_left hbig (sq_nonneg (Real.exp (ρ*L)))
  have hceilnon : 0 ≤ ((⌈Real.exp (ρ*L)⌉₊:ℕ):ℝ) := by positivity
  have hreal : (((⌈Real.exp (ρ*L)⌉₊:ℕ)^2:ℕ):ℝ) ≤ Real.exp (σ*L) := by
    push_cast
    rw [← hid]
    nlinarith
  have hlast : Real.exp (σ*L) ≤ ((⌈Real.exp (σ*L)⌉₊:ℕ):ℝ) := Nat.le_ceil _
  exact_mod_cast hreal.trans hlast

#print axioms paired_ceil_cutoff_le
end GoldbachEvenClasses
