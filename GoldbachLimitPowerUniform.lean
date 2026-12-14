module
public import GoldbachLimitSmallNu
@[expose] public section
namespace GoldbachLimit

/-- A fixed positive lower length z bounds every selected power by a single
natural number independent of the varying polynomial length. -/
theorem mean_power_choice_uniform (τ z ν : ℝ)
    (hτ : 0 < τ) (hz : 0 < z) (hνz : z ≤ ν) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ ⌈τ/z⌉₊ ∧
      τ ≤ (k:ℝ)*ν ∧ (k:ℝ)*ν < τ+ν := by
  have hν : 0 < ν := lt_of_lt_of_le hz hνz
  let k := ⌈τ/ν⌉₊
  have hkle : k ≤ ⌈τ/z⌉₊ := by
    apply Nat.ceil_mono
    exact div_le_div_of_nonneg_left hτ.le hz hνz
  have hk1 : 1 ≤ k := Nat.ceil_pos.mpr (div_pos hτ hν)
  have hkl : τ ≤ (k:ℝ)*ν := by
    exact (div_le_iff₀ hν).mp (Nat.le_ceil _)
  have hku : (k:ℝ)*ν < τ+ν := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hτ.le hν.le)) hν
    have heq : (τ/ν+1)*ν = τ+ν := by field_simp
    dsimp [k]
    linarith
  exact ⟨k,hk1,hkle,hkl,hku⟩

/-- For a fixed lower cutoff z the global and local count estimates only
need finitely many powers, uniformly across all admissible lengths. -/
theorem small_nu_margin_finite_powers (s u d z ν n m : ℝ)
    (hs : s < 1) (hu : 0 < u) (hd : 0 < d) (hz : 0 < z)
    (hνz : z ≤ ν) (hbudget : u+d+2*ν < 1)
    (hn : ∀ k : ℕ, 1 ≤ k → k ≤ ⌈u/z⌉₊ → u ≤ (k:ℝ)*ν →
      n ≤ max (2*(1-s)*(k:ℝ)*ν) (u+(1-2*s)*(k:ℝ)*ν))
    (hm : ∀ k : ℕ, 1 ≤ k → k ≤ ⌈d/z⌉₊ → d ≤ (k:ℝ)*ν →
      m ≤ max (2*(1-s)*(k:ℝ)*ν) (d+(1-2*s)*(k:ℝ)*ν)) :
    n+m < 2*(1-s) := by
  obtain ⟨ku,hku,hkub,hul,huu⟩ := mean_power_choice_uniform u z ν hu hz hνz
  obtain ⟨kd,hkd,hkdb,hdl,hdu⟩ := mean_power_choice_uniform d z ν hd hz hνz
  have hn' := (hn ku hku hkub hul).trans (max_le (le_refl _) (mean_offdiag_le_diag u s ν ku hul))
  have hm' := (hm kd hkd hkdb hdl).trans (max_le (le_refl _) (mean_offdiag_le_diag d s ν kd hdl))
  have hsum : (ku:ℝ)*ν + (kd:ℝ)*ν < 1 := by linarith
  have hprod : 2*(1-s)*((ku:ℝ)*ν+(kd:ℝ)*ν) < 2*(1-s)*1 :=
    mul_lt_mul_of_pos_left hsum (by linarith)
  nlinarith

#print axioms mean_power_choice_uniform
#print axioms small_nu_margin_finite_powers
end GoldbachLimit
