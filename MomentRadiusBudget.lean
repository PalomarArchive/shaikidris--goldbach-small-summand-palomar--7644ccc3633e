module
public import MomentClassMertens
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Above the L² radius, the floor of log D / 4 is large and its logarithm
is no greater than the budget denominator log log(D/L). -/
theorem radius_cutoff_log_le_budget (L D : ℝ)
    (hL : Real.exp 4 ≤ L) (hD : L^2 ≤ D) :
    let K := ⌊Real.log D / 4⌋₊
    2 ≤ K ∧ Real.log K ≤ Real.log (Real.log (D/L)) := by
  let K := ⌊Real.log D / 4⌋₊
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hL
  have hDpos : 0 < D := lt_of_lt_of_le (sq_pos_of_pos hLpos) hD
  have hlogL : 4 ≤ Real.log L := by
    have h := Real.log_le_log (Real.exp_pos 4) hL
    simpa only [Real.log_exp] using h
  have hlogD : 2 * Real.log L ≤ Real.log D := by
    have h := Real.log_le_log (sq_pos_of_pos hLpos) hD
    rw [Real.log_pow] at h
    simpa only [Nat.cast_ofNat] using h
  have hKtwo : 2 ≤ K := by
    apply Nat.le_floor
    change (2:ℝ) ≤ Real.log D / 4
    linarith
  have hKle : (K:ℝ) ≤ Real.log D / 4 := Nat.floor_le (by linarith)
  have hquot : Real.log (D/L) = Real.log D - Real.log L :=
    Real.log_div (ne_of_gt hDpos) (ne_of_gt hLpos)
  have hKpos : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hcmp : (K:ℝ) ≤ Real.log (D/L) := by rw [hquot]; linarith
  exact ⟨hKtwo, Real.log_le_log hKpos hcmp⟩

/-- The manuscript's radius-adjusted shift budget implies the L/log K
budget required by the Mertens class-size estimate. -/
theorem radius_adjusted_budget_implies_cutoff_budget
    (L D A k : ℝ) (hL : Real.exp 4 ≤ L) (hD : L^2 ≤ D)
    (hA : 0 ≤ A) (hk : k ≤ A*L / Real.log (Real.log (D/L))) :
    k ≤ A*L / Real.log (⌊Real.log D / 4⌋₊ : ℕ) := by
  obtain ⟨hKtwo,hlog⟩ := radius_cutoff_log_le_budget L D hL hD
  have hKlog : 0 < Real.log (⌊Real.log D / 4⌋₊ : ℕ) :=
    Real.log_pos (by exact_mod_cast (show 1 < ⌊Real.log D / 4⌋₊ by omega))
  have hLpos : 0 ≤ L := (Real.exp_pos 4).le.trans hL
  exact hk.trans (div_le_div_of_nonneg_left (mul_nonneg hA hLpos) hKlog hlog)

/-- The same cutoff controls the logarithmic discriminant input required by
the uniform (A.3) comparison. -/
theorem radius_cutoff_controls_discriminant (L D : ℝ)
    (hL : Real.exp 4 ≤ L) (hD : L^2 ≤ D) :
    Real.log (2*D) ≤ 16 * (⌊Real.log D / 4⌋₊ : ℕ) := by
  let K := ⌊Real.log D / 4⌋₊
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hL
  have hDpos : 0 < D := lt_of_lt_of_le (sq_pos_of_pos hLpos) hD
  have hlogL : 4 ≤ Real.log L := by
    have h := Real.log_le_log (Real.exp_pos 4) hL
    simpa only [Real.log_exp] using h
  have hlogD : 2 * Real.log L ≤ Real.log D := by
    have h := Real.log_le_log (sq_pos_of_pos hLpos) hD
    rw [Real.log_pow] at h
    simpa only [Nat.cast_ofNat] using h
  have hfloor := Nat.lt_floor_add_one (Real.log D / 4)
  have hlog2 : Real.log (2:ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (ne_of_gt hDpos)]
  change Real.log 2 + Real.log D ≤ 16*(K:ℝ)
  linarith

/-- The paper's radius-dependent prime cutoff tends to infinity whenever
the radius remains at least L². -/
theorem radius_cutoff_tendsto (D : ℝ → ℝ)
    (hD : ∀ᶠ L : ℝ in atTop, L^2 ≤ D L) :
    Tendsto (fun L : ℝ => ⌊Real.log (D L) / 4⌋₊) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [hD, eventually_ge_atTop (Real.exp 4),
    Real.tendsto_log_atTop.eventually_ge_atTop (4*(n:ℝ))] with L hDL hL hlog
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hL
  have hLone : 1 ≤ L := by
    have : (1:ℝ) ≤ Real.exp 4 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hLD : L ≤ D L := by nlinarith
  have hlogD := Real.log_le_log hLpos hLD
  apply Nat.le_floor
  change (n:ℝ) ≤ Real.log (D L) / 4
  linarith

/-- The radius-adjusted shift budget therefore bounds the class-size
parameter uniformly throughout the paper's D ≥ L² regime. -/
theorem radius_adjusted_class_size_bound (D : ℝ → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hD : ∀ᶠ L : ℝ in atTop, L^2 ≤ D L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ J : Finset ℤ,
      (J.card : ℝ) ≤ A*L / Real.log (Real.log (D L/L)) →
      (J.card : ℝ) *
        ((∏ p ∈ primeCutoff (⌊Real.log (D L)/4⌋₊), (p:ℝ) / ((p:ℝ)-1)) / L) ≤ C := by
  obtain ⟨C,hC,hbound⟩ := moment_class_size_from_radius_budget A hA
  refine ⟨C,hC,?_⟩
  have hcut := (radius_cutoff_tendsto D hD).eventually hbound
  filter_upwards [hcut,hD,eventually_ge_atTop (Real.exp 4)] with L hK hDL hL
  intro J hJ
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hL
  exact hK J L hLpos (radius_adjusted_budget_implies_cutoff_budget L (D L) A J.card hL hDL hA hJ)

/-- In the large-radius regime, the class-size and (A.3) cutoff assumptions
follow from the paper's radius-adjusted budget. The prime-progression inputs
and the nonzero-target condition remain explicit. -/
theorem normalized_second_moment_under_radius_budget
    (M : ℕ) (w χ : ℝ → ℝ) (ρ r C₀ B : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hC₀ : 0 ≤ C₀) (hB : 0 ≤ B)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (J : ℝ → Finset ℤ) (N : ℝ → ℕ) (P : ℝ → Finset ℕ) (Y : ℝ → ℝ) (D : ℝ → ℤ)
    (hbase : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ n ∈ P L, ∀ a ∈ J L, (n:ℤ)+a ≠ 0))
    (hinputs : ∀ j ≤ M, ∀ k ≤ M, ∀ᶠ L : ℝ in atTop,
      ∃ (D' : ℤ) (A z : ℝ) (E : ℕ → ℝ) (R : ℕ),
        MomentEnvelopeInput j k ρ C₀ L (J L) D' (N L) (P L) (Y L) A z E R)
    (hD : ∀ᶠ L : ℝ in atTop, L^2 ≤ (D L:ℝ))
    (hshifts : ∀ᶠ L : ℝ in atTop, 1 ≤ D L ∧
      (∀ a ∈ J L, a ≠ 0) ∧ (∀ a ∈ J L, |a| ≤ D L) ∧
      ((J L).card : ℝ) ≤ B*L / Real.log (Real.log ((D L:ℝ)/L))) :
    Tendsto (fun L : ℝ =>
      (∑ n ∈ P L, Real.log n * (fullSimplexDivisorWeight n M w χ L (J L))^2) / Y L -
      ∑ j ∈ Finset.range (M+1),
        momentClassCoefficient (J L) (⌊Real.log (D L:ℝ)/4⌋₊) j L *
        (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
          (lightTruncatedSimplexIntegrand M j w χ u)^2 : ℝ)) atTop (𝓝 0) := by
  let R : ℝ → ℝ := fun L => (D L:ℝ)
  let K : ℝ → ℕ := fun L => ⌊Real.log (R L)/4⌋₊
  have hD' : ∀ᶠ L : ℝ in atTop, L^2 ≤ R L := hD
  have hK : Tendsto K atTop atTop := radius_cutoff_tendsto R hD'
  obtain ⟨C,hC,hsize⟩ := radius_adjusted_class_size_bound R B hB hD'
  apply normalized_second_moment_under_class_size_bound M w χ ρ r C₀ 16 C
    hρ hr hC₀ (by norm_num) hw hwcompact hχ hcut hvanish J N P Y K hK hbase hinputs
  filter_upwards [hD',hshifts,hsize,eventually_ge_atTop (Real.exp 4),
    hK.eventually_ge_atTop 3] with L hDL hs hsize' hL hKthree
  obtain ⟨hDpos,hnz,hbound,hbudget⟩ := hs
  have hLpos : 0 < L := lt_of_lt_of_le (Real.exp_pos _) hL
  have hscale := radius_cutoff_controls_discriminant L (R L) hL hDL
  exact ⟨D L,hnz,hDpos,hbound,hKthree,hscale,hLpos,hsize' (J L) hbudget⟩

#print axioms radius_cutoff_log_le_budget
#print axioms radius_adjusted_budget_implies_cutoff_budget
#print axioms radius_cutoff_controls_discriminant
#print axioms radius_cutoff_tendsto
#print axioms radius_adjusted_class_size_bound
#print axioms normalized_second_moment_under_radius_budget
end PrimeShifts
