module
public import MomentTestL2
public import MomentSmoothCancellation
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory
open scoped ContDiff

/-- The deletion of the final variable factors into the product of the
remaining weights and the cutoff-averaging bracket. -/
theorem simplex_deletion_identity (j : ℕ) (w χ : ℝ → ℝ) (t : Fin j → ℝ) :
    let f : (n : ℕ) → (Fin n → ℝ) → ℝ :=
      fun n v => (-1:ℝ)^n * χ (∑ i, v i) * ∏ i, w (v i)
    f j t + ∫ u : ℝ, f (j+1) (Fin.snoc t u) =
      (-1:ℝ)^j * (∏ i, w (t i)) *
        (χ (∑ i, t i) - ∫ u : ℝ, w u * χ ((∑ i, t i)+u)) := by
  classical
  dsimp only
  have heq : (fun u : ℝ => (-1:ℝ)^(j+1) * χ (∑ i : Fin (j+1), (@Fin.snoc j (fun _ => ℝ) t u i)) *
        ∏ i : Fin (j+1), w ((@Fin.snoc j (fun _ => ℝ) t u i))) =
      (fun u => -((-1:ℝ)^j * ∏ i, w (t i)) * (w u * χ ((∑ i, t i)+u))) := by
    funext u
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.snoc_last, Fin.snoc_castSucc, pow_succ]
    ring
  rw [heq, integral_const_mul]
  ring

/-- Pointwise deletion estimate for the actual scaled cancellation density.
The L² integration is a separate step. -/
theorem scaled_simplex_deletion_pointwise (j : ℕ) (g χ : ℝ → ℝ) (K Λ B : ℝ)
    (hK : 0 < K) (hΛ : 0 < Λ)
    (hg : ∀ u, 0 ≤ g u) (hgcont : Continuous g) (hgcompact : HasCompactSupport g)
    (hχcont : Continuous χ)
    (hmass : ∫ u, g u = Real.sqrt Λ) (hsquare : ∫ u, (g u)^2 = 1)
    (hlip : ∀ s t, |χ s - χ t| ≤ B * |s-t|)
    (t : Fin j → ℝ) :
    let w := fun u : ℝ => K / Real.sqrt Λ * g (K*u)
    let f : (n : ℕ) → (Fin n → ℝ) → ℝ :=
      fun n v => (-1:ℝ)^n * χ (∑ i, v i) * ∏ i, w (v i)
    |f j t + ∫ u : ℝ, f (j+1) (Fin.snoc t u)| ≤
      |∏ i, w (t i)| * ((B / (K*Real.sqrt Λ)) * ∫ u, |u| * g u) := by
  let w := fun u : ℝ => K / Real.sqrt Λ * g (K*u)
  have hb := smooth_scaled_density_cutoff_cancellation g χ K Λ B (∑ i, t i)
    hK hΛ hg hgcont hgcompact hχcont hmass hsquare hlip
  have hid := simplex_deletion_identity j w χ t
  dsimp only at hid ⊢
  rw [hid]
  rw [abs_mul, abs_mul, abs_pow]
  simp only [abs_neg, abs_one, one_pow, one_mul]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

/-- Integrating the pointwise deletion inequality yields the (A.7)
L² upper bound; integrability of the deletion expression is explicit. -/
theorem scaled_simplex_deletion_L2 (j : ℕ) (g χ : ℝ → ℝ) (K Λ B : ℝ)
    (hK : 0 < K) (hΛ : 0 < Λ) (hB : 0 ≤ B)
    (hg : ∀ u, 0 ≤ g u) (hgcont : Continuous g) (hgcompact : HasCompactSupport g)
    (hχcont : Continuous χ)
    (hmass : ∫ u, g u = Real.sqrt Λ) (hsquare : ∫ u, (g u)^2 = 1)
    (hlip : ∀ s t, |χ s - χ t| ≤ B * |s-t|)
    (hDel : Integrable (fun t : Fin j → ℝ =>
      let w := fun u : ℝ => K / Real.sqrt Λ * g (K*u)
      let f : (n : ℕ) → (Fin n → ℝ) → ℝ :=
        fun n v => (-1:ℝ)^n * χ (∑ i, v i) * ∏ i, w (v i)
      (f j t + ∫ u : ℝ, f (j+1) (Fin.snoc t u))^2)) :
    let w := fun u : ℝ => K / Real.sqrt Λ * g (K*u)
    let f : (n : ℕ) → (Fin n → ℝ) → ℝ :=
      fun n v => (-1:ℝ)^n * χ (∑ i, v i) * ∏ i, w (v i)
    (∫ t : Fin j → ℝ, (f j t + ∫ u : ℝ, f (j+1) (Fin.snoc t u))^2) ≤
      ((B / (K*Real.sqrt Λ)) * ∫ u, |u| * g u)^2 * (K/Λ)^j := by
  classical
  let w : ℝ → ℝ := fun u => K / Real.sqrt Λ * g (K*u)
  let c : ℝ := (B / (K*Real.sqrt Λ)) * ∫ u, |u| * g u
  have hc : 0 ≤ c := by
    apply mul_nonneg (div_nonneg hB (mul_nonneg hK.le (Real.sqrt_nonneg Λ)))
    exact integral_nonneg (fun u => mul_nonneg (abs_nonneg _) (hg u))
  have hw : Continuous w := continuous_const.mul (hgcont.comp (continuous_const.mul continuous_id))
  have hwc : HasCompactSupport w := by
    have hsc : HasCompactSupport (fun u : ℝ => g (K*u)) := by
      simpa only [smul_eq_mul] using hgcompact.comp_smul (ne_of_gt hK)
    exact hsc.mul_left
  have hsqc : HasCompactSupport (fun u => (w u)^2) := by
    have hh : HasCompactSupport (fun u => w u * w u) := hwc.mul_right
    simpa only [pow_two] using hh
  have hsqi : Integrable (fun u => (w u)^2) :=
    (hw.pow 2).integrable_of_hasCompactSupport hsqc
  have hprodi : Integrable (fun t : Fin j → ℝ => c^2 * ∏ i, (w (t i))^2) :=
    (Integrable.fintype_prod (fun _ : Fin j => hsqi)).const_mul _
  have hpoint : ∀ t : Fin j → ℝ,
      (let f : (n : ℕ) → (Fin n → ℝ) → ℝ :=
        fun n v => (-1:ℝ)^n * χ (∑ i, v i) * ∏ i, w (v i)
       (f j t + ∫ u : ℝ, f (j+1) (Fin.snoc t u))^2) ≤
        c^2 * ∏ i, (w (t i))^2 := by
    intro t
    have hb := scaled_simplex_deletion_pointwise j g χ K Λ B hK hΛ hg hgcont hgcompact
      hχcont hmass hsquare hlip t
    dsimp only at hb ⊢
    have hs := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (abs_nonneg _) hc)).2 hb
    rw [sq_abs, mul_pow, sq_abs, ← Finset.prod_pow] at hs
    nlinarith
  have hm := integral_mono hDel hprodi hpoint
  calc
    _ ≤ ∫ t : Fin j → ℝ, c^2 * ∏ i, (w (t i))^2 := hm
    _ = c^2 * (∫ u, (w u)^2)^j := by
      rw [integral_const_mul]
      congr 1
      simpa using (integral_fintype_prod_volume_eq_pow (ι := Fin j) (fun u : ℝ => (w u)^2))
    _ = _ := by rw [(scaled_cancellation_density g K Λ hK hΛ hmass hsquare).2.1]

#print axioms scaled_simplex_deletion_L2
#print axioms simplex_deletion_identity
#print axioms scaled_simplex_deletion_pointwise
end PrimeShifts
