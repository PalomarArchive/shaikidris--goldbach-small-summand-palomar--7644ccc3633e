module
public import MomentMixedFaceExtension
public import MomentDeletedRegularity
public import MomentTruncatedPaired
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

theorem exists_truncated_simplex_flat_orthant_extension (M j : ℕ)
    (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) :
    ∃ F : (Fin j → ℝ) → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ t, (∀ i, 0 ≤ t i) → ρ ≤ ∑ i, t i → F t = 0) ∧
      (∀ t, (∀ i, 0 ≤ t i) → F t = orthantCumulative (lightTruncatedSimplexIntegrand M j w χ) t) ∧
      (∀ (L : ℝ), 0 < L → ∀ d : Fin j → ℕ,
        F (fun i => Real.log (d i) / L) = truncatedCumulativeSimplexTest M w χ L j d) ∧
      (∀ v : Fin j → ℝ, (∀ q, 0 ≤ v q) → ∀ (i : Fin j) (s t : ℝ),
        0 ≤ s → 0 ≤ t → s ≤ r → t ≤ r → F (Function.update v i s) = F (Function.update v i t)) := by
  classical
  by_cases hj : j ≤ M
  · let f : (Fin j → ℝ) → ℝ := fun t => (-1:ℝ)^j * χ (∑ i, t i) * ∏ i, w (t i)
    obtain ⟨hf,hfc,hfs⟩ := smooth_simplex_test_family j w χ ρ hw hwcompact hχ hcut
    obtain ⟨F,hF,hFc,hmatch,hFs⟩ := exists_cumulative_smooth_compact_extension f ρ hρ hf hfc hfs
    refine ⟨F,hF,hFc,hFs,?_,?_,?_⟩
    · intro t ht
      have he : lightTruncatedSimplexIntegrand M j w χ = f := by
        funext u
        simp [lightTruncatedSimplexIntegrand, hj, f]
      rw [he]
      exact hmatch t ht
    · intro L hL d
      have hnonneg : ∀ i, 0 ≤ Real.log (d i) / L := fun i => div_nonneg (Real.log_natCast_nonneg _) hL.le
      rw [hmatch _ hnonneg]
      simp [truncatedCumulativeSimplexTest, hj, f]
    · intro v hv i s t hs ht hsr htr
      have hvs : ∀ q, 0 ≤ Function.update v i s q := by
        intro q; by_cases hqi : q = i <;> simp [hqi, hs, hv]
      have hvt : ∀ q, 0 ≤ Function.update v i t q := by
        intro q; by_cases hqi : q = i <;> simp [hqi, ht, hv]
      rw [hmatch _ hvs,hmatch _ hvt]
      exact orthant_integral_coordinate_flat f i r (fun u hu => simplex_product_support_below w χ r hvanish i u hu) v s t hsr htr
  · refine ⟨0,contDiff_const,HasCompactSupport.zero,?_,?_,?_,?_⟩
    · intro t ht hs; rfl
    · intro t ht; simp [lightTruncatedSimplexIntegrand, hj, orthantCumulative]
    · intro L hL d; simp [truncatedCumulativeSimplexTest, hj]
    · intro v hv i s t hs ht hsr htr; rfl

theorem exists_deleted_simplex_flat_orthant_extension (M j : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) :
    ∃ F : (Fin j → ℝ) → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ t, (∀ i, 0 ≤ t i) → ρ ≤ ∑ i, t i → F t = 0) ∧
      (∀ t, (∀ i, 0 ≤ t i) → F t =
        orthantCumulative (lightTruncatedSimplexIntegrand M j w χ) t +
        orthantCumulative (lightTruncatedSimplexIntegrand M (j+1) w χ) (Fin.snoc t 0)) ∧
      (∀ (L : ℝ), 0 < L → ∀ d : Fin j → ℕ,
        F (fun i => Real.log (d i) / L) =
          truncatedCumulativeSimplexTest M w χ L j d +
            truncatedCumulativeSimplexTest M w χ L (j+1) (Fin.snoc d 1)) ∧
      (∀ v : Fin j → ℝ, (∀ q, 0 ≤ v q) → ∀ (i : Fin j) (s t : ℝ),
        0 ≤ s → 0 ≤ t → s ≤ r → t ≤ r → F (Function.update v i s) = F (Function.update v i t)) := by
  obtain ⟨F,hF,hFc,hFs,hFo,hFm,hFflat⟩ := exists_truncated_simplex_flat_orthant_extension M j w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  obtain ⟨G,hG,hGc,hGs,hGo,hGm,hGflat⟩ := exists_truncated_simplex_flat_orthant_extension M (j+1) w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  let ins : (Fin j → ℝ) → (Fin (j+1) → ℝ) := fun t => Fin.snoc t 0
  have hins : ContDiff ℝ ∞ ins := by
    apply contDiff_pi.mpr
    intro i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simpa [ins] using (contDiff_const : ContDiff ℝ ∞ (fun _ : Fin j → ℝ => (0:ℝ)))
    · simpa [ins] using (contDiff_apply ℝ (fun _ : Fin j => ℝ) k)
  have hGc' : HasCompactSupport (fun t : Fin j → ℝ => G (ins t)) := by
    have ht := (orthant_fixed_coordinate_regular G hG.continuous hGc (Fin.last j) 0).2
    simpa only [ins, Fin.insertNth_last'] using ht
  refine ⟨fun t => F t + G (ins t),hF.add (hG.comp hins),hFc.add hGc',?_,?_,?_,?_⟩
  · intro t ht hs
    have hst : ∑ i, ins t i = ∑ i, t i := by
      dsimp [ins]
      rw [Fin.sum_univ_castSucc]
      simp
    have hnon : ∀ i, 0 ≤ ins t i := by
      intro i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simp [ins]
      · simpa [ins] using ht k
    change F t + G (ins t) = 0
    rw [hFs t ht hs, hGs (ins t) hnon (by simpa [hst] using hs)]
    ring
  · intro t ht
    have hnon : ∀ i, 0 ≤ ins t i := by
      intro i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simp [ins]
      · simpa [ins] using ht k
    change F t + G (ins t) = _
    rw [hFo t ht,hGo (ins t) hnon]
  · intro L hL d
    have hcoord : (fun i : Fin (j+1) => Real.log (((Fin.snoc (α := fun _ => ℕ) d 1) i:ℕ):ℝ) / L) =
        ins (fun i => Real.log (d i)/L) := by
      funext i
      refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [ins]
    change F (fun i => Real.log (d i)/L) + G (ins (fun i => Real.log (d i)/L)) = _
    rw [hFm L hL, ← hcoord, hGm L hL]

  · intro v hv i s t hs ht hsr htr
    have hvi : ∀ q, 0 ≤ ins v q := by
      intro q
      refine Fin.lastCases ?_ (fun k => ?_) q
      · simp [ins]
      · simpa [ins] using hv k
    have hinsupdate (u : ℝ) : ins (Function.update v i u) = Function.update (ins v) i.castSucc u := by
      funext q
      refine Fin.lastCases ?_ (fun k => ?_) q
      · have hneq : Fin.last j ≠ i.castSucc := by
          intro he
          have hv := congrArg Fin.val he
          simp only [Fin.val_last, Fin.val_castSucc] at hv
          have hi := i.isLt
          omega
        simp [ins,hneq]
      · by_cases hki : k = i <;> simp [ins,hki]
    change F (Function.update v i s) + G (ins (Function.update v i s)) = F (Function.update v i t) + G (ins (Function.update v i t))
    rw [hFflat v hv i s t hs ht hsr htr, hinsupdate s, hinsupdate t,
      hGflat (ins v) hvi i.castSucc s t hs ht hsr htr]

/-- The same deleted-test extension used for divisor inputs has full
mixed derivative f_j + T f_(j+1) at every positive point. -/
theorem exists_deleted_test_with_full_derivative (M j : ℕ) (w χ : ℝ → ℝ) (ρ r : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0) :
    ∃ F : (Fin j → ℝ) → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ t, (∀ i, 0 ≤ t i) → ρ ≤ ∑ i, t i → F t = 0) ∧
      (∀ (L : ℝ), 0 < L → ∀ d : Fin j → ℕ,
        F (fun i => Real.log (d i) / L) =
          truncatedCumulativeSimplexTest M w χ L j d +
            truncatedCumulativeSimplexTest M w χ L (j+1) (Fin.snoc d 1)) ∧
      (∀ v : Fin j → ℝ, (∀ q, 0 ≤ v q) → ∀ (i : Fin j) (s t : ℝ),
        0 ≤ s → 0 ≤ t → s ≤ r → t ≤ r → F (Function.update v i s) = F (Function.update v i t)) ∧
      (∀ v : Fin j → ℝ, (∀ q, 0 < v q) →
        allNegativeCoordinates j (fun u => (F u : ℂ)) v =
          ((lightTruncatedSimplexIntegrand M j w χ v +
            ∫ x in Set.Ici (0:ℝ), lightTruncatedSimplexIntegrand M (j+1) w χ (Fin.snoc v x) : ℝ) : ℂ)) := by
  obtain ⟨F,hF,hFc,hFs,hmatch,hFm,hflat⟩ :=
    exists_deleted_simplex_flat_orthant_extension M j w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  refine ⟨F,hF,hFc,hFs,hFm,hflat,?_⟩
  intro v hv
  let H : (Fin j → ℝ) → ℂ := fun u =>
    ((orthantCumulative (lightTruncatedSimplexIntegrand M j w χ) u +
      orthantCumulative (lightTruncatedSimplexIntegrand M (j+1) w χ) (Fin.snoc u 0) : ℝ) : ℂ)
  have he : ∀ u : Fin j → ℝ, (∀ q, 0 < u q) → (F u : ℂ) = H u := by
    intro u hu
    dsimp [H]
    exact_mod_cast hmatch u (fun q => (hu q).le)
  rw [← negativeDerivativeList_finRange_eq_all j (fun u => (F u : ℂ)) v,
    negativeDerivativeList_congr_positive _ H he (List.finRange j) v hv,
    negativeDerivativeList_finRange_eq_all]
  exact truncated_deleted_cumulative_full_derivative M j w χ ρ r hw hwcompact hχ hcut hvanish v

#print axioms exists_deleted_test_with_full_derivative
#print axioms exists_deleted_simplex_flat_orthant_extension
#print axioms exists_truncated_simplex_flat_orthant_extension
end PrimeShifts
