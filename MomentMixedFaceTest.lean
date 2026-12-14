module
public import MomentMixedGivenFace
public import MomentMixedMultiplicity
@[expose] public section
namespace PrimeShifts
open Finset Set Filter MeasureTheory
open scoped ContDiff SchwartzMap Topology

/-- The actual mixed test can be constructed flat at both deleted-list
coordinate faces while retaining its logarithmic evaluation and support. -/
theorem exists_mixed_flat_test_extension (M j k : ℕ)
    (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0) :
    ∃ F : (Fin ((1+1)+(j+k)) → ℝ) → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ t, (∀ i, 0 ≤ t i) → (ρ+ρ)+(ρ+ρ) < ∑ i, t i → F t = 0) ∧
      (∀ (L : ℝ), 0 < L → ∀ d : Fin ((1+1)+(j+k)) → ℕ,
        F (fun i => Real.log (d i) / L) =
          correlationPairTest
            (correlationPairTest (fun d => G (Real.log (d 0) / L)) (fun d => G (Real.log (d 0) / L)))
            (correlationPairTest
              (fun d => truncatedCumulativeSimplexTest M w χ L j d + truncatedCumulativeSimplexTest M w χ L (j+1) (Fin.snoc d 1))
              (fun d => truncatedCumulativeSimplexTest M w χ L k d + truncatedCumulativeSimplexTest M w χ L (k+1) (Fin.snoc d 1))) d) ∧
      (∀ (v : Fin ((1+1)+(j+k)) → ℝ) (i : Fin j), (∀ q, 0 ≤ v q) →
        v (Fin.natAdd (1+1) (Fin.castAdd k i)) = 0 → ∀ t : ℝ, 0 ≤ t → t < r →
        F (fun q => v q + if q = Fin.natAdd (1+1) (Fin.castAdd k i) then t else 0) = F v) ∧
      (∀ (v : Fin ((1+1)+(j+k)) → ℝ) (i : Fin k), (∀ q, 0 ≤ v q) →
        v (Fin.natAdd (1+1) (Fin.natAdd j i)) = 0 → ∀ t : ℝ, 0 ≤ t → t < r →
        F (fun q => v q + if q = Fin.natAdd (1+1) (Fin.natAdd j i) then t else 0) = F v) := by
  obtain ⟨F1,hF1,hF1c,hF1s,hF1m⟩ := marker_singleton_extension G ρ hG hGc hGs
  obtain ⟨F2,hF2,hF2c,hF2s,hF2m,hF2flat⟩ := exists_deleted_simplex_flat_extension M j w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  obtain ⟨F3,hF3,hF3c,hF3s,hF3m,hF3flat⟩ := exists_deleted_simplex_flat_extension M k w χ ρ r hρ hr hw hwcompact hχ hcut hvanish
  obtain ⟨F12,h12,h12c,h12s,h12m⟩ := pair_compact_simplex_extensions F1 F1 ρ ρ hF1 hF1c hF1 hF1c hF1s hF1s
  have hF2s' : ∀ t, (∀ i, 0 ≤ t i) → ρ < ∑ i, t i → F2 t = 0 := fun t ht hs => hF2s t ht hs.le
  have hF3s' : ∀ t, (∀ i, 0 ≤ t i) → ρ < ∑ i, t i → F3 t = 0 := fun t ht hs => hF3s t ht hs.le
  obtain ⟨F23,h23,h23c,h23s,h23m⟩ := pair_compact_simplex_extensions F2 F3 ρ ρ hF2 hF2c hF3 hF3c hF2s' hF3s'
  obtain ⟨F,hF,hFc,hFs,hFm⟩ := pair_compact_simplex_extensions F12 F23 (ρ+ρ) (ρ+ρ) h12 h12c h23 h23c h12s h23s
  refine ⟨F,hF,hFc,hFs,?_,?_,?_⟩
  · intro L hL d
    rw [hFm,h12m,h23m,hF1m,hF1m,hF2m L hL,hF3m L hL]
    rfl
  · intro v i hv hvi t ht htr
    let p : Fin ((1+1)+(j+k)) → ℝ := fun q => v q + if q = Fin.natAdd (1+1) (Fin.castAdd k i) then t else 0
    have hleft : (fun q : Fin (1+1) => p (Fin.castAdd (j+k) q)) =
        (fun q : Fin (1+1) => v (Fin.castAdd (j+k) q)) := by
      funext q
      have hneq : Fin.castAdd (j+k) q ≠ Fin.natAdd (1+1) (Fin.castAdd k i) := by
        intro he; have hh := congrArg Fin.val he
        simp only [Fin.val_castAdd,Fin.val_natAdd] at hh
        have hq := q.isLt
        omega
      simp [p,hneq]
    have hright : (fun q : Fin (j+k) => p (Fin.natAdd (1+1) q)) =
        (fun q => v (Fin.natAdd (1+1) q) + if q = Fin.castAdd k i then t else 0) := by
      funext q
      by_cases hqi : q = Fin.castAdd k i
      · subst q; simp [p]
      · have hneq : Fin.natAdd (1+1) q ≠ Fin.natAdd (1+1) (Fin.castAdd k i) := by
          intro he; exact hqi ((Fin.natAdd_injective (j+k) (1+1)) he)
        simp [p,hqi,hneq]
    change F p = F v
    rw [hFm,hFm,hleft,hright,h23m,h23m]
    congr 1
    exact paired_test_left_flat F2 F3 r hF2flat (fun q => v (Fin.natAdd (1+1) q)) i
      (fun q => hv _) hvi t ht htr.le hr.le
  · intro v i hv hvi t ht htr
    let p : Fin ((1+1)+(j+k)) → ℝ := fun q => v q + if q = Fin.natAdd (1+1) (Fin.natAdd j i) then t else 0
    have hleft : (fun q : Fin (1+1) => p (Fin.castAdd (j+k) q)) =
        (fun q : Fin (1+1) => v (Fin.castAdd (j+k) q)) := by
      funext q
      have hneq : Fin.castAdd (j+k) q ≠ Fin.natAdd (1+1) (Fin.natAdd j i) := by
        intro he; have hh := congrArg Fin.val he
        simp only [Fin.val_castAdd,Fin.val_natAdd] at hh
        have hq := q.isLt
        omega
      simp [p,hneq]
    have hright : (fun q : Fin (j+k) => p (Fin.natAdd (1+1) q)) =
        (fun q => v (Fin.natAdd (1+1) q) + if q = Fin.natAdd j i then t else 0) := by
      funext q
      by_cases hqi : q = Fin.natAdd j i
      · subst q; simp [p]
      · have hneq : Fin.natAdd (1+1) q ≠ Fin.natAdd (1+1) (Fin.natAdd j i) := by
          intro he; exact hqi ((Fin.natAdd_injective (j+k) (1+1)) he)
        simp [p,hqi,hneq]
    change F p = F v
    rw [hFm,hFm,hleft,hright,h23m,h23m]
    congr 1
    exact paired_test_right_flat F2 F3 r hF3flat (fun q => v (Fin.natAdd (1+1) q)) i
      (fun q => hv _) hvi t ht htr.le hr.le

/-- The same smooth mixed test and damped Fourier weight have both face
cancellations and the exact concrete divisor-test evaluation. -/
theorem exists_mixed_common_weight_faces (M j k : ℕ)
    (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0) :
    ∃ (F : EuclideanSpace ℝ (Fin ((1+1)+(j+k))) → ℂ) (W : 𝓢((Fin ((1+1)+(j+k)) → ℝ), ℂ)),
      ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ CorrelationDampedRep F W ∧
      (∀ t : Fin ((1+1)+(j+k)) → ℝ, (∀ i, 0 ≤ t i) → (ρ+ρ)+(ρ+ρ) < ∑ i, t i → F (WithLp.toLp 2 t) = 0) ∧
      (∀ (L : ℝ), 0 < L → ∀ d : Fin ((1+1)+(j+k)) → ℕ,
        F (WithLp.toLp 2 (fun i => Real.log (d i) / L)) =
          ((correlationPairTest
            (correlationPairTest (fun d => G (Real.log (d 0) / L)) (fun d => G (Real.log (d 0) / L)))
            (correlationPairTest
              (fun d => truncatedCumulativeSimplexTest M w χ L j d + truncatedCumulativeSimplexTest M w χ L (j+1) (Fin.snoc d 1))
              (fun d => truncatedCumulativeSimplexTest M w χ L k d + truncatedCumulativeSimplexTest M w χ L (k+1) (Fin.snoc d 1))) d : ℝ) : ℂ)) ∧
      (∀ (v : Fin ((1+1)+(j+k)) → ℝ) (i : Fin j), (∀ q, 0 ≤ v q) →
        v (Fin.natAdd (1+1) (Fin.castAdd k i)) = 0 →
        (∫ y, (coordinateModulation v y * W y) *
          (1 + Complex.I * (y (Fin.natAdd (1+1) (Fin.castAdd k i)) : ℂ))) = 0) ∧
      (∀ (v : Fin ((1+1)+(j+k)) → ℝ) (i : Fin k), (∀ q, 0 ≤ v q) →
        v (Fin.natAdd (1+1) (Fin.natAdd j i)) = 0 →
        (∫ y, (coordinateModulation v y * W y) *
          (1 + Complex.I * (y (Fin.natAdd (1+1) (Fin.natAdd j i)) : ℂ))) = 0) := by
  obtain ⟨F,hF,hFc,hFs,hFm,hleft,hright⟩ :=
    exists_mixed_flat_test_extension M j k w χ G ρ r hρ hr hw hwcompact hχ hcut hvanish hG hGc hGs
  let H : EuclideanSpace ℝ (Fin ((1+1)+(j+k))) → ℝ := fun z => F (WithLp.ofLp z)
  let Z : EuclideanSpace ℝ (Fin ((1+1)+(j+k))) → ℂ := fun z => (H z : ℂ)
  have hH : ContDiff ℝ ∞ H := hF.comp PiLp.contDiff_ofLp
  have hHc : HasCompactSupport H := hFc.comp_homeomorph (PiLp.homeomorph 2 (fun _ : Fin ((1+1)+(j+k)) => ℝ))
  have hZ : ContDiff ℝ ∞ Z := Complex.ofRealCLM.contDiff.comp hH
  have hZc : HasCompactSupport Z := by
    change HasCompactSupport (Complex.ofRealCLM ∘ H)
    exact hHc.comp_left rfl
  obtain ⟨W,hrep⟩ := compact_test_damped_fourier Z hZc hZ
  refine ⟨Z,W,hZ,hZc,hrep,?_,?_,?_,?_⟩
  · intro t ht hs
    change ((F t : ℝ) : ℂ) = 0
    exact_mod_cast hFs t ht hs
  · intro L hL d
    change ((F (fun i => Real.log (d i) / L) : ℝ) : ℂ) = _
    exact_mod_cast hFm L hL d
  · intro v i hv hvi
    apply given_weight_flat_face_zero Z hZ W hrep v (Fin.natAdd (1+1) (Fin.castAdd k i))
    refine ⟨r,hr,?_⟩
    intro t ht htr
    change ((F (fun q => v q + if q = Fin.natAdd (1+1) (Fin.castAdd k i) then t else 0) : ℝ) : ℂ) = ((F v : ℝ) : ℂ)
    exact_mod_cast hleft v i hv hvi t ht htr
  · intro v i hv hvi
    apply given_weight_flat_face_zero Z hZ W hrep v (Fin.natAdd (1+1) (Fin.natAdd j i))
    refine ⟨r,hr,?_⟩
    intro t ht htr
    change ((F (fun q => v q + if q = Fin.natAdd (1+1) (Fin.natAdd j i) then t else 0) : ℝ) : ℂ) = ((F v : ℝ) : ℂ)
    exact_mod_cast hright v i hv hvi t ht htr

theorem mixed_prime_correlation_with_offdiagonal_zero
    (M j k : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0) :
    ∃ W : 𝓢((Fin ((1+1)+(j+k)) → ℝ), ℂ),
      (∀ (a : ℤ) (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = k),
        a ∉ S → a ∉ T → S ≠ T →
        (∫ y, W y * repeatedCoordinateKernel
          (Fin.append (fun _ : Fin (1+1) => a) (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht))) y) = 0) ∧
      ∃ C : ℝ, ∃ b : ℕ, 0 ≤ C ∧
      ∀ᶠ L : ℝ in atTop, ∀ (h : Fin ((1+1)+(j+k)) → ℤ) (D : ℤ) (N : ℕ)
      (P : Finset ℕ) (Y B : ℝ) (E : ℕ → ℝ),
      1 ≤ D → (D : ℝ) ≤ Real.exp L → (∀ i, h i ≠ 0) → (∀ i, |h i| ≤ D) →
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ N → 0 < Y → 0 ≤ B →
      (∀ d ∈ boundedCorrelationTuples ((1+1)+(j+k)) N,
        |correlationPairTest
            (correlationPairTest (fun d => G (Real.log (d 0) / L)) (fun d => G (Real.log (d 0) / L)))
            (correlationPairTest
              (fun d => truncatedCumulativeSimplexTest M w χ L j d + truncatedCumulativeSimplexTest M w χ L (j+1) (Fin.snoc d 1))
              (fun d => truncatedCumulativeSimplexTest M w χ L k d + truncatedCumulativeSimplexTest M w χ L (k+1) (Fin.snoc d 1))) d| ≤ B) →
      (∀ q, 0 ≤ E q) → (∀ p ∈ P, p.Prime ∧ N < p) →
      (∀ q ∈ squarefreeCorrelationModuli N, ∀ a < q, a.Coprime q →
        |logPrimeResidue P q a - Y / q.totient| ≤ E q) →
      let S : ℂ := ∏' p : ℕ, singularPrimeFactor ((1+1)+(j+k)) h p
      let scale : ℂ := (L:ℂ)^(-((shiftValues h).card:ℤ))
      let main : ℂ := (scale*S) * ∫ y, W y * repeatedCoordinateKernel h y
      |divisorCorrelation P (boundedCorrelationTuples ((1+1)+(j+k)) N) h
        (correlationPairTest
            (correlationPairTest (fun d => G (Real.log (d 0) / L)) (fun d => G (Real.log (d 0) / L)))
            (correlationPairTest
              (fun d => truncatedCumulativeSimplexTest M w χ L j d + truncatedCumulativeSimplexTest M w χ L (j+1) (Fin.snoc d 1))
              (fun d => truncatedCumulativeSimplexTest M w χ L k d + truncatedCumulativeSimplexTest M w χ L (k+1) (Fin.snoc d 1)))) / Y - main.re| ≤
        B * (∑ q ∈ squarefreeCorrelationModuli N,
          ((2 ^ ((1+1)+(j+k))) ^ q.primeFactors.card : ℕ) * E q) / Y +
          C * (Real.log L)^b * (‖scale‖ / Real.sqrt L) := by
  obtain ⟨F,W,hF,hFc,hrep,hFs,hFm,hleft,hright⟩ :=
    exists_mixed_common_weight_faces M j k w χ G ρ r hρ hr hw hwcompact hχ hcut hvanish hG hGc hGs
  obtain ⟨C,b,hC,hcorr⟩ := simplex_prime_correlation_given_weight F W hrep ((ρ+ρ)+(ρ+ρ)) hFs
  refine ⟨W,?_,C,b,hC,?_⟩
  · intro a S T hs ht haS haT hne
    exact marked_unequal_subsets_kernel_zero W a S T hs ht haS haT hne hleft hright
  · filter_upwards [hcorr,eventually_gt_atTop (0:ℝ)] with L hcorrL hL
    intro h D N P Y B E hD hDexp hnz hbound hN hY hB hFbound hE hP hAP
    apply hcorrL h D N P _ Y B E hD hDexp hnz hbound hN hY hB
    · intro d
      exact (hFm L hL d).symm
    · exact hFbound
    · exact hE
    · exact hP
    · exact hAP

#print axioms mixed_prime_correlation_with_offdiagonal_zero
#print axioms exists_mixed_common_weight_faces
#print axioms exists_mixed_flat_test_extension
end PrimeShifts
