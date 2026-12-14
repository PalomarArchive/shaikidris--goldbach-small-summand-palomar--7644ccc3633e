module
public import MomentMixedCombinedCutoff
public import MomentFourthExtension
public import MomentOrthantSliceIteration
@[expose] public section
namespace PrimeShifts
open Finset Set Filter MeasureTheory
open scoped ContDiff SchwartzMap Topology

/-- The deleted-list test has a smooth compact extension with the same
simplex support, including the zero-dimensional and cutoff cases. -/
theorem exists_deleted_simplex_extension (M j : ℕ) (w χ : ℝ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0) :
    ∃ F : (Fin j → ℝ) → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ t, (∀ i, 0 ≤ t i) → ρ ≤ ∑ i, t i → F t = 0) ∧
      ∀ (L : ℝ), 0 < L → ∀ d : Fin j → ℕ,
        F (fun i => Real.log (d i) / L) =
          truncatedCumulativeSimplexTest M w χ L j d +
            truncatedCumulativeSimplexTest M w χ L (j+1) (Fin.snoc d 1) := by
  obtain ⟨F,hF,hFc,hFs,hFm⟩ := exists_truncated_simplex_test_extension M j w χ ρ hρ hw hwcompact hχ hcut
  obtain ⟨G,hG,hGc,hGs,hGm⟩ := exists_truncated_simplex_test_extension M (j+1) w χ ρ hρ hw hwcompact hχ hcut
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
  refine ⟨fun t => F t + G (ins t),hF.add (hG.comp hins),hFc.add hGc',?_,?_⟩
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
  · intro L hL d
    have hcoord : (fun i : Fin (j+1) => Real.log (((Fin.snoc (α := fun _ => ℕ) d 1) i:ℕ):ℝ) / L) =
        ins (fun i => Real.log (d i)/L) := by
      funext i
      refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [ins]
    change F (fun i => Real.log (d i)/L) + G (ins (fun i => Real.log (d i)/L)) = _
    rw [hFm L hL, ← hcoord, hGm L hL]

/-- A one-coordinate smooth marker has the required compact simplex extension. -/
theorem marker_singleton_extension (G : ℝ → ℝ) (ρ : ℝ)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (hGs : ∀ x, ρ ≤ x → G x = 0) :
    ∃ F : (Fin 1 → ℝ) → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ t, (∀ i, 0 ≤ t i) → ρ < ∑ i, t i → F t = 0) ∧
      ∀ t, F t = G (t 0) := by
  let F : (Fin 1 → ℝ) → ℝ := fun t => G (t 0)
  have hF : ContDiff ℝ ∞ F := hG.comp (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0)
  have hFc : HasCompactSupport F := by
    let K : Set (Fin 1 → ℝ) := (fun x : ℝ => fun _ : Fin 1 => x) '' tsupport G
    have hc : Continuous (fun x : ℝ => fun _ : Fin 1 => x) := by
      apply continuous_pi; intro i; exact continuous_id
    have hK : IsCompact K := hGc.image hc
    apply HasCompactSupport.intro hK
    intro t ht
    by_contra hn
    apply ht
    refine ⟨t 0,subset_tsupport G hn,?_⟩
    funext i
    fin_cases i
    rfl
  refine ⟨F,hF,hFc,?_,fun _ => rfl⟩
  intro t ht hs
  apply hGs
  simpa using hs.le

/-- One compact smooth test realizes the two marker factors and two
actual deleted-list factors, with total support below 4ρ. -/
theorem exists_mixed_simplex_test_extension (M j k : ℕ)
    (w χ G : ℝ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0) :
    ∃ F : (Fin ((1+1)+(j+k)) → ℝ) → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ t, (∀ i, 0 ≤ t i) → (ρ+ρ)+(ρ+ρ) < ∑ i, t i → F t = 0) ∧
      ∀ (L : ℝ), 0 < L → ∀ d : Fin ((1+1)+(j+k)) → ℕ,
        F (fun i => Real.log (d i) / L) =
          correlationPairTest
            (correlationPairTest (fun d => G (Real.log (d 0) / L)) (fun d => G (Real.log (d 0) / L)))
            (correlationPairTest
              (fun d => truncatedCumulativeSimplexTest M w χ L j d + truncatedCumulativeSimplexTest M w χ L (j+1) (Fin.snoc d 1))
              (fun d => truncatedCumulativeSimplexTest M w χ L k d + truncatedCumulativeSimplexTest M w χ L (k+1) (Fin.snoc d 1))) d := by
  obtain ⟨F1,hF1,hF1c,hF1s,hF1m⟩ := marker_singleton_extension G ρ hG hGc hGs
  obtain ⟨F2,hF2,hF2c,hF2s,hF2m⟩ := exists_deleted_simplex_extension M j w χ ρ hρ hw hwcompact hχ hcut
  obtain ⟨F3,hF3,hF3c,hF3s,hF3m⟩ := exists_deleted_simplex_extension M k w χ ρ hρ hw hwcompact hχ hcut
  obtain ⟨F12,h12,h12c,h12s,h12m⟩ := pair_compact_simplex_extensions F1 F1 ρ ρ hF1 hF1c hF1 hF1c hF1s hF1s
  have hF2s' : ∀ t, (∀ i, 0 ≤ t i) → ρ < ∑ i, t i → F2 t = 0 := fun t ht hs => hF2s t ht hs.le
  have hF3s' : ∀ t, (∀ i, 0 ≤ t i) → ρ < ∑ i, t i → F3 t = 0 := fun t ht hs => hF3s t ht hs.le
  obtain ⟨F23,h23,h23c,h23s,h23m⟩ := pair_compact_simplex_extensions F2 F3 ρ ρ hF2 hF2c hF3 hF3c hF2s' hF3s'
  obtain ⟨F,hF,hFc,hFs,hFm⟩ := pair_compact_simplex_extensions F12 F23 (ρ+ρ) (ρ+ρ) h12 h12c h23 h23c h12s h23s
  refine ⟨F,hF,hFc,hFs,?_⟩
  intro L hL d
  rw [hFm,h12m,h23m,hF1m,hF1m,hF2m L hL,hF3m L hL]
  rfl

theorem exists_mixed_complex_test_extension (M j k : ℕ)
    (w χ G : ℝ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0) :
    ∃ F : EuclideanSpace ℝ (Fin ((1+1)+(j+k))) → ℂ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀ t : Fin ((1+1)+(j+k)) → ℝ, (∀ i, 0 ≤ t i) → (ρ+ρ)+(ρ+ρ) < ∑ i, t i → F (WithLp.toLp 2 t) = 0) ∧
      ∀ (L : ℝ), 0 < L → ∀ d : Fin ((1+1)+(j+k)) → ℕ,
        F (WithLp.toLp 2 (fun i => Real.log (d i) / L)) =
          ((correlationPairTest
            (correlationPairTest (fun d => G (Real.log (d 0) / L)) (fun d => G (Real.log (d 0) / L)))
            (correlationPairTest
              (fun d => truncatedCumulativeSimplexTest M w χ L j d + truncatedCumulativeSimplexTest M w χ L (j+1) (Fin.snoc d 1))
              (fun d => truncatedCumulativeSimplexTest M w χ L k d + truncatedCumulativeSimplexTest M w χ L (k+1) (Fin.snoc d 1))) d : ℝ) : ℂ) := by
  obtain ⟨F,hF,hFc,hFs,hFm⟩ := exists_mixed_simplex_test_extension M j k w χ G ρ hρ hw hwcompact hχ hcut hG hGc hGs
  let H : EuclideanSpace ℝ (Fin ((1+1)+(j+k))) → ℝ := fun z => F (WithLp.ofLp z)
  let Z : EuclideanSpace ℝ (Fin ((1+1)+(j+k))) → ℂ := fun z => (H z : ℂ)
  have hH : ContDiff ℝ ∞ H := hF.comp PiLp.contDiff_ofLp
  have hHc : HasCompactSupport H := by
    exact hFc.comp_homeomorph (PiLp.homeomorph 2 (fun _ : Fin ((1+1)+(j+k)) => ℝ))
  have hZ : ContDiff ℝ ∞ Z := Complex.ofRealCLM.contDiff.comp hH
  have hZc : HasCompactSupport Z := by
    change HasCompactSupport (Complex.ofRealCLM ∘ H)
    exact hHc.comp_left rfl
  refine ⟨Z,hZ,hZc,?_,?_⟩
  · intro t ht hs
    change ((F t : ℝ) : ℂ) = 0
    exact_mod_cast hFs t ht hs
  · intro L hL d
    change ((F (fun i => Real.log (d i) / L) : ℝ) : ℂ) = _
    exact_mod_cast hFm L hL d

theorem mixed_simplex_prime_correlation_of_progression_errors
    (M j k : ℕ) (w χ G : ℝ → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0) :
    ∃ W : 𝓢((Fin ((1+1)+(j+k)) → ℝ), ℂ), ∃ C : ℝ, ∃ b : ℕ, 0 ≤ C ∧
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
  obtain ⟨F,hF,hFc,hFs,hFm⟩ := exists_mixed_complex_test_extension M j k w χ G ρ hρ hw hwcompact hχ hcut hG hGc hGs
  obtain ⟨W,C,b,hC,hcorr⟩ := simplex_prime_correlation_of_progression_errors F hFc hF ((ρ+ρ)+(ρ+ρ)) hFs
  refine ⟨W,C,b,hC,?_⟩
  filter_upwards [hcorr, eventually_gt_atTop (0:ℝ)] with L hcorrL hL
  intro h D N P Y B E hD hDexp hnz hbound hN hY hB hFbound hE hP hAP
  apply hcorrL h D N P _ Y B E hD hDexp hnz hbound hN hY hB
  · intro d
    exact (hFm L hL d).symm
  · exact hFbound
  · exact hE
  · exact hP
  · exact hAP

#print axioms mixed_simplex_prime_correlation_of_progression_errors
#print axioms exists_mixed_complex_test_extension
#print axioms exists_mixed_simplex_test_extension
#print axioms marker_singleton_extension
#print axioms exists_deleted_simplex_extension
end PrimeShifts
