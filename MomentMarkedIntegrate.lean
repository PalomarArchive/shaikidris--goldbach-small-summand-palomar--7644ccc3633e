module
public import MomentMixedDiagonalDensity
public import MomentBochnerTonelli
@[expose] public section
namespace PrimeShifts
open MeasureTheory Set Finset Filter
open scoped Topology ContDiff SchwartzMap

/-- The remaining paired translations preserve the marker coordinates and
reduce the deleted-list product to a square. -/
theorem marked_tail_translations {j : ℕ} (G : ℝ → ℝ)
    (f : (Fin j → ℝ) → ℝ) (g : (Fin (j+1) → ℝ) → ℝ)
    (is : List (Fin j)) (v : Fin ((1+1)+(j+j)) → ℝ)
    (hv : ∀ q : Fin j, v (Fin.natAdd (1+1) (Fin.castAdd j q)) = v (Fin.natAdd (1+1) (Fin.natAdd j q))) :
    pairTranslationChain (markedDeletedDensity G f g)
      (is.map fun i => (Fin.natAdd (1+1) (Fin.castAdd j i), Fin.natAdd (1+1) (Fin.natAdd j i))) v =
      ((-deriv G (v (Fin.castAdd (j+j) (0 : Fin (1+1)))) *
        -deriv G (v (Fin.castAdd (j+j) (1 : Fin (1+1)))) : ℝ) : ℂ) *
      coordinateTranslationChain (fun u : Fin j → ℝ =>
        ((f u + ∫ x in Set.Ici (0:ℝ), g (Fin.snoc u x) : ℝ) : ℂ)^2) is
          (fun q => v (Fin.natAdd (1+1) (Fin.castAdd j q))) := by
  induction is generalizing v with
  | nil =>
    simp only [List.map_nil, pairTranslationChain, coordinateTranslationChain, markedDeletedDensity, sq]
    have he : (fun q : Fin j => v (Fin.natAdd (1+1) (Fin.natAdd j q))) =
        (fun q : Fin j => v (Fin.natAdd (1+1) (Fin.castAdd j q))) := funext (fun q => (hv q).symm)
    rw [he]
    push_cast
    ring
  | cons i is ih =>
    simp only [List.map_cons, pairTranslationChain, coordinateTranslationChain]
    let z : ℝ → Fin ((1+1)+(j+j)) → ℝ := fun x q => v q +
      (if q = Fin.natAdd (1+1) (Fin.castAdd j i) then x else 0) +
      (if q = Fin.natAdd (1+1) (Fin.natAdd j i) then x else 0)
    have hl (x : ℝ) (q : Fin j) : z x (Fin.natAdd (1+1) (Fin.castAdd j q)) =
        v (Fin.natAdd (1+1) (Fin.castAdd j q)) + if q = i then x else 0 := by
      have hne : Fin.natAdd (1+1) (Fin.castAdd j q) ≠ Fin.natAdd (1+1) (Fin.natAdd j i) := by
        intro he; have h := congrArg Fin.val he
        simp only [Fin.val_natAdd,Fin.val_castAdd] at h
        have hq := q.isLt
        omega
      simp only [z, hne, ite_false, add_zero, Fin.natAdd_inj, Fin.castAdd_inj]
    have hr (x : ℝ) (q : Fin j) : z x (Fin.natAdd (1+1) (Fin.natAdd j q)) =
        v (Fin.natAdd (1+1) (Fin.natAdd j q)) + if q = i then x else 0 := by
      have hne : Fin.natAdd (1+1) (Fin.natAdd j q) ≠ Fin.natAdd (1+1) (Fin.castAdd j i) := by
        intro he; have h := congrArg Fin.val he
        simp only [Fin.val_natAdd,Fin.val_castAdd] at h
        have hi := i.isLt
        omega
      simp only [z, hne, ite_false, add_zero, Fin.natAdd_inj]
    have hm (x : ℝ) (q : Fin (1+1)) : z x (Fin.castAdd (j+j) q) = v (Fin.castAdd (j+j) q) := by
      have hne1 : Fin.castAdd (j+j) q ≠ Fin.natAdd (1+1) (Fin.castAdd j i) := by
        intro he; have h := congrArg Fin.val he
        simp only [Fin.val_castAdd,Fin.val_natAdd] at h
        have hq := q.isLt
        omega
      have hne2 : Fin.castAdd (j+j) q ≠ Fin.natAdd (1+1) (Fin.natAdd j i) := by
        intro he; have h := congrArg Fin.val he
        simp only [Fin.val_castAdd,Fin.val_natAdd] at h
        have hq := q.isLt
        omega
      simp only [z, if_neg hne1, if_neg hne2, add_zero]
    have hz (x : ℝ) : ∀ q : Fin j, z x (Fin.natAdd (1+1) (Fin.castAdd j q)) = z x (Fin.natAdd (1+1) (Fin.natAdd j q)) := by
      intro q
      rw [hl,hr,hv q]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    have hh := ih (z x) (hz x)
    simpa only [hl, hm] using hh

/-- The full marked translation chain factors into the marker energy and the
positive-orthant square norm of the deleted-test density. -/
theorem marked_translations_square {j : ℕ} (G : ℝ → ℝ)
    (f : (Fin j → ℝ) → ℝ) (g : (Fin (j+1) → ℝ) → ℝ)
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    pairTranslationChain (markedDeletedDensity G f g) (markedDiagonalPairList j) (fun _ => 0) =
      (((∫ x : ℝ in Set.Ioi (0:ℝ), (deriv G x)^2) *
        (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
          (f u + ∫ x in Set.Ici (0:ℝ), g (Fin.snoc u x))^2) : ℝ) : ℂ) := by
  let D : (Fin j → ℝ) → ℝ := fun u => f u + ∫ x in Set.Ici (0:ℝ), g (Fin.snoc u x)
  obtain ⟨hm,hmc⟩ := positive_snoc_marginal_continuous_compact g hg hgc
  have hD : Continuous D := hf.add hm
  have hDc : HasCompactSupport D := hfc.add hmc
  have hs := coordinateTranslationChain_square_orthant D hD hDc
  let z : ℝ → Fin ((1+1)+(j+j)) → ℝ := fun x q =>
    (0:ℝ) + (if q = Fin.castAdd (j+j) (0 : Fin (1+1)) then x else 0) +
      (if q = Fin.castAdd (j+j) (1 : Fin (1+1)) then x else 0)
  have hz (x : ℝ) : ∀ q : Fin j, z x (Fin.natAdd (1+1) (Fin.castAdd j q)) =
      z x (Fin.natAdd (1+1) (Fin.natAdd j q)) := by
    intro q
    have hleft0 : Fin.natAdd (1+1) (Fin.castAdd j q) ≠ Fin.castAdd (j+j) (0 : Fin (1+1)) := by
      intro he; have hh := congrArg Fin.val he; simp only [Fin.val_natAdd,Fin.val_castAdd] at hh; omega
    have hleft1 : Fin.natAdd (1+1) (Fin.castAdd j q) ≠ Fin.castAdd (j+j) (1 : Fin (1+1)) := by
      intro he; have hh := congrArg Fin.val he; simp only [Fin.val_natAdd,Fin.val_castAdd] at hh; omega
    have hright0 : Fin.natAdd (1+1) (Fin.natAdd j q) ≠ Fin.castAdd (j+j) (0 : Fin (1+1)) := by
      intro he; have hh := congrArg Fin.val he; simp only [Fin.val_natAdd,Fin.val_castAdd] at hh; omega
    have hright1 : Fin.natAdd (1+1) (Fin.natAdd j q) ≠ Fin.castAdd (j+j) (1 : Fin (1+1)) := by
      intro he; have hh := congrArg Fin.val he; simp only [Fin.val_natAdd,Fin.val_castAdd] at hh; omega
    simp only [z, if_neg hleft0, if_neg hleft1, if_neg hright0, if_neg hright1, add_zero]
  have hleft (x : ℝ) (q : Fin j) : z x (Fin.natAdd (1+1) (Fin.castAdd j q)) = 0 := by
    have h0 : Fin.natAdd (1+1) (Fin.castAdd j q) ≠ Fin.castAdd (j+j) (0 : Fin (1+1)) := by
      intro he; have hh := congrArg Fin.val he; simp only [Fin.val_natAdd,Fin.val_castAdd] at hh; omega
    have h1 : Fin.natAdd (1+1) (Fin.castAdd j q) ≠ Fin.castAdd (j+j) (1 : Fin (1+1)) := by
      intro he; have hh := congrArg Fin.val he; simp only [Fin.val_natAdd,Fin.val_castAdd] at hh; omega
    simp only [z, if_neg h0, if_neg h1, add_zero]
  simp only [markedDiagonalPairList,pairTranslationChain]
  change (∫ x : ℝ in Set.Ioi 0, pairTranslationChain (markedDeletedDensity G f g)
      ((Finset.univ : Finset (Fin j)).toList.map fun i =>
        (Fin.natAdd (1+1) (Fin.castAdd j i), Fin.natAdd (1+1) (Fin.natAdd j i))) (z x)) = _
  have he (x : ℝ) : pairTranslationChain (markedDeletedDensity G f g)
      ((Finset.univ : Finset (Fin j)).toList.map fun i =>
        (Fin.natAdd (1+1) (Fin.castAdd j i), Fin.natAdd (1+1) (Fin.natAdd j i))) (z x) =
      (((deriv G x)^2 : ℝ) : ℂ) * ((∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)), (D u)^2 : ℝ) : ℂ) := by
    rw [marked_tail_translations G f g _ (z x) (hz x)]
    have hzero : (fun q : Fin j => z x (Fin.natAdd (1+1) (Fin.castAdd j q))) = fun _ => 0 := by
      funext q
      exact hleft x q
    rw [hzero,hs]
    simp [z, sq]
  simp_rw [he]
  rw [integral_mul_const, integral_complex_ofReal]
  push_cast
  rfl

/-- One common Fourier weight gives the divisor match, off-diagonal
cancellation, and the explicit diagonal square integral. -/
theorem mixed_actual_weight_diagonal_square (M j : ℕ)
    (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0) :
    ∃ (F : EuclideanSpace ℝ (Fin ((1+1)+(j+j))) → ℂ)
      (W : 𝓢((Fin ((1+1)+(j+j)) → ℝ), ℂ)),
      ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ CorrelationDampedRep F W ∧
      (∀ t : Fin ((1+1)+(j+j)) → ℝ, (∀ i, 0 ≤ t i) → (ρ+ρ)+(ρ+ρ) < ∑ i, t i → F (WithLp.toLp 2 t) = 0) ∧
      (∀ (L : ℝ), 0 < L → ∀ d : Fin ((1+1)+(j+j)) → ℕ,
        F (WithLp.toLp 2 (fun i => Real.log (d i) / L)) =
          ((correlationPairTest
            (correlationPairTest (fun d => G (Real.log (d 0) / L)) (fun d => G (Real.log (d 0) / L)))
            (correlationPairTest
              (fun d => truncatedCumulativeSimplexTest M w χ L j d + truncatedCumulativeSimplexTest M w χ L (j+1) (Fin.snoc d 1))
              (fun d => truncatedCumulativeSimplexTest M w χ L j d + truncatedCumulativeSimplexTest M w χ L (j+1) (Fin.snoc d 1))) d : ℝ) : ℂ)) ∧
      (∀ (a : ℤ) (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = j),
        a ∉ S → a ∉ T → S ≠ T →
        (∫ y, W y * repeatedCoordinateKernel
          (Fin.append (fun _ : Fin (1+1) => a) (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht))) y) = 0) ∧
      (∀ (a : ℤ) (f : Fin j → ℤ), Function.Injective f → (∀ i, f i ≠ a) →
        (∫ y, W y * repeatedCoordinateKernel (Fin.append (fun _ : Fin (1+1) => a) (Fin.append f f)) y) =
          (((∫ x : ℝ in Set.Ioi (0:ℝ), (deriv G x)^2) *
            (∫ u : Fin j → ℝ in Set.univ.pi (fun _ => Set.Ioi (0:ℝ)),
              (lightTruncatedSimplexIntegrand M j w χ u +
                ∫ x in Set.Ici (0:ℝ), lightTruncatedSimplexIntegrand M (j+1) w χ (Fin.snoc u x))^2) : ℝ) : ℂ)) := by
  obtain ⟨F,W,hF,hFc,hrep,hFs,hmatch,hoff,hdiag⟩ :=
    mixed_actual_weight_diagonal_density M j w χ G ρ r hρ hr hw hwcompact hχ hcut hvanish hG hGc hGs
  obtain ⟨hf,hfc,_,_⟩ := lightTruncatedSimplex_properties M j w χ ρ r hw hwcompact hχ hcut hvanish
  obtain ⟨hg,hgc,_,_⟩ := lightTruncatedSimplex_properties M (j+1) w χ ρ r hw hwcompact hχ hcut hvanish
  refine ⟨F,W,hF,hFc,hrep,hFs,hmatch,hoff,?_⟩
  intro a f hinj ha
  rw [hdiag a f hinj ha]
  exact marked_translations_square G _ _ hf.continuous hfc hg.continuous hgc

#print axioms mixed_actual_weight_diagonal_square
#print axioms marked_translations_square
#print axioms marked_tail_translations
end PrimeShifts
