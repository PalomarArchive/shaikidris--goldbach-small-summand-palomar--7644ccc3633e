module
public import MomentBlockLite
public import MomentSingletonResidual
@[expose] public section
namespace PrimeShifts
open Finset MeasureTheory
open scoped SchwartzMap

/-- A finite family of singleton or pair blocks admits lists of their factors. -/
theorem small_blocks_decompose {m : ℕ} (i : Fin m)
    (T : Finset ℤ) (B : ℤ → Finset (Fin m))
    (hshape : ∀ a ∈ T, (∃ q, B a = {q}) ∨ (∃ q r, q ≠ r ∧ B a = {q,r}))
    (havoid : ∀ a ∈ T, i ∉ B a) :
    ∃ (as : List (Fin m)) (ps : List (Fin m × Fin m)),
      (∀ q ∈ as, i ≠ q) ∧ (∀ p ∈ ps, i ≠ p.1 ∧ i ≠ p.2) ∧
      ∀ y : Fin m → ℝ,
        (∏ a ∈ T, lightMomentBlockKernel (B a) y) =
          (as.map fun q => 1 + Complex.I * (y q : ℂ)).prod *
          (ps.map fun p => pairFrequency p.1 p.2 y).prod := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨[],[],by simp,by simp,?_⟩
    intro y
    simp
  | @insert a T ha ih =>
    have hs : ∀ b ∈ T, (∃ q, B b = {q}) ∨ (∃ q r, q ≠ r ∧ B b = {q,r}) := by
      intro b hb
      exact hshape b (mem_insert_of_mem hb)
    have hv : ∀ b ∈ T, i ∉ B b := by
      intro b hb
      exact havoid b (mem_insert_of_mem hb)
    obtain ⟨as,ps,has,hps,hprod⟩ := ih hs hv
    have haShape := hshape a (mem_insert_self a T)
    have haAvoid := havoid a (mem_insert_self a T)
    rcases haShape with ⟨q,hq⟩ | ⟨q,r,hqr,hq⟩
    · have hiq : i ≠ q := by simpa [hq] using haAvoid
      refine ⟨q::as,ps,?_,hps,?_⟩
      · intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hiq
        · exact has z hz
      · intro y
        rw [Finset.prod_insert ha, hprod, hq, lightMomentBlockKernel_singleton]
        simp only [List.map_cons, List.prod_cons]
        ring
    · have hav : i ≠ q ∧ i ≠ r := by simpa [hq] using haAvoid
      obtain ⟨hiq,hir⟩ := hav
      refine ⟨as,(q,r)::ps,has,?_,?_⟩
      · intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact ⟨hiq,hir⟩
        · exact hps z hz
      · intro y
        rw [Finset.prod_insert ha, hprod, hq, lightMomentBlockKernel_pair q r hqr]
        simp only [List.map_cons, List.prod_cons, pairFrequency]
        ring

/-- The actual repeated-coordinate kernel decomposes whenever every shift has
at most two coordinates and the chosen coordinate is alone at its shift. -/
theorem repeated_kernel_small_block_decomposition {m : ℕ} (h : Fin m → ℤ) (i : Fin m)
    (hunique : ∀ q, h q = h i → q = i)
    (hcard : ∀ a, (coordinateShiftBlock h a).card ≤ 2) :
    ∃ (as : List (Fin m)) (ps : List (Fin m × Fin m)),
      (∀ q ∈ as, i ≠ q) ∧ (∀ p ∈ ps, i ≠ p.1 ∧ i ≠ p.2) ∧
      ∀ y : Fin m → ℝ, repeatedCoordinateKernel h y =
        (1 + Complex.I * (y i : ℂ)) *
        (as.map fun q => 1 + Complex.I * (y q : ℂ)).prod *
        (ps.map fun p => pairFrequency p.1 p.2 y).prod := by
  classical
  let T := (shiftValues h).erase (h i)
  have hmem : h i ∈ shiftValues h := by simp [shiftValues]
  have hsingleton : coordinateShiftBlock h (h i) = {i} := by
    ext q
    simp only [coordinateShiftBlock, mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨hunique q, fun hq => by subst q; rfl⟩
  have hs : ∀ a ∈ T, (∃ q, coordinateShiftBlock h a = {q}) ∨
      (∃ q r, q ≠ r ∧ coordinateShiftBlock h a = {q,r}) := by
    intro a ha
    have ha' : a ∈ shiftValues h := (mem_erase.mp ha).2
    have hp : 0 < (coordinateShiftBlock h a).card := by
      obtain ⟨q,_,hq⟩ := mem_image.mp ha'
      apply Finset.card_pos.mpr
      exact ⟨q, by simp [coordinateShiftBlock,hq]⟩
    have hc := hcard a
    have hor : (coordinateShiftBlock h a).card = 1 ∨
        (coordinateShiftBlock h a).card = 2 := by omega
    rcases hor with h1 | h2
    · exact Or.inl (Finset.card_eq_one.mp h1)
    · exact Or.inr (Finset.card_eq_two.mp h2)
  have hav : ∀ a ∈ T, i ∉ coordinateShiftBlock h a := by
    intro a ha
    have hne : a ≠ h i := (mem_erase.mp ha).1
    simp only [coordinateShiftBlock, mem_filter, mem_univ, true_and]
    exact Ne.symm hne
  obtain ⟨as,ps,ha,hp,hprod⟩ := small_blocks_decompose i T (coordinateShiftBlock h) hs hav
  refine ⟨as,ps,ha,hp,?_⟩
  intro y
  rw [light_repeatedCoordinateKernel_grouped, ← Finset.mul_prod_erase _ _ hmem]
  rw [hsingleton, lightMomentBlockKernel_singleton, hprod]
  ring

/-- Under the actual multiplicity and singleton conditions, the complete
repeated-coordinate Fourier coefficient vanishes. -/
theorem repeated_kernel_singleton_zero {m : ℕ}
    (W : 𝓢((Fin m → ℝ), ℂ)) (h : Fin m → ℤ) (i : Fin m)
    (hunique : ∀ q, h q = h i → q = i)
    (hcard : ∀ a, (coordinateShiftBlock h a).card ≤ 2)
    (hzero : ∀ v : Fin m → ℝ, (∀ q, 0 ≤ v q) → v i = 0 →
      (∫ y, (coordinateModulation v y * W y) * (1 + Complex.I * (y i : ℂ))) = 0) :
    (∫ y, W y * repeatedCoordinateKernel h y) = 0 := by
  obtain ⟨as,ps,ha,hp,hfactor⟩ := repeated_kernel_small_block_decomposition h i hunique hcard
  have hz := singleton_face_block_lists W i as ha ps hp hzero (fun _ => 0)
    (by intro q; simp) (by simp)
  have he : (∫ y, (coordinateModulation (fun _ => 0) y * W y) * (1 + Complex.I * (y i : ℂ)) *
      (as.map fun a => 1 + Complex.I * (y a : ℂ)).prod *
      (ps.map fun p => pairFrequency p.1 p.2 y).prod) =
      (∫ y, W y * repeatedCoordinateKernel h y) := by
    apply integral_congr_ae
    filter_upwards with y
    rw [hfactor]
    simp only [coordinateModulation, mul_zero, Finset.sum_const_zero, neg_zero, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, one_mul]
    ring
  rwa [he] at hz

#print axioms repeated_kernel_singleton_zero

#print axioms repeated_kernel_small_block_decomposition

#print axioms small_blocks_decompose
end PrimeShifts
