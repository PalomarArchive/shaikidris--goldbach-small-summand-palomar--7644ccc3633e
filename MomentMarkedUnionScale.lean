module
public import MomentMixedBlockBounds
public import MomentUnionBounded
public import MomentUnionScale
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped SchwartzMap ContDiff Topology

/-- The distinct marked coordinates consist of the marker together with the
union of the two deleted-list subsets. -/
theorem marked_shiftValues_eq_insert (a : ℤ) (S T : Finset ℤ) {j k : ℕ}
    (hs : S.card = j) (ht : T.card = k) :
    shiftValues (Fin.append (fun _ : Fin (1+1) => a)
      (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht))) = insert a (S ∪ T) := by
  classical
  ext x
  simp only [shiftValues, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨i,hi⟩
    induction i using Fin.addCases with
    | left q =>
      left
      simpa only [Fin.append_left] using hi.symm
    | right q =>
      right
      have hm : x ∈ shiftValues (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) := by
        simp only [shiftValues, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨q, by simpa only [Fin.append_right] using hi⟩
      simpa only [paired_shiftValues_eq_union S T hs ht] using hm
  · rintro (rfl | hx)
    · exact ⟨Fin.castAdd (j+k) (0 : Fin (1+1)), by simp⟩
    · have hx' : x ∈ shiftValues (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) := by
        simpa only [paired_shiftValues_eq_union S T hs ht] using hx
      simp only [shiftValues, Finset.mem_image, Finset.mem_univ, true_and] at hx'
      obtain ⟨q,hq⟩ := hx'
      exact ⟨Fin.natAdd (1+1) q, by simpa only [Fin.append_right] using hq⟩

/-- A marker outside the two subsets supplies one additional reciprocal
factor in the Fourier scale. -/
theorem marked_pair_scale_norm (a : ℤ) (S T : Finset ℤ) {j k : ℕ}
    (hs : S.card = j) (ht : T.card = k) (haS : a ∉ S) (haT : a ∉ T)
    (L : ℝ) (hL : 0 ≤ L) :
    ‖(L:ℂ)^(-((shiftValues (Fin.append (fun _ : Fin (1+1) => a)
      (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)))).card:ℤ))‖ =
      L⁻¹ * L^(-((S ∪ T).card : ℤ)) := by
  have ha : a ∉ S ∪ T := by simp [haS,haT]
  rw [marked_shiftValues_eq_insert a S T hs ht, Finset.card_insert_of_notMem ha, norm_zpow]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL, Nat.cast_add, Nat.cast_one,
    zpow_neg, zpow_natCast]
  rw [← Nat.cast_one, ← Nat.cast_add, zpow_natCast, pow_succ, mul_inv_rev]

/-- Summing the marked Fourier scales over a fixed-dimensional family
preserves the extra reciprocal factor from the marker. -/
theorem marked_pair_scale_sum_bound (J : Finset ℤ)
    (Q : Finset (Finset ℤ × Finset ℤ)) (a : ℤ) (j k : ℕ)
    (ha : a ∉ J) (hQ : Q ⊆ J.powerset.product J.powerset)
    (hdim : ∀ p ∈ Q, p.1.card = j ∧ p.2.card = k)
    (L : ℝ) (hL : 0 < L) :
    (∑ p ∈ Q, ‖(L:ℂ)^(-((shiftValues (markedPairShift j k a p)).card:ℤ))‖) ≤
      L⁻¹ * ∑ t ∈ Finset.range (j+k+1), ((4 * J.card : ℝ) / L)^t := by
  classical
  have hK : ∀ p ∈ Q, (p.1 ∪ p.2).card ≤ j+k := by
    intro p hp
    obtain ⟨hs,ht⟩ := hdim p hp
    have hh := Finset.card_union_le p.1 p.2
    simpa [hs,ht] using hh
  have he : (∑ p ∈ Q, ‖(L:ℂ)^(-((shiftValues (markedPairShift j k a p)).card:ℤ))‖) =
      L⁻¹ * ∑ p ∈ Q, L^(-((p.1 ∪ p.2).card : ℤ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hs,ht⟩ := hdim p hp
    have ⟨hS,hT⟩ := Finset.mem_product.mp (hQ hp)
    have haS : a ∉ p.1 := fun h => ha (Finset.mem_powerset.mp hS h)
    have haT : a ∉ p.2 := fun h => ha (Finset.mem_powerset.mp hT h)
    simpa only [markedPairShift,dite_eq_left hs,dite_eq_left ht] using
      marked_pair_scale_norm a p.1 p.2 hs ht haS haT L hL.le
  rw [he]
  exact mul_le_mul_of_nonneg_left (subsetPairs_union_scale_sum_bounded J Q (j+k) hQ hK L hL)
    (inv_nonneg.mpr hL.le)

/-- Fixed-dimension off-diagonal mixed-moment blocks have an explicit
aggregate error bound with the marker's extra inverse-L factor. -/
theorem marked_offdiagonal_block_union_bound
    (M j k : ℕ) (w χ G : ℝ → ℝ) (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0) :
    ∃ C : ℝ, ∃ b : ℕ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (J : Finset ℤ) (Q : Finset (Finset ℤ × Finset ℤ)) (a : ℤ)
      (D : ℤ) (N : ℕ) (P : Finset ℕ) (Y B : ℝ) (E : ℕ → ℝ),
      a ∉ J → Q ⊆ J.powerset.product J.powerset →
      (∀ p ∈ Q, p.1.card = j ∧ p.2.card = k ∧ a ∉ p.1 ∧ a ∉ p.2 ∧ p.1 ≠ p.2) →
      1 ≤ D → (D : ℝ) ≤ Real.exp L →
      (∀ p ∈ Q, (∀ t, markedPairShift j k a p t ≠ 0) ∧ (∀ t, |markedPairShift j k a p t| ≤ D)) →
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ ((N^4 : ℕ) : ℝ) → 0 < Y → 0 ≤ B →
      (∀ d ∈ boundedCorrelationTuples ((1+1)+(j+k)) (N^4), |markedPairTest M j k w χ G L d| ≤ B) →
      (∀ q, 0 ≤ E q) → (∀ p ∈ P, p.Prime ∧ N^4 < p) →
      (∀ q ∈ squarefreeCorrelationModuli (N^4), ∀ c < q, c.Coprime q →
        |logPrimeResidue P q c - Y / q.totient| ≤ E q) →
      |∑ p ∈ Q, markedAllPairCorrelation M N w χ G L Y P a p| ≤
        (J.card : ℝ)^(j+k) * (B * (∑ q ∈ squarefreeCorrelationModuli (N^4),
          ((2 ^ ((1+1)+(j+k))) ^ q.primeFactors.card : ℕ) * E q) / Y) +
        (C * (Real.log L)^b / Real.sqrt L) * L⁻¹ *
          ∑ t ∈ Finset.range (j+k+1), ((4 * J.card : ℝ) / L)^t := by
  classical
  obtain ⟨C,b,hC,hblock⟩ := marked_offdiagonal_actual_block
    M j k w χ G ρ r hρ hr hw hwcompact hχ hcut hvanish hG hGc hGs
  refine ⟨C,b,hC,?_⟩
  filter_upwards [hblock, eventually_ge_atTop (1:ℝ)] with L hL hLone
  intro J Q a D N P Y B E ha hQ hdim hD hDexp hshift hN hY hB htest hE hP hAP
  have hLpos : 0 < L := by linarith
  let A : ℝ := B * (∑ q ∈ squarefreeCorrelationModuli (N^4),
    ((2 ^ ((1+1)+(j+k))) ^ q.primeFactors.card : ℕ) * E q) / Y
  let R : ℝ := C * (Real.log L)^b / Real.sqrt L
  have hA : 0 ≤ A := by
    dsimp [A]
    have hs : 0 ≤ ∑ q ∈ squarefreeCorrelationModuli (N^4),
        (((2 ^ ((1+1)+(j+k))) ^ q.primeFactors.card : ℕ) : ℝ) * E q := by
      apply Finset.sum_nonneg
      intro q hq
      exact mul_nonneg (by positivity) (hE q)
    exact div_nonneg (mul_nonneg hB hs) hY.le
  have hR : 0 ≤ R := by
    dsimp [R]
    have hlog : 0 ≤ Real.log L := Real.log_nonneg hLone
    positivity
  have hc : (Q.card : ℝ) ≤ (J.card : ℝ)^(j+k) := by
    have hh := subsetPairs_fixed_dimensions_card_le J Q j k hQ (fun p hp => ⟨(hdim p hp).1,(hdim p hp).2.1⟩)
    exact_mod_cast hh
  have hsum := marked_pair_scale_sum_bound J Q a j k ha hQ
    (fun p hp => ⟨(hdim p hp).1,(hdim p hp).2.1⟩) L hLpos
  have hb := hL Q a D N P Y B E hdim hD hDexp hshift hN hY hB htest hE hP hAP
  have he : (∑ p ∈ Q, (A + C * (Real.log L)^b *
      (‖(L:ℂ)^(-((shiftValues (markedPairShift j k a p)).card:ℤ))‖ / Real.sqrt L))) =
      (Q.card : ℝ) * A + R * ∑ p ∈ Q, ‖(L:ℂ)^(-((shiftValues (markedPairShift j k a p)).card:ℤ))‖ := by
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    dsimp [R]
    ring
  change |∑ p ∈ Q, markedAllPairCorrelation M N w χ G L Y P a p| ≤
    ∑ p ∈ Q, (A + C * (Real.log L)^b * (‖(L:ℂ)^(-((shiftValues (markedPairShift j k a p)).card:ℤ))‖ / Real.sqrt L)) at hb
  rw [he] at hb
  change |∑ p ∈ Q, markedAllPairCorrelation M N w χ G L Y P a p| ≤
    (J.card : ℝ)^(j+k) * A + R * L⁻¹ *
      ∑ t ∈ Finset.range (j+k+1), ((4 * J.card : ℝ) / L)^t
  calc
    _ ≤ (Q.card : ℝ) * A + R * ∑ p ∈ Q, ‖(L:ℂ)^(-((shiftValues (markedPairShift j k a p)).card:ℤ))‖ := hb
    _ ≤ (J.card : ℝ)^(j+k) * A + R * (L⁻¹ *
      ∑ t ∈ Finset.range (j+k+1), ((4 * J.card : ℝ) / L)^t) := by gcongr
    _ = _ := by ring

#print axioms marked_offdiagonal_block_union_bound
#print axioms marked_pair_scale_sum_bound
#print axioms marked_pair_scale_norm
#print axioms marked_shiftValues_eq_insert
end PrimeShifts
