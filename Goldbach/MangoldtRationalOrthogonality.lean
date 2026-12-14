module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section

/-! # Character coefficients of a bounded weight on reduced residues -/

namespace Goldbach

open Finset
open scoped Classical

/-- Canonical representatives of the reduced residue classes. -/
def phaseReducedResidues (q : ℕ) : Finset ℕ :=
  (range q).filter fun a => a.Coprime q

theorem phaseReducedResidues_card (q : ℕ) :
    (phaseReducedResidues q).card = q.totient := by
  rw [Nat.totient_eq_card_coprime]
  unfold phaseReducedResidues
  congr 1
  ext a
  simp only [mem_filter, Nat.coprime_comm (m := a)]

/-- The unnormalized coefficient against the conjugate character. -/
noncomputable def residuePhaseCoeff {q : ℕ} (f : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ a ∈ phaseReducedResidues q, f a * star (χ (a : ZMod q))

theorem phaseChar_conj {q : ℕ} (χ : DirichletCharacter ℂ q) (a : ZMod q)
    (ha : IsUnit a) : star (χ a) = χ a⁻¹ := by
  rw [MulChar.star_apply', MulChar.inv_apply]
  rw [← ha.unit_spec, Ring.inverse_unit, ZMod.inv_coe_unit]

/-- Finite Parseval on the reduced residue system. -/
theorem residuePhaseCoeff_parseval {q : ℕ} [NeZero q] (f : ℕ → ℂ) :
    ∑ χ : DirichletCharacter ℂ q, ‖residuePhaseCoeff f χ‖ ^ 2 =
      (q.totient : ℝ) * ∑ a ∈ phaseReducedResidues q, ‖f a‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', ← Complex.star_def, residuePhaseCoeff, star_sum,
    star_mul, star_star, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  let s := phaseReducedResidues q
  have ha' : a < q ∧ a.Coprime q := by simpa [s,phaseReducedResidues] using ha
  have hCollapse (b : ℕ) (hb : b ∈ s) :
      (∑ χ : DirichletCharacter ℂ q,
          (f a * star (χ (a : ZMod q))) * (χ (b : ZMod q) * star (f b))) =
        if a = b then (q.totient : ℂ) * (f a * star (f a)) else 0 := by
    have hb' : b < q := (mem_range.mp (mem_filter.mp hb).1)
    have hu := (ZMod.isUnit_iff_coprime a q).mpr ha'.2
    have hCast : ((a : ZMod q) = (b : ZMod q)) ↔ a = b := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha'.1, Nat.mod_eq_of_lt hb']
    simp_rw [phaseChar_conj _ _ hu, show ∀ z w : ℂ,
      (f a * z) * (w * star (f b)) = (f a * star (f b)) * (z*w) from fun _ _ => by ring]
    rw [← mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
    by_cases hab : a = b
    · subst b
      simpa using (mul_comm (f a * star (f a)) (q.totient : ℂ))
    · rw [ite_eq_right (fun h => hab (hCast.mp h)), ite_eq_right hab, mul_zero]
  rw [sum_congr rfl hCollapse, sum_eq_single a]
  · simp
  · intro b _ hab
    simp [Ne.symm hab]
  · exact fun h => (h ha).elim

/-- The sum of coefficient norms has only a square-root loss after dividing by the totient. -/
theorem residuePhaseCoeff_norm_sum_le {q : ℕ} [NeZero q] (f : ℕ → ℂ)
    (hf : ∀ a, ‖f a‖ ≤ 1) :
    ∑ χ : DirichletCharacter ℂ q, ‖residuePhaseCoeff f χ‖ ≤
      (q.totient : ℝ) * Real.sqrt q.totient := by
  have hs : (∑ a ∈ phaseReducedResidues q, ‖f a‖ ^ 2) ≤ (q.totient : ℝ) := by
    calc
      _ ≤ ∑ a ∈ phaseReducedResidues q, (1:ℝ) := by
        exact sum_le_sum fun a _ => by nlinarith only [hf a, norm_nonneg (f a)]
      _ = _ := by simp [phaseReducedResidues_card]
  calc
    _ = ∑ χ : DirichletCharacter ℂ q, ‖residuePhaseCoeff f χ‖ * 1 := by simp
    _ ≤ Real.sqrt (∑ χ : DirichletCharacter ℂ q, ‖residuePhaseCoeff f χ‖ ^ 2) *
        Real.sqrt (∑ _χ : DirichletCharacter ℂ q, (1:ℝ)^2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt ((q.totient : ℝ)^2) * Real.sqrt (q.totient : ℝ) := by
      rw [residuePhaseCoeff_parseval, one_pow, sum_const, card_univ, nsmul_eq_mul,
        mul_one, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      gcongr
      simpa [pow_two] using mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg q.totient)
    _ = _ := by rw [Real.sqrt_sq (Nat.cast_nonneg q.totient)]

end Goldbach
