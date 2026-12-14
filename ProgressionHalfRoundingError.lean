module
public import ProgressionHalfIdentity
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- Rounding the endpoints changes the right-half interval length by at
most one. -/
theorem right_half_length_rounding_error (θ L : ℝ) :
    |(rightHalfLength θ L:ℝ) - Real.exp (θ*L)/2| ≤ 1 := by
  let A : ℝ := Real.exp L + Real.exp (θ*L)/2
  let B : ℝ := Real.exp L + Real.exp (θ*L)
  have hAB : A ≤ B := by dsimp [A,B]; have := Real.exp_pos (θ*L); linarith
  have hf : ⌊A⌋₊ ≤ ⌊B⌋₊ := Nat.floor_le_floor hAB
  have hc : ((⌊B⌋₊ - ⌊A⌋₊:ℕ):ℝ) = (⌊B⌋₊:ℝ) - (⌊A⌋₊:ℝ) := Nat.cast_sub hf
  have hAl := Nat.floor_le (show 0 ≤ A by dsimp [A]; positivity)
  have hAu := Nat.lt_floor_add_one A
  have hBl := Nat.floor_le (show 0 ≤ B by dsimp [B]; positivity)
  have hBu := Nat.lt_floor_add_one B
  change |((⌊B⌋₊ - ⌊A⌋₊:ℕ):ℝ) - Real.exp (θ*L)/2| ≤ 1
  rw [hc, abs_le]
  dsimp [A,B] at hAl hAu hBl hBu
  constructor <;> linarith

/-- For each positive modulus, replacing the real half-length by the
rounded length increases maximal von Mangoldt discrepancy by at most one. -/
theorem rounded_half_max_mangoldt_le_real (θ L : ℝ) (q : ℕ) (hq : 0 < q) :
    maxMangoldtBlockError (rightHalfStart θ L) (rightHalfLength θ L) q ≤
      maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q + 1 := by
  classical
  have hφ : (1:ℝ) ≤ q.totient := by
    exact_mod_cast Nat.succ_le_iff.mpr (Nat.totient_pos.mpr hq)
  have hlen := right_half_length_rounding_error θ L
  have hnorm : |(rightHalfLength θ L:ℝ) / q.totient - (Real.exp (θ*L)/2) / q.totient| ≤ 1 := by
    rw [← sub_div, abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ q.totient)]
    exact (div_le_self (abs_nonneg _) hφ).trans hlen
  have hmax : 0 ≤ maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q := by
    unfold maxMangoldtBlockError
    have hh := Finset.le_sup' (f := fun a : ℕ =>
      if a < q ∧ a.Coprime q then
        |mangoldtBlockResidue (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q a -
          (Real.exp (θ*L)/2)/q.totient| else 0) (Finset.mem_insert_self 0 (range q))
    split_ifs at hh
    · exact (abs_nonneg _).trans hh
    · exact hh
  unfold maxMangoldtBlockError at hmax ⊢
  apply Finset.sup'_le
  intro a ha
  split_ifs with haq
  · have hm : |mangoldtBlockResidue (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q a -
        (Real.exp (θ*L)/2)/q.totient| ≤
        (insert 0 (range q)).sup' (by simp) (fun b : ℕ =>
          if b < q ∧ b.Coprime q then |mangoldtBlockResidue (Real.exp L + Real.exp (θ*L)/2)
            (Real.exp (θ*L)/2) q b - (Real.exp (θ*L)/2)/q.totient| else 0) := by
      have hh := Finset.le_sup' (f := fun b : ℕ =>
        if b < q ∧ b.Coprime q then |mangoldtBlockResidue (Real.exp L + Real.exp (θ*L)/2)
          (Real.exp (θ*L)/2) q b - (Real.exp (θ*L)/2)/q.totient| else 0) ha
      rw [ite_eq_left haq] at hh
      exact hh
    rw [right_half_rounded_mangoldt_eq]
    have ht := abs_sub_le (mangoldtBlockResidue (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q a)
      ((Real.exp (θ*L)/2)/q.totient) ((rightHalfLength θ L:ℝ)/q.totient)
    rw [abs_sub_comm] at hnorm
    linarith
  · linarith

/-- The total cost of changing the normalization length is at most the
number of squarefree moduli. -/
theorem rounded_half_mangoldt_sum_le_real (θ L : ℝ) (N : ℕ) :
    (∑ q ∈ squarefreeCorrelationModuli N,
      maxMangoldtBlockError (rightHalfStart θ L) (rightHalfLength θ L) q) ≤
      (∑ q ∈ squarefreeCorrelationModuli N,
        maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q) +
      (squarefreeCorrelationModuli N).card := by
  calc
    _ ≤ ∑ q ∈ squarefreeCorrelationModuli N,
        (maxMangoldtBlockError (Real.exp L + Real.exp (θ*L)/2) (Real.exp (θ*L)/2) q + 1) := by
      apply Finset.sum_le_sum
      intro q hq
      have hq1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      exact rounded_half_max_mangoldt_le_real θ L q (by omega)
    _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]

#print axioms rounded_half_mangoldt_sum_le_real
#print axioms right_half_length_rounding_error
#print axioms rounded_half_max_mangoldt_le_real
end PrimeShifts
