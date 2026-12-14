module
public import SmallRadiusBoundaryWeight
public import ProgressionHalfRoundingLimit
@[expose] public section
namespace PrimeShifts
open Finset Filter
open scoped Topology

/-- Full-block rounded maximal discrepancy is bounded by real-block
maximal discrepancy and the four weighted boundary terms. -/
theorem rounded_full_max_mangoldt_le_real (θ L : ℝ) (q : ℕ) (hq : 0 < q) :
    maxMangoldtBlockError (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) q ≤
      maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q +
      (4 * Real.log ((max (roundedFullX L + roundedFullY θ L)
        ⌊Real.exp L + Real.exp (θ*L)⌋₊ : ℕ) + 1) + 1) := by
  classical
  let X := Real.exp L
  let Y := Real.exp (θ*L)
  let R : ℝ := roundedFullY θ L
  let C : ℝ := 4 * Real.log ((max (roundedFullX L + roundedFullY θ L)
        ⌊Real.exp L + Real.exp (θ*L)⌋₊ : ℕ) + 1) + 1
  have hφ : (1:ℝ) ≤ q.totient := by
    exact_mod_cast Nat.succ_le_iff.mpr (Nat.totient_pos.mpr hq)
  have hlen : |R - Y| ≤ 1 := by
    have hl := Nat.floor_le (Real.exp_pos (θ*L)).le
    have hu := Nat.lt_floor_add_one (Real.exp (θ*L))
    dsimp [R,Y,roundedFullY]
    rw [abs_le]
    constructor <;> linarith
  have hnorm : |Y/q.totient - R/q.totient| ≤ 1 := by
    rw [← sub_div,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ q.totient),abs_sub_comm]
    exact (div_le_self (abs_nonneg _) hφ).trans hlen
  have hC : 0 ≤ C := by
    dsimp [C]
    have hlog : 0 ≤ Real.log ((max (roundedFullX L + roundedFullY θ L)
        ⌊Real.exp L + Real.exp (θ*L)⌋₊ : ℕ) + 1) := Real.log_nonneg (by
          have hh : (0:ℝ) ≤ (max (roundedFullX L + roundedFullY θ L) ⌊Real.exp L + Real.exp (θ*L)⌋₊ : ℕ) := by positivity
          linarith)
    linarith
  have hmax : 0 ≤ maxMangoldtBlockError X Y q := max_mangoldt_block_error_nonneg X Y q
  change maxMangoldtBlockError (roundedFullX L:ℝ) R q ≤ maxMangoldtBlockError X Y q + C
  unfold maxMangoldtBlockError at hmax ⊢
  apply Finset.sup'_le
  intro a ha
  split_ifs with haq
  · have hm : |mangoldtBlockResidue X Y q a - Y/q.totient| ≤
        (insert 0 (range q)).sup' (by simp) (fun b : ℕ =>
          if b < q ∧ b.Coprime q then |mangoldtBlockResidue X Y q b - Y/q.totient| else 0) := by
      have hh := Finset.le_sup' (f := fun b : ℕ =>
        if b < q ∧ b.Coprime q then |mangoldtBlockResidue X Y q b - Y/q.totient| else 0) ha
      rw [ite_eq_left haq] at hh
      exact hh
    have hboundary := rounded_full_mangoldt_residue_difference θ L q a
    have ht1 := abs_sub_le (mangoldtBlockResidue (roundedFullX L:ℝ) R q a)
      (mangoldtBlockResidue X Y q a) (R/q.totient)
    have ht2 := abs_sub_le (mangoldtBlockResidue X Y q a) (Y/q.totient) (R/q.totient)
    dsimp [X,Y,R,C] at *
    linarith
  · linarith

/-- The full-block boundary cost is charged once for each squarefree
modulus; no residue-class enumeration is omitted. -/
theorem rounded_full_mangoldt_sum_le_real (θ L : ℝ) (N : ℕ) :
    (∑ q ∈ squarefreeCorrelationModuli N,
      maxMangoldtBlockError (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) q) ≤
      (∑ q ∈ squarefreeCorrelationModuli N,
        maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q) +
      (squarefreeCorrelationModuli N).card *
        (4 * Real.log ((max (roundedFullX L + roundedFullY θ L)
          ⌊Real.exp L + Real.exp (θ*L)⌋₊ : ℕ) + 1) + 1) := by
  calc
    _ ≤ ∑ q ∈ squarefreeCorrelationModuli N,
        (maxMangoldtBlockError (Real.exp L) (Real.exp (θ*L)) q +
          (4 * Real.log ((max (roundedFullX L + roundedFullY θ L)
            ⌊Real.exp L + Real.exp (θ*L)⌋₊ : ℕ) + 1) + 1)) := by
      apply Finset.sum_le_sum
      intro q hq
      have hq1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      exact rounded_full_max_mangoldt_le_real θ L q (by omega)
    _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul] <;> ring

#print axioms rounded_full_max_mangoldt_le_real
#print axioms rounded_full_mangoldt_sum_le_real
end PrimeShifts
