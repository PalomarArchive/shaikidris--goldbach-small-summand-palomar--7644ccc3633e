module
public import SmallRadiusRoundingDifference
public import ProgressionPrimePowers
@[expose] public section
namespace PrimeShifts
open Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt

/-- A nonnegative weighted sum changes by at most four times the maximum
boundary weight when the symmetric difference has at most four elements. -/
theorem sum_difference_of_four_boundary {α : Type*} [DecidableEq α]
    (A B : Finset α) (f : α → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hcard : ((A \ B) ∪ (B \ A)).card ≤ 4)
    (hnonneg : ∀ x ∈ A ∪ B, 0 ≤ f x)
    (hbound : ∀ x ∈ (A \ B) ∪ (B \ A), f x ≤ C) :
    |(∑ x ∈ A, f x) - (∑ x ∈ B, f x)| ≤ 4*C := by
  have hcardA : (A \ B).card ≤ 4 := (Finset.card_le_card Finset.subset_union_left).trans hcard
  have hcardB : (B \ A).card ≤ 4 := (Finset.card_le_card Finset.subset_union_right).trans hcard
  have hnA : 0 ≤ ∑ x ∈ A \ B, f x := by
    apply Finset.sum_nonneg
    intro x hx
    exact hnonneg x (Finset.mem_union_left B (Finset.mem_sdiff.mp hx).1)
  have hnB : 0 ≤ ∑ x ∈ B \ A, f x := by
    apply Finset.sum_nonneg
    intro x hx
    exact hnonneg x (Finset.mem_union_right A (Finset.mem_sdiff.mp hx).1)
  have hbA : (∑ x ∈ A \ B, f x) ≤ 4*C := by
    calc
      _ ≤ ∑ _x ∈ A \ B, C := by
        apply Finset.sum_le_sum
        intro x hx
        exact hbound x (Finset.mem_union_left _ hx)
      _ = ((A \ B).card:ℝ)*C := by simp
      _ ≤ 4*C := mul_le_mul_of_nonneg_right (by exact_mod_cast hcardA) hC
  have hbB : (∑ x ∈ B \ A, f x) ≤ 4*C := by
    calc
      _ ≤ ∑ _x ∈ B \ A, C := by
        apply Finset.sum_le_sum
        intro x hx
        exact hbound x (Finset.mem_union_right _ hx)
      _ = ((B \ A).card:ℝ)*C := by simp
      _ ≤ 4*C := mul_le_mul_of_nonneg_right (by exact_mod_cast hcardB) hC
  have hsplitA : (∑ x ∈ A \ B, f x) + (∑ x ∈ A ∩ B, f x) = ∑ x ∈ A, f x := by
    simpa [Finset.sdiff_inter_self] using (Finset.sum_sdiff (Finset.inter_subset_left : A ∩ B ⊆ A))
  have hsplitB : (∑ x ∈ B \ A, f x) + (∑ x ∈ A ∩ B, f x) = ∑ x ∈ B, f x := by
    simpa [Finset.sdiff_inter_self, Finset.inter_comm] using (Finset.sum_sdiff (Finset.inter_subset_left : B ∩ A ⊆ B))
  rw [abs_le]
  constructor <;> linarith

/-- All integer sources in the rounded and real full blocks differ at
no more than four boundary positions. -/
theorem rounded_full_integer_difference_bound (θ L : ℝ) :
    (((Ioc (roundedFullX L) (roundedFullX L + roundedFullY θ L)) \ (Ioc ⌊Real.exp L⌋₊ ⌊Real.exp L + Real.exp (θ*L)⌋₊)) ∪
      ((Ioc ⌊Real.exp L⌋₊ ⌊Real.exp L + Real.exp (θ*L)⌋₊) \ (Ioc (roundedFullX L) (roundedFullX L + roundedFullY θ L)))).card ≤ 4 := by
  let X := Real.exp L
  let Y := Real.exp (θ*L)
  have hx : 0 ≤ X := (Real.exp_pos _).le
  have hy : 0 ≤ Y := (Real.exp_pos _).le
  have hfX := Nat.floor_le hx
  have hcX := Nat.le_ceil X
  have hcX' := Nat.ceil_lt_add_one hx
  have hfY := Nat.floor_le hy
  have hfY' := Nat.lt_floor_add_one Y
  have hfXY := Nat.floor_le (add_nonneg hx hy)
  have hfXY' := Nat.lt_floor_add_one (X+Y)
  have hlow1 : ⌈X⌉₊ ≤ ⌊X⌋₊ + 1 := Nat.ceil_le_floor_add_one X
  have hlow2 : ⌊X⌋₊ ≤ ⌈X⌉₊ + 1 := by
    have h : (⌊X⌋₊:ℝ) ≤ (⌈X⌉₊:ℝ) := le_trans hfX hcX
    exact Nat.le_add_right _ _ |>.trans' (by exact_mod_cast h)
  have hu1 : ⌈X⌉₊ + ⌊Y⌋₊ ≤ ⌊X+Y⌋₊ + 1 := by
    have h : ((⌈X⌉₊ + ⌊Y⌋₊:ℕ):ℝ) < (⌊X+Y⌋₊:ℝ) + 2 := by push_cast; linarith
    have : ⌈X⌉₊ + ⌊Y⌋₊ < ⌊X+Y⌋₊ + 2 := by exact_mod_cast h
    omega
  have hu2 : ⌊X+Y⌋₊ ≤ ⌈X⌉₊ + ⌊Y⌋₊ + 1 := by
    have h : (⌊X+Y⌋₊:ℝ) < ((⌈X⌉₊ + ⌊Y⌋₊:ℕ):ℝ) + 1 := by push_cast; linarith
    have : ⌊X+Y⌋₊ < ⌈X⌉₊ + ⌊Y⌋₊ + 1 := by exact_mod_cast h
    omega
  have h := nearby_interval_difference_bound ⌈X⌉₊ (⌈X⌉₊+⌊Y⌋₊) ⌊X⌋₊ ⌊X+Y⌋₊ hlow1 hlow2 hu1 hu2
  simpa only [roundedFullX, roundedFullY,
    ← Nat.cast_add, Nat.floor_natCast, X, Y] using h

/-- The von Mangoldt residue sums on the rounded and real blocks differ
only by the bounded weight of their integer boundary. -/
theorem rounded_full_mangoldt_residue_difference (θ L : ℝ) (q a : ℕ) :
    |mangoldtBlockResidue (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) q a -
      mangoldtBlockResidue (Real.exp L) (Real.exp (θ*L)) q a| ≤
      4 * Real.log ((max (roundedFullX L + roundedFullY θ L)
        ⌊Real.exp L + Real.exp (θ*L)⌋₊ : ℕ) + 1) := by
  let U := Ioc (roundedFullX L) (roundedFullX L + roundedFullY θ L)
  let V := Ioc ⌊Real.exp L⌋₊ ⌊Real.exp L + Real.exp (θ*L)⌋₊
  let A := U.filter (fun n => n % q = a)
  let B := V.filter (fun n => n % q = a)
  let T : ℕ := max (roundedFullX L + roundedFullY θ L) ⌊Real.exp L + Real.exp (θ*L)⌋₊ + 1
  have hT : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by dsimp [T]; omega)
  have hC : 0 ≤ Real.log T := Real.log_nonneg hT
  have hcard : ((A \ B) ∪ (B \ A)).card ≤ 4 := by
    apply le_trans (Finset.card_le_card ?_) (rounded_full_integer_difference_bound θ L)
    intro n hn
    simp only [A,B,U,V,Finset.mem_union,Finset.mem_sdiff,Finset.mem_filter] at hn ⊢
    tauto
  have hn : ∀ n ∈ A ∪ B, 0 ≤ vonMangoldt n := by
    intro n hn
    exact vonMangoldt_nonneg
  have hb : ∀ n ∈ (A \ B) ∪ (B \ A), vonMangoldt n ≤ Real.log T := by
    intro n hn
    have hu : n ∈ A ∪ B := by
      rcases Finset.mem_union.mp hn with h | h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp h).1
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1
    have hnrange : 1 ≤ n ∧ n ≤ T := by
      simp only [A,B,U,V,Finset.mem_union,Finset.mem_filter,Finset.mem_Ioc] at hu
      dsimp [T]
      constructor <;> omega
    have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hnT : (n:ℝ) ≤ T := by exact_mod_cast hnrange.2
    exact vonMangoldt_le_log.trans (Real.log_le_log hnpos hnT)
  have h := sum_difference_of_four_boundary A B vonMangoldt (Real.log T) hC hcard hn hb
  simp only [A,B,U,V,T, Nat.cast_add, Nat.cast_one] at h
  simpa only [mangoldtBlockResidue, ← Nat.cast_add, Nat.floor_natCast] using h

#print axioms rounded_full_mangoldt_residue_difference
#print axioms rounded_full_integer_difference_bound
#print axioms sum_difference_of_four_boundary
end PrimeShifts
