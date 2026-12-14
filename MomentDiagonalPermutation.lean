module
public import MomentDerivativePermutation
public import MomentDiagonalOperators
@[expose] public section
namespace PrimeShifts
open Finset
open scoped ContDiff SchwartzMap

/-- Interleaving adjacent left/right coordinates is a permutation of the
concatenated block order. -/
theorem diagonal_interleave_perm_blocks (j : ℕ) (is : List (Fin j)) :
    (is.flatMap fun i => [Fin.castAdd j i, Fin.natAdd j i]).Perm
      ((is.map (Fin.castAdd j)) ++ (is.map (Fin.natAdd j))) := by
  induction is with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.map_cons, List.cons_append]
    exact (ih.cons (Fin.natAdd j a) |>.cons (Fin.castAdd j a)).trans
      (List.Perm.cons (Fin.castAdd j a) List.perm_middle.symm)

/-- The concatenated left and right blocks cover every coordinate once. -/
theorem diagonal_blocks_perm_univ (j : ℕ) :
    (((Finset.univ : Finset (Fin j)).toList.map (Fin.castAdd j)) ++
      ((Finset.univ : Finset (Fin j)).toList.map (Fin.natAdd j))).Perm
        (Finset.univ : Finset (Fin (j+j))).toList := by
  classical
  have hleft := (Finset.nodup_toList (Finset.univ : Finset (Fin j))).map (Fin.castAdd_injective j j)
  have hright := (Finset.nodup_toList (Finset.univ : Finset (Fin j))).map (Fin.natAdd_injective j j)
  have hblocks : (((Finset.univ : Finset (Fin j)).toList.map (Fin.castAdd j)) ++
      ((Finset.univ : Finset (Fin j)).toList.map (Fin.natAdd j))).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hleft,hright,?_⟩
    intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hb
    intro he
    have hv := congrArg Fin.val he
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  apply (List.perm_ext_iff_of_nodup hblocks (Finset.nodup_toList _)).2
  intro q
  simp only [Finset.mem_toList, Finset.mem_univ, iff_true]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) q
  · simp
  · simp

/-- The canonical diagonal pairs enumerate each coordinate exactly once. -/
theorem diagonal_pairs_perm_univ (j : ℕ) :
    ((diagonalPairList j).flatMap fun p => [p.1,p.2]).Perm
      (Finset.univ : Finset (Fin (j+j))).toList := by
  have hp := (diagonal_interleave_perm_blocks j (Finset.univ : Finset (Fin j)).toList).trans
    (diagonal_blocks_perm_univ j)
  simpa [diagonalPairList, List.flatMap_map, Function.comp_def] using hp

/-- In the canonical diagonal chain, the derivative stage can be taken in
standard coordinate order. -/
theorem diagonal_pair_derivative_standard {j : ℕ}
    (f : (Fin (j+j) → ℝ) → ℂ) (W : 𝓢((Fin (j+j) → ℝ), ℂ))
    (hf : ContDiff ℝ ∞ f) (hrep : fourierPhaseEval W = physicalDamp f) :
    pairDerivativeChain f (diagonalPairList j) =
      negativeDerivativeList f (Finset.univ : Finset (Fin (j+j))).toList :=
  pairDerivativeChain_perm f W hf hrep _ _ (diagonal_pairs_perm_univ j)

#print axioms diagonal_pairs_perm_univ
#print axioms diagonal_pair_derivative_standard
end PrimeShifts
