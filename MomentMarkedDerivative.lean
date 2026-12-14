module
public import MomentMixedDiagonalTranslations
public import MomentDerivativeRecursion
public import MomentDeletedRegularity
@[expose] public section
namespace PrimeShifts
open Finset
open scoped ContDiff SchwartzMap

theorem marked_pairs_perm_univ (j : ℕ) :
    ((markedDiagonalPairList j).flatMap fun p => [p.1,p.2]).Perm
      (Finset.univ : Finset (Fin ((1+1)+(j+j)))).toList := by
  classical
  have hp := (diagonal_pairs_perm_univ j).map (Fin.natAdd (1+1))
  have he : ((markedDiagonalPairList j).flatMap fun p => [p.1,p.2]) =
      [Fin.castAdd (j+j) (0 : Fin (1+1)), Fin.castAdd (j+j) (1 : Fin (1+1))] ++
       (((diagonalPairList j).flatMap fun p => [p.1,p.2]).map (Fin.natAdd (1+1))) := by
    simp [markedDiagonalPairList, diagonalPairList, List.flatMap_map, List.map_flatMap]
  rw [he]
  apply (List.Perm.append_left _ hp).trans
  have hn : ([Fin.castAdd (j+j) (0 : Fin (1+1)), Fin.castAdd (j+j) (1 : Fin (1+1))] ++
      ((Finset.univ : Finset (Fin (j+j))).toList.map (Fin.natAdd (1+1)))).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨?_, (Finset.nodup_toList _).map (Fin.natAdd_injective (j+j) (1+1)), ?_⟩
    · simp
    · intro a ha b hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
      rcases ha with rfl | rfl <;> intro h <;> have hh := congrArg Fin.val h <;> simp only [Fin.val_castAdd,Fin.val_natAdd] at hh <;> omega
  apply (List.perm_ext_iff_of_nodup hn (Finset.nodup_toList _)).2
  intro q
  simp only [Finset.mem_toList,Finset.mem_univ,iff_true]
  induction q using Fin.addCases with
  | left q => fin_cases q <;> simp
  | right q => simp

theorem marked_pair_derivative_all {j : ℕ}
    (f : (Fin ((1+1)+(j+j)) → ℝ) → ℂ)
    (W : 𝓢((Fin ((1+1)+(j+j)) → ℝ), ℂ))
    (hf : ContDiff ℝ ∞ f) (hrep : fourierPhaseEval W = physicalDamp f)
    (v : Fin ((1+1)+(j+j)) → ℝ) :
    pairDerivativeChain f (markedDiagonalPairList j) v =
      allNegativeCoordinates ((1+1)+(j+j)) f v := by
  have hp : ((Finset.univ : Finset (Fin ((1+1)+(j+j)))).toList).Perm
      (List.finRange ((1+1)+(j+j))) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).2
    intro a
    simp [List.mem_finRange]
  have he := pairDerivativeChain_perm f W hf hrep (markedDiagonalPairList j)
    (List.finRange ((1+1)+(j+j))) ((marked_pairs_perm_univ j).trans hp)
  rw [he]
  exact negativeDerivativeList_finRange_eq_all _ _ _

/-- Differentiating both deleted-list factors yields the tensor product of
    their integrands and positive-coordinate marginals. -/
theorem paired_deleted_all_derivatives {j k : ℕ}
    (f : (Fin j → ℝ) → ℝ) (f' : (Fin (j+1) → ℝ) → ℝ)
    (g : (Fin k → ℝ) → ℝ) (g' : (Fin (k+1) → ℝ) → ℝ)
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hf' : Continuous f') (hf'c : HasCompactSupport f')
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hg' : Continuous g') (hg'c : HasCompactSupport g')
    (v : Fin (j+k) → ℝ) :
    allNegativeCoordinates (j+k) (fun u =>
      (((orthantCumulative f (fun q => u (Fin.castAdd k q)) +
         orthantCumulative f' (Fin.snoc (fun q => u (Fin.castAdd k q)) 0)) *
        (orthantCumulative g (fun q => u (Fin.natAdd j q)) +
         orthantCumulative g' (Fin.snoc (fun q => u (Fin.natAdd j q)) 0)) : ℝ) : ℂ)) v =
      ((f (fun q => v (Fin.castAdd k q)) +
        ∫ x in Set.Ici (0:ℝ), f' (Fin.snoc (fun q => v (Fin.castAdd k q)) x) : ℝ) : ℂ) *
      ((g (fun q => v (Fin.natAdd j q)) +
        ∫ x in Set.Ici (0:ℝ), g' (Fin.snoc (fun q => v (Fin.natAdd j q)) x) : ℝ) : ℂ) := by
  let F : (Fin j → ℝ) → ℝ := fun z => f z + ∫ x in Set.Ici (0:ℝ), f' (Fin.snoc z x)
  let G : (Fin k → ℝ) → ℝ := fun z => g z + ∫ x in Set.Ici (0:ℝ), g' (Fin.snoc z x)
  obtain ⟨hfm,hfmc⟩ := positive_snoc_marginal_continuous_compact f' hf' hf'c
  obtain ⟨hgm,hgmc⟩ := positive_snoc_marginal_continuous_compact g' hg' hg'c
  have heF : ∀ u, orthantCumulative f u + orthantCumulative f' (Fin.snoc u 0) = orthantCumulative F u :=
    deleted_cumulative_eq_cumulative_sum f f' (hf.integrable_of_hasCompactSupport hfc) (hf'.integrable_of_hasCompactSupport hf'c)
  have heG : ∀ u, orthantCumulative g u + orthantCumulative g' (Fin.snoc u 0) = orthantCumulative G u :=
    deleted_cumulative_eq_cumulative_sum g g' (hg.integrable_of_hasCompactSupport hgc) (hg'.integrable_of_hasCompactSupport hg'c)
  simp_rw [heF,heG]
  exact paired_cumulative_all_derivatives F G (hf.add hfm) (hg.add hgm) (hfc.add hfmc) (hgc.add hgmc) v

#print axioms marked_pair_derivative_all
#print axioms paired_deleted_all_derivatives
end PrimeShifts
