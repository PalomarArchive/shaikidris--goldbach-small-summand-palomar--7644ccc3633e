module
public import Goldbach.PaddedEligibility
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter PrimeShifts
open scoped Topology

/-- An individual selected manuscript set satisfies the exact eligibility
predicate used in the uniform moment bounds. -/
theorem selected_natural_padding_eligible (C L : ℝ)
    (a : ZMod (primorial (smallRadiusCutoff L))) (S : Finset ℕ)
    (hcard : S.card = ⌈4*(C+1)/(((primorial (smallRadiusCutoff L):ℝ) /
      (Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)⌉₊)
    (hS : ∀ s ∈ S, (s:ℝ) < L^4 ∧ s % 2 = 1 ∧
      IsUnit (a-(s:ZMod (primorial (smallRadiusCutoff L))))) :
    naturalPaddedEligible C L (⌊L^4⌋₊:ℤ) (a.val,S) := by
  classical
  letI : NeZero (primorial (smallRadiusCutoff L)) := ⟨Nat.ne_of_gt (primorial_pos _)⟩
  refine ⟨ZMod.val_lt a,?_,hcard⟩
  intro s hs
  obtain ⟨hsbound,hsodd,hsunit⟩ := hS s hs
  have hspos : 0 < s := by omega
  have hfloor : s ≤ ⌊L^4⌋₊ := Nat.le_floor hsbound.le
  refine ⟨hspos,by exact_mod_cast hfloor,?_⟩
  simpa only [ZMod.natCast_zmod_val] using hsunit

/-- The manuscript's selected classes each admit a padded set eligible for
the uniform second- and fourth-moment results. -/
theorem manuscript_selected_eligible_sets (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop,
      let W := primorial (smallRadiusCutoff L)
      let H := ⌊L^2*Real.log L⌋₊
      ∀ P : Finset ℕ, (∀ p ∈ P, p ≤ H ∧ p % 2 = 1) → (P.card:ℝ) ≤ C*L →
        ∃ A : Finset (ZMod W), (W:ℝ)/4 ≤ (A.card:ℝ) ∧
          ∀ a ∈ A, ∃ S : Finset ℕ,
            (∀ p ∈ P, IsUnit (a-(p:ZMod W)) → p ∈ S) ∧
            naturalPaddedEligible C L (⌊L^4⌋₊:ℤ) (a.val,S) := by
  filter_upwards [manuscript_selected_padding_eventual C hC] with L hselect
  dsimp only at hselect ⊢
  intro P hP hsize
  obtain ⟨A,hA,hclasses⟩ := hselect P hP hsize
  refine ⟨A,hA,?_⟩
  intro a ha
  obtain ⟨S,hcontains,hcard,hS⟩ := hclasses a ha
  exact ⟨S,hcontains,selected_natural_padding_eligible C L a S hcard hS⟩

#print axioms selected_natural_padding_eligible
#print axioms manuscript_selected_eligible_sets
end GoldbachEvenClasses
