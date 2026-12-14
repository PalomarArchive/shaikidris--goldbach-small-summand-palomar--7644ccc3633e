module
public import Goldbach.SelectedEligibility
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter PrimeShifts
open scoped Topology

/-- The manuscript-selected eligible classes retain even parity. -/
theorem manuscript_selected_even_eligible_sets (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop,
      let W := primorial (smallRadiusCutoff L)
      let H := ⌊L^2*Real.log L⌋₊
      ∀ P : Finset ℕ, (∀ p ∈ P, p ≤ H ∧ p % 2 = 1) → (P.card:ℝ) ≤ C*L →
        ∃ A : Finset (ZMod W), (W:ℝ)/4 ≤ (A.card:ℝ) ∧
          ∀ a ∈ A, a.val % 2 = 0 ∧ ∃ S : Finset ℕ,
            (∀ p ∈ P, IsUnit (a-(p:ZMod W)) → p ∈ S) ∧
            naturalPaddedEligible C L (⌊L^4⌋₊:ℤ) (a.val,S) := by
  filter_upwards [manuscript_padding_radius_eventual C hC,
    eventually_ge_atTop (Real.exp 2), eventually_ge_atTop (1:ℝ)] with L hradius hL hLone
  let W := primorial (smallRadiusCutoff L)
  let H := ⌊L^2*Real.log L⌋₊
  let m := ⌈4*(C+1)/(((W:ℝ)/(W.totient:ℝ))/L)⌉₊
  letI : NeZero W := ⟨Nat.ne_of_gt (primorial_pos _)⟩
  have hlog : (2:ℝ) ≤ Real.log L := by
    simpa using Real.log_le_log (Real.exp_pos 2) hL
  have hcut : 2 ≤ smallRadiusCutoff L := Nat.le_floor hlog
  have hW : 2 ∣ W := Nat.prime_two.dvd_primorial_iff.mpr hcut
  dsimp only
  intro P hP hsize
  obtain ⟨A,hA,hclasses⟩ := manuscript_selected_padded_classes W H hW P hP C L hC
    (by linarith) hsize
  refine ⟨A,hA,?_⟩
  intro a ha
  obtain ⟨haeven,S,hsub,hcard,hS⟩ := hclasses a ha
  have hzero : (a.val:ZMod 2) = 0 := by
    have hcast : ZMod.castHom hW (ZMod 2) (a.val:ZMod W) = 0 := by
      simpa only [ZMod.natCast_zmod_val] using haeven
    simpa only [map_natCast] using hcast
  have hparity : a.val % 2 = 0 := by
    have hdvd : 2 ∣ a.val := (ZMod.natCast_eq_zero_iff a.val 2).mp hzero
    exact Nat.dvd_iff_mod_eq_zero.mp hdvd
  refine ⟨hparity,S,?_,selected_natural_padding_eligible C L a S hcard ?_⟩
  · intro p hp hu
    exact hsub (Finset.mem_filter.mpr ⟨hp,hu⟩)
  · intro s hs
    obtain ⟨hsbound,hsodd,hsunit⟩ := hS s hs
    have hh : (s:ℝ) < ((H+(m+1)*W:ℕ):ℝ) := by exact_mod_cast hsbound
    exact ⟨hh.trans hradius,hsodd,hsunit⟩

#print axioms manuscript_selected_even_eligible_sets
end GoldbachEvenClasses
