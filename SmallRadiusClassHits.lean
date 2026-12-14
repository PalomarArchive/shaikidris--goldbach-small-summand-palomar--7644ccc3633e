module
public import SmallRadiusCoverageGeometry
public import SmallRadiusClassFraction
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set

/-- A zero count of signed prime targets is exactly noncoverage, including
negative target candidates, which cannot be prime after conversion. -/
theorem signed_prime_hit_zero_iff_missed (X Y : ℝ) (J : Finset ℤ) (n : ℕ)
    (hn : n ∈ primesInBlock X Y) :
    (J.filter (fun a => ((n:ℤ)+a).toNat.Prime)).card = 0 ↔
      n ∉ coveredPrimes X Y J := by
  classical
  constructor
  · intro hz hc
    obtain ⟨_,a,ha,hpos,hp⟩ := Finset.mem_filter.mp hc
    have hm : a ∈ J.filter (fun a => ((n:ℤ)+a).toNat.Prime) := Finset.mem_filter.mpr ⟨ha,hp⟩
    rw [Finset.card_eq_zero.mp hz] at hm
    exact Finset.notMem_empty _ hm
  · intro hmiss
    by_contra hz
    have hp : 0 < (J.filter (fun a => ((n:ℤ)+a).toNat.Prime)).card := Nat.pos_of_ne_zero hz
    obtain ⟨a,ha⟩ := Finset.card_pos.mp hp
    obtain ⟨ha,hprime⟩ := Finset.mem_filter.mp ha
    have hpos : 0 ≤ (n:ℤ)+a := by
      have hh := hprime.pos
      omega
    apply hmiss
    exact Finset.mem_filter.mpr ⟨hn,a,ha,hpos,hprime⟩

/-- The class-specific hit count used in the selected moment equals zero
exactly on sources missed by the original, unfiltered shift list. -/
theorem small_radius_class_hits_match_missed (θ : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (H : Finset ℤ) (D : ℤ),
      (D:ℝ) ≤ L^2 → (∀ a ∈ H, |a| ≤ D) →
      ∀ (c n : ℕ), n ∈ roundedFullPrimes θ L →
      n % primorial (smallRadiusCutoff L) = c →
      (((H.filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) c)).filter
        (fun a => ((n:ℤ)+a).toNat.Prime)).card = 0 ↔
        n ∉ coveredPrimes (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) H) := by
  filter_upwards [small_radius_full_block_coverage θ] with L hgeom H D hD hshift c n hn hc
  have hn' : n ∈ primesInBlock (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) := hn
  have he := signed_prime_hit_zero_iff_missed _ _
    (H.filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) c)) n hn'
  have hcov := hgeom H D hD hshift n hn
  rw [hc] at hcov
  exact he.trans (not_congr hcov.symm)

#print axioms signed_prime_hit_zero_iff_missed
#print axioms small_radius_class_hits_match_missed
end PrimeShifts
