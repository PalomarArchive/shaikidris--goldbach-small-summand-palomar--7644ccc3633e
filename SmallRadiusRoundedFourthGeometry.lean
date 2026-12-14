module
public import SmallRadiusUniformFourth
public import SmallRadiusSelectedMoment
public import SmallRadiusFullSource
public import MomentFourthRounded
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The selected-class fourth-moment geometry on the rounded full block,
including the N^4 cutoff and nonzero shifted targets. -/
theorem rounded_selected_fourth_geometry
    (ρ σ θ C₀ : ℝ) (hρ : 0 < ρ) (hgap : (ρ+ρ)+(ρ+ρ) < σ)
    (hσ : σ ≤ 1) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (H : ℝ → Finset ℤ) (D : ℝ → ℤ)
    (hstruct : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ ∀ a ∈ H L, a ≠ 0 ∧ |a| ≤ D L) :
    ∀ᶠ L : ℝ in atTop, ∀ b ∈ selectedShiftClasses (H L) L C₀,
      let W := primorial (smallRadiusCutoff L)
      let J := (H L).filter (shiftGoodInClass W b)
      let N := ⌈Real.exp (ρ*L)⌉₊
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧
      (∀ a ∈ J, a ≠ 0 ∧ |a| ≤ D L) ∧
      Real.exp (ρ*L) ≤ N ∧ Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ ((N^4:ℕ):ℝ) ∧
      0 < (roundedFullY θ L:ℝ) ∧ (∀ p ∈ roundedFullPrimes θ L, p.Prime ∧ N^4 < p) ∧
      b < W ∧ b.Coprime W ∧ (∀ a ∈ J, shiftGoodInClass W b a) ∧
      (∀ n ∈ (roundedFullPrimes θ L).filter (fun n => n%W=b), ∀ a ∈ J, (n:ℤ)+a ≠ 0) ∧
      J.card * (((W:ℝ)/(Nat.totient W:ℝ))/L) ≤ C₀ := by
  classical
  let N : ℝ → ℕ := fun L => ⌈Real.exp (ρ*L)⌉₊
  have hN : ∀ᶠ L : ℝ in atTop, (((N L)^2*(N L)^2:ℕ):ℝ) ≤ Real.exp (σ*L) := by
    filter_upwards [rounded_four_divisor_level_bounds ρ σ hρ hgap] with L h
    convert h.2.2 using 1 <;> push_cast <;> ring
  have hD : ∀ᶠ L : ℝ in atTop, (D L:ℝ) ≤ L^2 ∧ ∀ a ∈ H L, |a| ≤ D L := by
    filter_upwards [hstruct] with L h
    exact ⟨h.2.2.1, fun a ha => (h.2.2.2 a ha).2⟩
  have hsource := rounded_full_block_source_properties θ σ hθ hθ1 hσ H D (fun L => (N L)^2) hN hD
  filter_upwards [hstruct,rounded_four_divisor_level_bounds ρ σ hρ hgap,hsource] with L hs hn hp
  intro b hb
  have hb' := Finset.mem_filter.mp hb
  have hbc : b < primorial (smallRadiusCutoff L) ∧ (b).Coprime (primorial (smallRadiusCutoff L)) := by
    simpa [reducedShiftClasses] using hb'.1
  refine ⟨hs.1,hs.2.1,hs.2.2.1,?_,hn.1,hn.2.1,hp.1,?_,hbc.1,hbc.2,?_,?_,hb'.2⟩
  · intro a ha
    exact hs.2.2.2 a (Finset.mem_filter.mp ha).1
  · intro p hmem
    have hh := hp.2.1 p hmem
    refine ⟨hh.1,?_⟩
    convert hh.2 using 1 <;> ring
  · intro a ha
    exact (Finset.mem_filter.mp ha).2
  · intro n hn a ha
    have hh := hp.2.2 n (Finset.mem_filter.mp hn).1 a (Finset.mem_filter.mp ha).1
    exact ne_of_gt hh

#print axioms rounded_selected_fourth_geometry
end PrimeShifts
