module
public import SmallRadiusClassHits
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set

/-- Actual class-dependent divisor weights and prime-hit counts imply a
missed-prime fraction once the displayed class moment bounds hold. -/
theorem small_radius_actual_moment_obstruction (θ : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (H : Finset ℤ) (D : ℤ) (C : Finset ℕ)
      (M : ℕ) (w χ : ℝ → ℝ) (a b A : ℝ),
      let P := roundedFullPrimes θ L
      let W := primorial (smallRadiusCutoff L)
      let Y : ℝ := roundedFullY θ L
      let J := fun c => H.filter (shiftGoodInClass W c)
      let z := fun c n => fullSimplexDivisorWeight n M w χ L (J c)
      let hits := fun c n => ((J c).filter (fun h => ((n:ℤ)+h).toNat.Prime)).card
      (D:ℝ) ≤ L^2 → (∀ h ∈ H, |h| ≤ D) → 0 < Y →
      0 ≤ a → 0 < b → 0 < A →
      (Nat.totient W:ℝ) ≤ 2*(C.card:ℝ) →
      (∀ n ∈ P, Real.log n / Y ≤ A / P.card) →
      (∀ c ∈ C, a/(Nat.totient W:ℝ) ≤
        (∑ n ∈ P.filter (fun n => n%W=c), (Real.log n/Y)*(z c n)^2) -
        (∑ n ∈ P.filter (fun n => n%W=c), (Real.log n/Y)*(hits c n:ℝ)*(z c n)^2)) →
      (∀ c ∈ C, (∑ n ∈ P.filter (fun n => n%W=c), (Real.log n/Y)*(z c n)^4) ≤
        b/(Nat.totient W:ℝ)) →
      a^2/b/(2*A) ≤ ((P \ coveredPrimes (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) H).card:ℝ)/P.card := by
  filter_upwards [small_radius_class_hits_match_missed θ] with L hmatch
  intro H D C M w χ a b A
  dsimp only
  intro hD hshift hY ha hb hA hsize hatom hgap hfourth
  let P := roundedFullPrimes θ L
  let W := primorial (smallRadiusCutoff L)
  let Y : ℝ := roundedFullY θ L
  let J : ℕ → Finset ℤ := fun c => H.filter (shiftGoodInClass W c)
  let z : ℕ → ℕ → ℝ := fun c n => fullSimplexDivisorWeight n M w χ L (J c)
  let hits : ℕ → ℕ → ℕ := fun c n => ((J c).filter (fun h => ((n:ℤ)+h).toNat.Prime)).card
  have hφ : 0 < (Nat.totient W:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (primorial_pos _)
  have hw : ∀ n ∈ P, 0 ≤ Real.log n/Y ∧ Real.log n/Y ≤ A/P.card := by
    intro n hn
    refine ⟨div_nonneg (Real.log_nonneg ?_) hY.le, hatom n hn⟩
    have hp : n.Prime := (Finset.mem_filter.mp hn).2
    exact_mod_cast hp.one_le
  have hzero : ∀ c ∈ C, ∀ n ∈ P, n%W=c →
      (hits c n=0 ↔ n ∉ coveredPrimes (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) H) := by
    intro c _ n hn hnmod
    exact hmatch H D hD hshift c n hn hnmod
  have hh := selected_classes_missed_fraction P C (fun n => n%W)
    (fun n => n ∉ coveredPrimes (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) H)
    (fun n => Real.log n/Y) z hits a b (Nat.totient W:ℝ) A
    ha hb hφ hA hsize hw hzero hgap hfourth
  have hset : P.filter (fun n => n ∉ coveredPrimes (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) H) =
      P \ coveredPrimes (roundedFullX L:ℝ) (roundedFullY θ L:ℝ) H := by ext n; simp
  simpa only [hset] using hh

#print axioms small_radius_actual_moment_obstruction
end PrimeShifts
