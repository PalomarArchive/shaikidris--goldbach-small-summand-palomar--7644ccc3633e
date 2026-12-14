module
public import MomentRadiusBudget
public import ProgressionMaxError
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- The explicit moment envelope can use the actual maximum reduced-class
error. Its unweighted saving remains a genuine external analytic input. -/
theorem moment_envelope_input_of_interval_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j k : ℕ) (ρ C₀ L : ℝ) (J : Finset ℤ)
      (D : ℤ) (N X Y : ℕ) (P : Finset ℕ) (z : ℝ),
      (J.card : ℝ) ≤ C₀*L → L ≤ z → 1 ≤ D → (D:ℝ) ≤ Real.exp L →
      Real.exp ((ρ+ρ)*L) ≤ N*N → 2 ≤ N*N → 1 ≤ Real.log (N*N) →
      1 ≤ z → C ≤ z → Real.log (N*N) ≤ z → Real.log (X+Y) ≤ z → N*N ≤ Y →
      (∀ p ∈ P, p.Prime ∧ X ≤ p ∧ p ≤ X+Y ∧ N*N < p) →
      (∑ q ∈ squarefreeCorrelationModuli (N*N), maxReducedProgressionError P Y q) ≤
        (Y:ℝ) / z^(2*(j+k+1)+3+⌈((2:ℝ)^(j+k))^2⌉₊) →
      (∀ (S T : Finset ℤ) (hs : S.card = j) (ht : T.card = k), S ⊆ J → T ⊆ J →
        (∀ i, (Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i ≠ 0) ∧
        (∀ i, |(Fin.append (S.orderEmbOfFin hs) (T.orderEmbOfFin ht)) i| ≤ D)) →
      MomentEnvelopeInput j k ρ C₀ L J D N P Y (C*(Y:ℝ)*z^2) z
        (maxReducedProgressionError P Y) 3 := by
  obtain ⟨C,hC,hpoint⟩ := maxReducedProgressionError_pointwise
  refine ⟨C,hC,?_⟩
  intro j k ρ C₀ L J D N X Y P z hKL hLz hD hDexp hcut hN2 hlog hz hCz hlogz htop hNY hP hsum hshift
  have hY : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hA : 0 ≤ C*(Y:ℝ)*z^2 := by positivity
  have hAbound : C*(Y:ℝ)*z^2 ≤ (Y:ℝ)*z^3 := by
    have hh := mul_le_mul_of_nonneg_right hCz (show 0 ≤ (Y:ℝ)*z^2 by positivity)
    nlinarith
  refine ⟨hKL,hLz,hD,hDexp,hcut,hN2,hlog,hY,hz,hlogz,hA,hAbound,?_,?_,hsum,?_,?_,hshift⟩
  · intro q
    exact maxReducedProgressionError_nonneg P Y q
  · intro q hq
    have hq' := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    have hlog' : 1 ≤ Real.log ((N*N:ℕ):ℝ) := by simpa only [Nat.cast_mul] using hlog
    have hlogz' : Real.log ((N*N:ℕ):ℝ) ≤ z := by simpa only [Nat.cast_mul] using hlogz
    apply hpoint X Y (N*N) q P z hN2 hlog' hz hlogz' htop hq'.1 hq'.2 (hq'.2.trans hNY)
    intro p hp
    obtain ⟨hp',hpX,hpY,_⟩ := hP p hp
    exact ⟨hp',hpX,hpY⟩
  · intro p hp
    exact ⟨(hP p hp).1,(hP p hp).2.2.2⟩
  · intro q hq a ha hac
    exact reduced_progression_error_le_max P Y q a ha hac

#print axioms moment_envelope_input_of_interval_error
end PrimeShifts
