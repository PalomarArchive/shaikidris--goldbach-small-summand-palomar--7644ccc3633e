module
public import MomentFourthAssembly
public import MomentFourthErrorSaving
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory
open scoped Topology ContDiff SchwartzMap

/-- Each fixed-dimension block is eventually bounded uniformly in the shifts,
under the stated unweighted prime-distribution saving. -/
theorem four_dimension_correlation_eventual_bound
    (M j k l m : ℕ) (w χ : ℝ → ℝ) (ρ A C₀ : ℝ)
    (hρ : 0 < ρ) (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ L : ℝ in atTop, ∀ (J : Finset ℤ) (D : ℤ) (K N : ℕ)
      (P : Finset ℕ) (Y A₀ z : ℝ) (E : ℕ → ℝ) (R : ℕ),
      (∀ a ∈ J, a ≠ 0) → 1 ≤ D → (∀ a ∈ J, |a| ≤ D) → (D:ℝ) ≤ Real.exp L →
      3 ≤ K → 1 ≤ Real.log K → Real.log (2*(D:ℝ)) ≤ A*K →
      (J.card:ℝ) * ((∏ p ∈ primeCutoff K, (p:ℝ)/((p:ℝ)-1))/L) ≤ C₀ →
      (J.card:ℝ) ≤ C₀*L → L ≤ z →
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ N → 2 ≤ N → 1 ≤ Real.log N →
      0 < Y → 1 ≤ z → Real.log N ≤ z → 0 ≤ A₀ → A₀ ≤ Y*z^R →
      (∀ q, 0 ≤ E q) → (∀ q ∈ squarefreeCorrelationModuli N, E q ≤ A₀/q) →
      (∑ q ∈ squarefreeCorrelationModuli N, E q) ≤
        Y / z^(2*(((j+k)+(l+m))+1)+R+⌈((2:ℝ)^((j+k)+(l+m)))^2⌉₊) →
      (∀ p ∈ P, p.Prime ∧ N < p) →
      (∀ q ∈ squarefreeCorrelationModuli N, ∀ a < q, a.Coprime q →
        |logPrimeResidue P q a - Y / q.totient| ≤ E q) →
      |∑ p ∈ fourDimensionFamily J j k l m, fourDimensionCorrelation M j k l m w χ L N P Y p| ≤ H := by
  obtain ⟨H,B,C,Cd,b,hH,hB,hC,hCd,hbound⟩ :=
    four_dimension_correlation_unweighted_envelope M j k l m w χ ρ A C₀ hρ hA hC₀ hw hwcompact hχ hcut
  refine ⟨H+1, by linarith, ?_⟩
  have ht := offdiagonal_fixed_envelope_tendsto ((j+k)+(l+m)) b C (B*Real.sqrt Cd) (4*C₀)
  filter_upwards [hbound, ht.eventually (eventually_lt_nhds zero_lt_one)] with L hboundL hsmall
  intro J D K N P Y A₀ z E R hnz hD hsh hDexp hK hlogK hscale hsize hKL hLz hN hN2 hlogN hY hz hlogz hA₀ hA₀bound hE hpoint hsum hP hAP
  have hh := hboundL J D K N P Y A₀ z E R hnz hD hsh hDexp hK hlogK hscale hsize hKL hLz hN hN2 hlogN hY hz hlogz hA₀ hA₀bound hE hpoint hsum hP hAP
  linarith

/-- A uniform fourth-moment bound follows by summing all finitely many
truncated dimension blocks. The progression saving is an explicit hypothesis. -/
theorem normalized_fourth_moment_eventual_bound
    (M : ℕ) (w χ : ℝ → ℝ) (ρ A C₀ : ℝ)
    (hρ : 0 < ρ) (hA : 0 ≤ A) (hC₀ : 0 ≤ C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ L : ℝ in atTop, ∀ (J : Finset ℤ) (D : ℤ) (K N : ℕ)
      (P : Finset ℕ) (Y A₀ z : ℝ) (E : ℕ → ℝ) (R : ℕ),
      (∀ a ∈ J, a ≠ 0) → 1 ≤ D → (∀ a ∈ J, |a| ≤ D) → (D:ℝ) ≤ Real.exp L →
      3 ≤ K → 1 ≤ Real.log K → Real.log (2*(D:ℝ)) ≤ A*K →
      (J.card:ℝ) * ((∏ p ∈ primeCutoff K, (p:ℝ)/((p:ℝ)-1))/L) ≤ C₀ →
      (J.card:ℝ) ≤ C₀*L → L ≤ z → 0 < L →
      Real.exp (ρ*L) ≤ N → Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ ((N^4:ℕ):ℝ) →
      2 ≤ N^4 → 1 ≤ Real.log ((N^4:ℕ):ℝ) →
      0 < Y → 1 ≤ z → Real.log ((N^4:ℕ):ℝ) ≤ z → 0 ≤ A₀ → A₀ ≤ Y*z^R →
      (∀ q, 0 ≤ E q) → (∀ q ∈ squarefreeCorrelationModuli (N^4), E q ≤ A₀/q) →
      (∀ j ≤ M, ∀ k ≤ M, ∀ l ≤ M, ∀ m ≤ M,
       (∑ q ∈ squarefreeCorrelationModuli (N^4), E q) ≤
        Y / z^(2*(((j+k)+(l+m))+1)+R+⌈((2:ℝ)^((j+k)+(l+m)))^2⌉₊)) →
      (∀ p ∈ P, p.Prime ∧ N^4 < p) →
      (∀ n ∈ P, ∀ a ∈ J, (n:ℤ)+a ≠ 0) →
      (∀ q ∈ squarefreeCorrelationModuli (N^4), ∀ a < q, a.Coprime q →
        |logPrimeResidue P q a - Y / q.totient| ≤ E q) →
      |(∑ n ∈ P, Real.log n * (fullSimplexDivisorWeight n M w χ L J)^4) / Y| ≤ H := by
  classical
  let I := Fin (M+1) × Fin (M+1) × Fin (M+1) × Fin (M+1)
  have heach : ∀ d : I, ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ L : ℝ in atTop, ∀ (J : Finset ℤ) (D : ℤ) (K N : ℕ)
      (P : Finset ℕ) (Y A₀ z : ℝ) (E : ℕ → ℝ) (R : ℕ),
      (∀ a ∈ J, a ≠ 0) → 1 ≤ D → (∀ a ∈ J, |a| ≤ D) → (D:ℝ) ≤ Real.exp L →
      3 ≤ K → 1 ≤ Real.log K → Real.log (2*(D:ℝ)) ≤ A*K →
      (J.card:ℝ) * ((∏ p ∈ primeCutoff K, (p:ℝ)/((p:ℝ)-1))/L) ≤ C₀ →
      (J.card:ℝ) ≤ C₀*L → L ≤ z →
      Real.exp (((ρ+ρ)+(ρ+ρ))*L) ≤ N → 2 ≤ N → 1 ≤ Real.log N →
      0 < Y → 1 ≤ z → Real.log N ≤ z → 0 ≤ A₀ → A₀ ≤ Y*z^R →
      (∀ q, 0 ≤ E q) → (∀ q ∈ squarefreeCorrelationModuli N, E q ≤ A₀/q) →
      (∑ q ∈ squarefreeCorrelationModuli N, E q) ≤
        Y / z^(2*((((d.1:ℕ)+(d.2.1:ℕ))+((d.2.2.1:ℕ)+(d.2.2.2:ℕ)))+1)+R+⌈((2:ℝ)^(((d.1:ℕ)+(d.2.1:ℕ))+((d.2.2.1:ℕ)+(d.2.2.2:ℕ))))^2⌉₊) →
      (∀ p ∈ P, p.Prime ∧ N < p) →
      (∀ q ∈ squarefreeCorrelationModuli N, ∀ a < q, a.Coprime q →
        |logPrimeResidue P q a - Y / q.totient| ≤ E q) →
      |∑ p ∈ fourDimensionFamily J d.1 d.2.1 d.2.2.1 d.2.2.2,
        fourDimensionCorrelation M d.1 d.2.1 d.2.2.1 d.2.2.2 w χ L N P Y p| ≤ H := by
    intro d
    exact four_dimension_correlation_eventual_bound M d.1 d.2.1 d.2.2.1 d.2.2.2 w χ ρ A C₀ hρ hA hC₀ hw hwcompact hχ hcut
  choose H hH hbound using heach
  refine ⟨((M+1:ℕ):ℝ)^4 * ∑ d : I, H d, mul_nonneg (by positivity) (Finset.sum_nonneg (fun d _ => hH d)), ?_⟩
  have hevent : ∀ᶠ L : ℝ in atTop, ∀ d : I, _ := Filter.eventually_all.mpr hbound
  filter_upwards [hevent] with L hLall
  intro J D K N P Y A₀ z E R hnz hD hsh hDexp hK hlogK hscale hsize hKL hLz hL hN hN4 hN2 hlogN hY hz hlogz hA₀ hA₀bound hE hpoint hsum hP htarget hAP
  rw [normalized_fourth_moment_by_dimension P J w χ L ρ Y hL hN hcut htarget]
  let G : ℕ → ℕ → ℕ → ℕ → ℝ := fun j k l m =>
    ∑ p ∈ fourDimensionFamily J j k l m,
      fourDimensionCorrelation M j k l m w χ L (N^4) P Y p
  change |∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
      ∑ l ∈ Finset.range (M+1), ∑ m ∈ Finset.range (M+1), G j k l m| ≤ _
  calc
    _ ≤ ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
        ∑ l ∈ Finset.range (M+1), ∑ m ∈ Finset.range (M+1), |G j k l m| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum; intro j hj
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum; intro k hk
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply Finset.sum_le_sum; intro l hl
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (M+1), ∑ k ∈ Finset.range (M+1),
        ∑ l ∈ Finset.range (M+1), ∑ m ∈ Finset.range (M+1), ∑ d : I, H d := by
      apply Finset.sum_le_sum; intro j hj
      apply Finset.sum_le_sum; intro k hk
      apply Finset.sum_le_sum; intro l hl
      apply Finset.sum_le_sum; intro m hm
      let d : I := (⟨j,Finset.mem_range.mp hj⟩,⟨k,Finset.mem_range.mp hk⟩,
        ⟨l,Finset.mem_range.mp hl⟩,⟨m,Finset.mem_range.mp hm⟩)
      have hd := hLall d J D K (N^4) P Y A₀ z E R hnz hD hsh hDexp hK hlogK hscale hsize hKL hLz hN4 hN2 hlogN hY hz hlogz hA₀ hA₀bound hE hpoint
        (hsum j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) l (Nat.le_of_lt_succ (Finset.mem_range.mp hl)) m (Nat.le_of_lt_succ (Finset.mem_range.mp hm))) hP hAP
      exact hd.trans (Finset.single_le_sum (fun x _ => hH x) (Finset.mem_univ d))
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

#print axioms normalized_fourth_moment_eventual_bound
#print axioms four_dimension_correlation_eventual_bound
end PrimeShifts
