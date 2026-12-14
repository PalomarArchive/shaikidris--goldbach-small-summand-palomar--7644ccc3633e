module
public import MomentConditionedUnified
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Inserting the fixed primorial maps the conditioned squarefree moduli
injectively into the ordinary squarefree moduli, without decreasing the
nonnegative divisor weight. -/
theorem conditioned_weighted_le_global (s N W K : ℕ) (P : Finset ℕ) (Y : ℝ)
    (hW : 0 < W) (hsW : Squarefree W) (hK : N*N*W ≤ K) :
    (∑ q ∈ (squarefreeCorrelationModuli (N*N)).filter (fun q => q.Coprime W),
      (((2^s)^q.primeFactors.card : ℕ):ℝ) * maxReducedProgressionError P Y (q*W)) ≤
    ∑ q ∈ squarefreeCorrelationModuli K,
      (((2^s)^q.primeFactors.card : ℕ):ℝ) * maxReducedProgressionError P Y q := by
  classical
  let Q := (squarefreeCorrelationModuli (N*N)).filter (fun q => q.Coprime W)
  let f : ℕ → ℝ := fun q => (((2^s)^q.primeFactors.card : ℕ):ℝ) * maxReducedProgressionError P Y q
  have hinj : ∀ a ∈ Q, ∀ b ∈ Q, a*W = b*W → a = b := by
    intro a ha b hb h
    exact Nat.eq_of_mul_eq_mul_right hW h
  have hsub : Q.image (fun q => q*W) ⊆ squarefreeCorrelationModuli K := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hx
    have ⟨hmem,hcop⟩ := Finset.mem_filter.mp hq
    have ⟨hi,hsq⟩ := Finset.mem_filter.mp hmem
    have ⟨hqpos,hqle⟩ := Finset.mem_Icc.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨by nlinarith, (Nat.mul_le_mul_right W hqle).trans hK⟩, ?_⟩
    exact (Nat.squarefree_mul hcop).mpr ⟨hsq,hsW⟩
  have hnonneg : ∀ q ∈ squarefreeCorrelationModuli K, 0 ≤ f q := by
    intro q hq
    exact mul_nonneg (by positivity) (maxReducedProgressionError_nonneg P Y q)
  calc
    _ ≤ ∑ q ∈ Q, f (q*W) := by
      apply Finset.sum_le_sum
      intro q hq
      have hqpos : 0 < q := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
      have hfac : q.primeFactors.card ≤ (q*W).primeFactors.card :=
        Finset.card_le_card (Nat.primeFactors_mono (dvd_mul_right q W) (by positivity))
      have hw : (2^s:ℕ)^q.primeFactors.card ≤ (2^s:ℕ)^(q*W).primeFactors.card :=
        Nat.pow_le_pow_right (by positivity) hfac
      apply mul_le_mul_of_nonneg_right _ (maxReducedProgressionError_nonneg P Y _)
      exact_mod_cast hw
    _ = ∑ q ∈ Q.image (fun q => q*W), f q := by
      symm
      exact Finset.sum_image hinj
    _ ≤ ∑ q ∈ squarefreeCorrelationModuli K, f q :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q hq hn => hnonneg q hq)

/-- A standard unweighted progression saving at the larger cutoff controls
the conditioned weighted error, including the totient normalization. -/
theorem conditioned_error_of_unweighted_saving (s : ℕ) :
    ∃ C Cd : ℝ, 0 ≤ C ∧ 0 ≤ Cd ∧ ∀ (X Y K N : ℕ) (P : Finset ℕ) (z L : ℝ) (k : ℕ),
      let W := primorial (smallRadiusCutoff L)
      2 ≤ K → 1 ≤ Real.log K → 1 ≤ z → C ≤ z → Real.log K ≤ z →
      Real.log (X+Y) ≤ z → K ≤ Y → N*N*W ≤ K →
      (∀ p ∈ P, p.Prime ∧ X ≤ p ∧ p ≤ X+Y) →
      (∑ q ∈ squarefreeCorrelationModuli K, maxReducedProgressionError P Y q) ≤
        (Y:ℝ) / z^(2*k+3+⌈((2:ℝ)^s)^2⌉₊) →
      conditionedProgressionError s N P Y L ≤ (Nat.totient W:ℝ) * (Real.sqrt Cd / z^k) := by
  classical
  obtain ⟨C,Cd,hC,hCd,hglobal⟩ := maxReducedProgressionError_weighted_saving s
  refine ⟨C,Cd,hC,hCd,?_⟩
  intro X Y K N P z L k W hK hlog hz hCz hlogz htop hKY hNK hP hsum
  have hY : 0 < (Y:ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hW : 0 < W := primorial_pos _
  have hWsf : Squarefree W := squarefree_primorial _
  have hφ : 0 < (Nat.totient W:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW
  have hweighted := conditioned_weighted_le_global s N W K P Y hW hWsf hNK
  have hglobal' := hglobal X Y K P z k hK hlog hz hCz hlogz htop hKY hP hsum
  have hnorm := (div_le_div_iff_of_pos_right hY).mpr hweighted
  have hmul := mul_le_mul_of_nonneg_left (hnorm.trans hglobal') hφ.le
  dsimp only [conditionedProgressionError]
  convert hmul using 1 <;> field_simp <;> ring

/-- The conditioned pair saving follows from an unweighted global saving at
the larger qW cutoff, once the class-size/totient loss has a fixed power
budget. -/
theorem conditioned_pair_saving_of_unweighted (s r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : ℝ → Finset ℤ) (X Y K N : ℝ → ℕ)
      (P : ℝ → Finset ℕ) (z : ℝ → ℝ),
      Tendsto z atTop atTop →
      (∀ᶠ L : ℝ in atTop,
        let W := primorial (smallRadiusCutoff L)
        2 ≤ K L ∧ 1 ≤ Real.log (K L) ∧ 1 ≤ z L ∧ C ≤ z L ∧
        Real.log (K L) ≤ z L ∧ Real.log (X L+Y L) ≤ z L ∧ K L ≤ Y L ∧
        N L*N L*W ≤ K L ∧
        (∀ p ∈ P L, p.Prime ∧ X L ≤ p ∧ p ≤ X L+Y L) ∧
        (∑ q ∈ squarefreeCorrelationModuli (K L), maxReducedProgressionError (P L) (Y L) q) ≤
          (Y L:ℝ) / (z L)^(2*(r+1)+3+⌈((2:ℝ)^s)^2⌉₊) ∧
        ((J L).card:ℝ)^s * (Nat.totient W:ℝ) ≤ (z L)^r) →
      Tendsto (fun L : ℝ => ((J L).card:ℝ)^s *
        conditionedProgressionError s (N L) (P L) (Y L) L) atTop (𝓝 0) := by
  obtain ⟨C,Cd,hC,hCd,hbound⟩ := conditioned_error_of_unweighted_saving s
  refine ⟨C,hC,?_⟩
  intro J X Y K N P z hz hdata
  have hinv : Tendsto (fun L : ℝ => (Real.sqrt Cd) / z L) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := Real.sqrt Cd)).mul (tendsto_inv_atTop_zero.comp hz)
  apply squeeze_zero_norm' _ hinv
  filter_upwards [hdata] with L hd
  rcases hd with ⟨hK,hlog,hz1,hCz,hlogz,htop,hKY,hNK,hP,hsum,hscale⟩
  have hY : 0 ≤ (Y L:ℝ) := by positivity
  have herr := conditioned_progression_error_nonneg s (N L) (P L) (Y L) L hY
  have he := hbound (X L) (Y L) (K L) (N L) (P L) (z L) L (r+1)
    hK hlog hz1 hCz hlogz htop hKY hNK hP hsum
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) herr)]
  have hzpos : 0 < z L := by linarith
  calc
    _ ≤ ((J L).card:ℝ)^s * ((Nat.totient (primorial (smallRadiusCutoff L)):ℝ) * (Real.sqrt Cd / (z L)^(r+1))) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = (((J L).card:ℝ)^s * (Nat.totient (primorial (smallRadiusCutoff L)):ℝ)) * (Real.sqrt Cd / (z L)^(r+1)) := by ring
    _ ≤ (z L)^r * (Real.sqrt Cd / (z L)^(r+1)) :=
      mul_le_mul_of_nonneg_right hscale (by positivity)
    _ = Real.sqrt Cd / z L := by rw [pow_succ]; field_simp

#print axioms conditioned_pair_saving_of_unweighted

#print axioms conditioned_error_of_unweighted_saving

#print axioms conditioned_weighted_le_global
end PrimeShifts
