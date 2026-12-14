module
public import Goldbach.Definitions
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # A finite Fourier identity for the short-summand autocorrelation -/

namespace Goldbach
open Finset AddChar ZMod
open scoped ComplexConjugate

noncomputable def intervalDFT {N : ℕ} [NeZero N] (s : Finset ℤ)
    (f : ℤ → ℂ) (k : ZMod N) : ℂ :=
  ∑ j ∈ s, f j * stdAddChar ((j:ZMod N) * k)

private theorem interval_char_sum {N : ℕ} [NeZero N] (t : ZMod N) :
    ∑ k : ZMod N, stdAddChar (t*k) = if t = 0 then (N:ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  exact sum_eq_zero_of_ne_one (isPrimitive_stdAddChar N h)

/-- Parseval with an arbitrary integral support injecting into the grid. -/
theorem intervalDFT_parseval (N : ℕ) [NeZero N] (s : Finset ℤ) (f : ℤ → ℂ)
    (hs : Set.InjOn (fun j : ℤ => (j:ZMod N)) (s: Set ℤ)) :
    ∑ k : ZMod N, ‖intervalDFT s f k‖ ^ 2 = N * ∑ j ∈ s, ‖f j‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_pow, ← Complex.mul_conj']
  have he (k : ZMod N) :
      intervalDFT s f k * conj (intervalDFT s f k) =
        ∑ i ∈ s, ∑ j ∈ s, f i * conj (f j) * stdAddChar (((i:ZMod N)-(j:ZMod N))*k) := by
    simp only [intervalDFT, map_sum, map_mul, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]
    ring
  simp only [he]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  simp only [← mul_sum, interval_char_sum]
  rw [sum_eq_single_of_mem i hi]
  · rw [sub_self, ite_eq_left rfl, mul_comm]
  intro j hj hne
  have hd : (i:ZMod N) - (j:ZMod N) ≠ 0 := fun heq => hne (hs hi hj (sub_eq_zero.mp heq)).symm
  rw [ite_eq_right hd,mul_zero]

theorem window_grid_injective {h N : ℕ} (hN : 2*h < N) :
    Set.InjOn (fun j : ℤ => (j:ZMod N)) (Icc (-(h:ℤ)) h : Finset ℤ) := by
  intro i hi j hj he
  obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  have he' := (ZMod.intCast_eq_intCast_iff_dvd_sub i j N).mp he
  have : j-i = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he' (by omega)
  omega

private theorem intervalDFT_autocorr {N : ℕ} [NeZero N] (h : ℕ) (f : ℤ → ℝ)
    (hf : ∀ i, i ∉ Icc (1:ℤ) h → f i = 0) (k : ZMod N) :
    intervalDFT (Icc (-(h:ℤ)) h) (fun d => (autocorr f h d:ℂ)) k =
      (‖intervalDFT (Icc (1:ℤ) h) (fun j => (f j:ℂ)) k‖:ℂ)^2 := by
  let S := Icc (1:ℤ) h
  let D := Icc (-(h:ℤ)) h
  rw [← Complex.mul_conj',mul_comm]
  simp only [intervalDFT,autocorr,Complex.ofReal_sum,Complex.ofReal_mul,map_sum,
    map_mul,Complex.conj_ofReal,sum_mul_sum]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  let A := D.filter fun d => i+d ∈ S
  have hi' := mem_Icc.mp hi
  refine Eq.trans (sum_subset (show A ⊆ D from filter_subset _ _) ?_).symm ?_
  · intro d hd hnot
    have hout : i+d ∉ S := fun hin => hnot (mem_filter.mpr ⟨hd,hin⟩)
    simp [hf _ hout]
  apply sum_nbij' (fun d => i+d) (fun j => j-i)
  · exact fun d hd => (mem_filter.mp hd).2
  · intro j hj
    have hj' := mem_Icc.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),by simpa [S] using hj⟩
  · intro d _
    omega
  · intro j _
    omega
  · intro d _
    rw [Int.cast_add,add_mul,AddChar.map_add_eq_mul,← AddChar.map_neg_eq_conj]
    have hh (t : ZMod N) : stdAddChar (-t)*stdAddChar t = 1 := by
      rw [← AddChar.map_add_eq_mul,neg_add_cancel,AddChar.map_zero_eq_one]
    linear_combination - (f i:ℂ) * f (i+d) * stdAddChar ((d:ZMod N)*k) * hh ((i:ZMod N)*k)

/-- No wrap-around occurs for a transform grid of size greater than 2h. -/
theorem intervalDFT_fourth_moment (N : ℕ) [NeZero N] (h : ℕ) (hN : 2*h < N)
    (f : ℤ → ℝ) (hf : ∀ i, i ∉ Icc (1:ℤ) h → f i = 0) :
    ∑ k : ZMod N, ‖intervalDFT (Icc (1:ℤ) h) (fun j => (f j:ℂ)) k‖^4 =
      N * ∑ d ∈ Icc (-(h:ℤ)) h, autocorr f h d ^ 2 := by
  have hP := intervalDFT_parseval N _ (fun d => (autocorr f h d:ℂ))
    (window_grid_injective hN)
  simpa only [intervalDFT_autocorr h f hf,norm_pow,Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _),sq_abs,← pow_mul] using hP

end Goldbach
