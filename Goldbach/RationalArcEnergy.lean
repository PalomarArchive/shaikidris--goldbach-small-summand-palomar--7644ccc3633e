module
public import Goldbach.IntervalDFT
public import Goldbach.RationalArcMass

@[expose] public section

/-! # From one rational approximation per frequency to the model energy -/

namespace Goldbach
open Finset Real

noncomputable def rationalPhase (q a : ℕ) (j : ℤ) : ℂ :=
  Complex.exp (2 * π * Complex.I * (a:ℂ) * (j:ℂ) / q)

theorem rationalPhase_norm (q a : ℕ) (j : ℤ) : ‖rationalPhase q a j‖ = 1 := by
  unfold rationalPhase
  rw [Complex.norm_exp]
  rw [show 2 * (π:ℂ) * Complex.I * a * j / q =
        (((2*π*(a:ℝ)*(j:ℝ)/(q:ℝ)):ℝ):ℂ)*Complex.I by push_cast; ring]
  simp

/-- A rational arc kernel has mass at most N h³ on the full Fourier grid,
whether or not the selected rational lies on the grid. -/
theorem rational_kernel_fourth (N : ℕ) [NeZero N] (h : ℕ) (hN : 2*h < N)
    (q a : ℕ) :
    ∑ k : ZMod N, ‖intervalDFT (Icc (1:ℤ) h) (fun j => rationalPhase q a (-j)) k‖^4 ≤
      N * (h:ℝ)^3 := by
  let S := Icc (1:ℤ) h
  let f (j : ℤ) := rationalPhase q a (-j)
  have hinj : Set.InjOn (fun j : ℤ => (j:ZMod N)) (S : Set ℤ) := by
    apply (window_grid_injective hN).mono
    intro j hj
    obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨by omega,hj₂⟩
  have hc : S.card = h := by simp [S,Int.card_Icc]
  have hnorm (j : ℤ) : ‖f j‖ = 1 := rationalPhase_norm _ _ _
  have hp := intervalDFT_parseval N S f hinj
  simp only [hnorm,one_pow,sum_const,hc,nsmul_eq_mul,mul_one] at hp
  have hb (k : ZMod N) : ‖intervalDFT S f k‖ ≤ h := by
    refine (norm_sum_le _ _).trans_eq ?_
    simp only [norm_mul,hnorm,ZMod.stdAddChar_apply,Circle.norm_coe,
      sum_const,hc,nsmul_eq_mul,mul_one]
  change (∑ k : ZMod N, ‖intervalDFT S f k‖^4) ≤ _
  calc
    _ ≤ ∑ k : ZMod N, (h:ℝ)^2 * ‖intervalDFT S f k‖^2 := by
      refine sum_le_sum fun k _ => ?_
      rw [show (4:ℕ) = 2+2 by rfl,pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb k) _) (sq_nonneg _)
    _ = _ := by rw [← mul_sum,hp]; ring

/-- For each grid frequency either its transform is small, or there is
one rational phase of denominator above w with fourth-power coefficient
bounded by A/q³. The numerator is taken modulo the denominator. -/
def RationalPhaseBound (h w N : ℕ) [NeZero N] (f : ℤ → ℝ) (A E : ℝ) : Prop :=
  ∀ k : ZMod N,
    let S := Icc (1:ℤ) h
    let x := ‖intervalDFT S (fun j => (f j:ℂ)) k‖
    x ≤ E ∨ ∃ q ∈ Ioc w h, ∃ a ∈ range q, ∃ b : ℝ,
      b^4 * (q:ℝ)^3 ≤ A ∧
        x ≤ E + b * ‖intervalDFT S (fun j => rationalPhase q a (-j)) k‖

/-- The analytic input is pointwise. Parseval pays for the small frequencies
and charges the larger ones to complete kernels. -/
theorem autocorr_energy_of_rational_phase_bound (N : ℕ) [NeZero N] {w h : ℕ}
    (hw : 0 < w) (hN : 2*h < N) (f : ℤ → ℝ)
    (hf : ∀ i, i ∉ Icc (1:ℤ) h → f i = 0)
    {A E : ℝ} (hA : 0 ≤ A) (hF : RationalPhaseBound h w N f A E) :
    ∑ d ∈ Icc (-(h:ℤ)) h, autocorr f h d ^ 2 ≤
      4*E^2*(∑ j ∈ Icc (1:ℤ) h, f j ^ 2) + 16*A*(h:ℝ)^3/w := by
  let S := Icc (1:ℤ) h
  let x (k : ZMod N) := ‖intervalDFT S (fun j => (f j:ℂ)) k‖
  let D (q a : ℕ) (k : ZMod N) := ‖intervalDFT S (fun j => rationalPhase q a (-j)) k‖
  have hinj : Set.InjOn (fun j : ℤ => (j:ZMod N)) (S : Set ℤ) := by
    apply (window_grid_injective hN).mono
    intro j hj
    obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨by omega,hj₂⟩
  have hp : ∑ k : ZMod N, x k ^ 2 = N * ∑ j ∈ S, f j ^ 2 := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using
      intervalDFT_parseval N S (fun j => (f j:ℂ)) hinj
  have hb : ∑ k : ZMod N, x k ^ 4 ≤
      4*E^2*(∑ k : ZMod N, x k ^ 2) + 16*A*(N*(h:ℝ)^3)/w := by
    apply rational_arc_fourth_bound univ x D hw hA (by positivity)
      (fun q _ a _ => rational_kernel_fourth N h hN q a)
    intro k _
    have hx : 0 ≤ x k := norm_nonneg _
    rcases hF k with hs|⟨q,hq,a,ha,b,hb,hs⟩
    · left
      change x k ≤ E at hs
      calc
        _ = x k ^ 2 * x k ^ 2 := by ring
        _ ≤ E^2 * x k^2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hs _) (sq_nonneg _)
        _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg E) (sq_nonneg (x k))]
    rcases rational_arc_split hx (hw.trans (mem_Ioc.mp hq).1) hb hs with h₁|h₂
    · exact Or.inl h₁
    exact Or.inr ⟨q,hq,a,ha,h₂⟩
  have he : ∑ k : ZMod N, x k ^ 4 =
      N * ∑ d ∈ Icc (-(h:ℤ)) h, autocorr f h d ^ 2 :=
    intervalDFT_fourth_moment N h hN f hf
  rw [hp,he] at hb
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  apply le_of_mul_le_mul_left _ hn
  exact hb.trans_eq (by unfold S; ring)

end Goldbach
