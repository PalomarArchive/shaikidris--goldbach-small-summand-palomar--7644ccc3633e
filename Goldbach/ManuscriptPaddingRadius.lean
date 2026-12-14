module
public import Goldbach.ManuscriptPaddingBudget
public import SmallRadiusBudget
@[expose] public section
namespace GoldbachEvenClasses
open Finset
open Filter
open scoped Topology

/-- The padded radius is below L⁴ under the explicit eventual size bounds
W≤L² and H≤L³. Those bounds must be proved for the manuscript's choices. -/
theorem manuscript_padding_radius_bound (W H : ℕ) [NeZero W]
    (C L : ℝ) (hC : 0 ≤ C) (hL : 4*(C+1)+3 < L)
    (hW : (W:ℝ) ≤ L^2) (hH : (H:ℝ) ≤ L^3) :
    let m := ⌈4*(C+1)/(((W:ℝ)/(W.totient:ℝ))/L)⌉₊
    ((H+(m+1)*W:ℕ):ℝ) < L^4 := by
  intro m
  have hw : (0:ℝ) < W := by exact_mod_cast NeZero.pos W
  have ht : (0:ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos W)
  have htw : (W.totient:ℝ) ≤ W := by exact_mod_cast Nat.totient_le W
  have hl : 1 ≤ L := by linarith
  have hlpos : 0 < L := by linarith
  let x := 4*(C+1)/(((W:ℝ)/(W.totient:ℝ))/L)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxform : x = 4*(C+1)*L*(W.totient:ℝ)/(W:ℝ) := by
    dsimp [x]
    field_simp
  have hxle : x ≤ 4*(C+1)*L := by
    rw [hxform]
    apply (div_le_iff₀ hw).2
    exact mul_le_mul_of_nonneg_left htw (by positivity)
  have hm : (m:ℝ) < 4*(C+1)*L+1 := by
    have hc : (m:ℝ) < x+1 := Nat.ceil_lt_add_one hx
    linarith
  have hcoef : (m:ℝ)+1 < (4*(C+1)+2)*L := by nlinarith
  have hmpos : 0 ≤ (m:ℝ)+1 := by positivity
  have hwpos : 0 ≤ (W:ℝ) := by positivity
  have hp := mul_le_mul hcoef.le hW hwpos (by positivity : 0 ≤ (4*(C+1)+2)*L)
  have hL2 : 0 ≤ L^2 := sq_nonneg L
  have hL3 : 0 < L^3 := pow_pos hlpos _
  have hmain : (H:ℝ)+((m:ℝ)+1)*(W:ℝ) ≤ (4*(C+1)+3)*L^3 := by
    nlinarith [hp]
  have hlast : (4*(C+1)+3)*L^3 < L^4 := by
    have hh := mul_lt_mul_of_pos_right hL hL3
    nlinarith
  push_cast
  exact hmain.trans_lt hlast

/-- The primorial through floor(log L) is at most L² for L≥1. -/
theorem manuscript_primorial_le_square (L : ℝ) (hL : 1 ≤ L) :
    (primorial (PrimeShifts.smallRadiusCutoff L):ℝ) ≤ L^2 := by
  have hLpos : 0 < L := by linarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL
  have hfloor : (PrimeShifts.smallRadiusCutoff L:ℝ) ≤ Real.log L := Nat.floor_le hlog
  have hlog4 : Real.log (4:ℝ) ≤ 2 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).2
    have he := Real.add_one_le_exp (1:ℝ)
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1:ℝ)]
  have hpow : (4:ℝ)^PrimeShifts.smallRadiusCutoff L ≤ Real.exp (2*Real.log L) := by
    have hp : (4:ℝ)^PrimeShifts.smallRadiusCutoff L =
        Real.exp ((PrimeShifts.smallRadiusCutoff L:ℝ)*Real.log 4) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0:ℝ)<4), Real.rpow_natCast]
    rw [hp]
    apply Real.exp_le_exp.mpr
    have hn : 0 ≤ (PrimeShifts.smallRadiusCutoff L:ℝ) := by positivity
    nlinarith
  have hexp : Real.exp (2*Real.log L) = L^2 := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hLpos]
    norm_num
  have hp : (primorial (PrimeShifts.smallRadiusCutoff L):ℝ) ≤
      (4:ℝ)^PrimeShifts.smallRadiusCutoff L := by
    exact_mod_cast primorial_le_four_pow (PrimeShifts.smallRadiusCutoff L)
  exact hp.trans (hpow.trans_eq hexp)

/-- The manuscript's actual primorial and H=floor(L² log L) satisfy the
L⁴ padding-radius bound eventually for every fixed nonnegative C. -/
theorem manuscript_padding_radius_eventual (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop,
      let W := primorial (PrimeShifts.smallRadiusCutoff L)
      let H := ⌊L^2*Real.log L⌋₊
      let m := ⌈4*(C+1)/(((W:ℝ)/(W.totient:ℝ))/L)⌉₊
      ((H+(m+1)*W:ℕ):ℝ) < L^4 := by
  filter_upwards [eventually_gt_atTop (4*(C+1)+3), eventually_ge_atTop (1:ℝ)] with L hL hLone
  let W := primorial (PrimeShifts.smallRadiusCutoff L)
  let H := ⌊L^2*Real.log L⌋₊
  letI : NeZero W := ⟨Nat.ne_of_gt (primorial_pos _)⟩
  have hlpos : 0 < L := by linarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hLone
  have hlogle : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hlpos]
  have hH : (H:ℝ) ≤ L^3 := by
    have hf : (H:ℝ) ≤ L^2*Real.log L := Nat.floor_le (mul_nonneg (sq_nonneg _) hlog)
    have hm := mul_le_mul_of_nonneg_left hlogle (sq_nonneg L)
    nlinarith
  exact manuscript_padding_radius_bound W H C L hC hL (manuscript_primorial_le_square L hLone) hH

set_option maxHeartbeats 1000000 in
/-- The selected classes and the padded offsets satisfy the paper's L⁴ bound
for its actual primorial, cutoff and ceiling budget. -/
theorem manuscript_selected_padding_eventual (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop,
      let W := primorial (PrimeShifts.smallRadiusCutoff L)
      let H := ⌊L^2*Real.log L⌋₊
      let m := ⌈4*(C+1)/(((W:ℝ)/(W.totient:ℝ))/L)⌉₊
      ∀ P : Finset ℕ, (∀ p ∈ P, p ≤ H ∧ p % 2 = 1) → (P.card:ℝ) ≤ C*L →
        ∃ A : Finset (ZMod W), (W:ℝ)/4 ≤ (A.card:ℝ) ∧
          ∀ a ∈ A, ∃ S : Finset ℕ,
            (∀ p ∈ P, IsUnit (a-(p:ZMod W)) → p ∈ S) ∧ S.card = m ∧
            ∀ s ∈ S, (s:ℝ) < L^4 ∧ s % 2 = 1 ∧ IsUnit (a-(s:ZMod W)) := by
  filter_upwards [manuscript_padding_radius_eventual C hC,
    eventually_ge_atTop (Real.exp 2), eventually_ge_atTop (1:ℝ)] with L hradius hL hLone
  let W := primorial (PrimeShifts.smallRadiusCutoff L)
  let H := ⌊L^2*Real.log L⌋₊
  let m := ⌈4*(C+1)/(((W:ℝ)/(W.totient:ℝ))/L)⌉₊
  letI : NeZero W := ⟨Nat.ne_of_gt (primorial_pos _)⟩
  have hlog : (2:ℝ) ≤ Real.log L := by
    simpa using Real.log_le_log (Real.exp_pos 2) hL
  have hcut : 2 ≤ PrimeShifts.smallRadiusCutoff L := Nat.le_floor hlog
  have hW : 2 ∣ W := Nat.prime_two.dvd_primorial_iff.mpr hcut
  dsimp only
  intro P hP hsize
  obtain ⟨A,hA,hclasses⟩ := manuscript_selected_padded_classes W H hW P hP C L hC
    (by linarith) hsize
  refine ⟨A,hA,?_⟩
  intro a ha
  obtain ⟨haeven,S,hsub,hcard,hS⟩ := hclasses a ha
  refine ⟨S,?_,hcard,?_⟩
  · intro p hp hu
    apply hsub
    exact Finset.mem_filter.mpr ⟨hp,hu⟩
  ·
    intro s hs
    obtain ⟨hsbound,hsodd,hsunit⟩ := hS s hs
    have hh : (s:ℝ) < ((H+(m+1)*W:ℕ):ℝ) := by exact_mod_cast hsbound
    exact ⟨hh.trans hradius,hsodd,hsunit⟩

#print axioms manuscript_padding_radius_bound
#print axioms manuscript_primorial_le_square
#print axioms manuscript_padding_radius_eventual
#print axioms manuscript_selected_padding_eventual
end GoldbachEvenClasses
