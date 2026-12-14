module
public import MomentClassBound
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Mertens' product identity for the real primorial density used in (A.1). -/
theorem moment_primorial_density_exact (K : ℕ) (hK : 2 ≤ K) :
    (∏ p ∈ primeCutoff K, (p:ℝ) / ((p:ℝ)-1)) =
      Real.log K * Real.exp Real.eulerMascheroniConstant * Real.exp (-Mertens.E₃ K) := by
  classical
  have hK1 : (1:ℝ) < K := by exact_mod_cast (show 1 < K by omega)
  have hset : primeCutoff K = (Finset.Ioc 0 K).filter Nat.Prime := by
    ext p
    simp only [primeCutoff, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨hp,hprime⟩
      exact ⟨⟨hprime.pos,by omega⟩,hprime⟩
    · rintro ⟨⟨_,hp⟩,hprime⟩
      exact ⟨by omega,hprime⟩
  have hprod : (∏ p ∈ primeCutoff K, (p:ℝ) / ((p:ℝ)-1)) =
      (∏ p ∈ primeCutoff K, (1 - (1:ℝ)/p))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp' : p.Prime := (Finset.mem_filter.mp hp).2
    have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp'.ne_zero
    have hp1 : (p:ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp'.ne_one)
    field_simp
  rw [hprod,hset]
  have hm := Mertens.prod_one_minus_div_prime_eq (x := (K:ℝ)) hK1
  simp only [Nat.floor_natCast] at hm
  rw [hm, Real.exp_neg, Real.exp_neg]
  have hlog : Real.log K ≠ 0 := ne_of_gt (Real.log_pos hK1)
  field_simp

/-- A uniform eventual upper bound for the primorial density follows from
Mertens' third theorem, without assuming a class-coefficient estimate. -/
theorem moment_primorial_density_log_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ K : ℕ in atTop,
      (∏ p ∈ primeCutoff K, (p:ℝ) / ((p:ℝ)-1)) ≤ C * Real.log K := by
  let C := Real.exp Real.eulerMascheroniConstant * Real.exp 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  have hE : Tendsto (fun K : ℕ => Mertens.E₃ (K:ℝ)) atTop (𝓝 0) :=
    ((Asymptotics.isLittleO_one_iff ℝ).mp Mertens.E₃.bound').comp tendsto_natCast_atTop_atTop
  have hEbound : ∀ᶠ K : ℕ in atTop, (-1:ℝ) < Mertens.E₃ K :=
    hE.eventually (Ioi_mem_nhds (by norm_num))
  filter_upwards [eventually_ge_atTop (2:ℕ), hEbound] with K hK hE'
  rw [moment_primorial_density_exact K hK]
  have hlog : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast (show 1 ≤ K by omega))
  have hexp : Real.exp (-Mertens.E₃ K) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have hm := mul_le_mul_of_nonneg_left hexp
    (mul_nonneg hlog (Real.exp_pos Real.eulerMascheroniConstant).le)
  dsimp [C]
  nlinarith

/-- A shift budget of order L/log K gives the class-size hypothesis needed
for the conditional moment theorem. -/
theorem moment_class_size_from_radius_budget (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ K : ℕ in atTop,
      ∀ (J : Finset ℤ) (L : ℝ), 0 < L →
      (J.card : ℝ) ≤ A*L / Real.log K →
      (J.card : ℝ) *
        ((∏ p ∈ primeCutoff K, (p:ℝ) / ((p:ℝ)-1)) / L) ≤ C := by
  obtain ⟨B,hB,hbound⟩ := moment_primorial_density_log_bound
  refine ⟨A*B, mul_nonneg hA hB.le, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (2:ℕ)] with K hK hKtwo
  intro J L hL hJ
  have hlog : 0 < Real.log K := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  have hd : 0 ≤ ∏ p ∈ primeCutoff K, (p:ℝ) / ((p:ℝ)-1) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp' : p.Prime := (Finset.mem_filter.mp hp).2
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp'.one_le
    exact div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hp1)
  calc
    _ ≤ (A*L / Real.log K) * ((B*Real.log K) / L) := by gcongr
    _ = A*B := by field_simp

#print axioms moment_primorial_density_exact
#print axioms moment_primorial_density_log_bound
#print axioms moment_class_size_from_radius_budget
end PrimeShifts
