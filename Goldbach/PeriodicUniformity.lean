module
public import Goldbach.RationalPrefix
public import Goldbach.RationalGridAbel
public import Goldbach.PhaseDriftCost

@[expose] public section

/-! # Uniform control of the short primorial model from the periodic estimate -/

namespace Goldbach
open Filter Finset Real

theorem rationalPhaseBound_of_periodic {C : ℝ} (hc : 0 < C)
    (hp : PeriodicMangoldtBound C) (w : ℕ) (hw : 4 ≤ w) :
    ∀ᶠ h : ℕ in atTop, RationalPhaseBound h (w-1) (2*h+1) (mangoldtModelError h w)
      (27^4) ((h:ℝ)/(log h)^2) := by
  have hw₀ : 0 < primorial w := primorial_pos w
  have he := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).eventually
      (drift_cost_absorb (rationalPrefixCost_pos hc hw₀))
  filter_upwards [eventually_ge_atTop (primorial w),he] with h hW heh
  let N := 2*h+1
  have hh : 1 ≤ (h:ℝ) := by exact_mod_cast hw₀.trans_le hW
  let T := ⌊(h:ℝ)^(3/4:ℝ)⌋₊
  have ht : 0 < T := Nat.floor_pos.mpr (one_le_rpow hh (by norm_num))
  have ht' : (T:ℝ) ≤ (h:ℝ)^(3/4:ℝ) := Nat.floor_le (by positivity)
  have hu : (h:ℝ)^(3/4:ℝ) ≤ (T:ℝ)+1 := (Nat.lt_floor_add_one _).le
  intro k
  have hk : (k.val:ℝ)/N ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast k.val_lt.le) (by positivity)
  obtain ⟨q,a,hq,hqt,ha,hcop,hδ⟩ :=
    rational_grid_approx _ (by positivity) hk T ht
  have hq' := (Nat.cast_le.mpr hqt : (q:ℝ) ≤ T).trans ht'
  have hqh : q ≤ h :=
    Nat.cast_le.mp (hq'.trans (rpow_le_self_of_one_le hh (by norm_num)))
  obtain ⟨c,hc₀,hpre⟩ := rational_prefix hc hp hw hW hq hqh ha hcop
  have hb := rational_grid_abel k h q a (fun j => (mangoldtModelError h w j:ℂ)) c hpre
  have hf := hb.trans (heh _ _ _ (by exact_mod_cast hq) hq' hu hδ)
  rcases hc₀ with rfl | ⟨hwq,haq,hcoef⟩
  · rw [zero_mul, sub_zero] at hf
    exact Or.inl hf
  refine Or.inr ⟨q,mem_Ioc.mpr ⟨by omega,hqh⟩,a,mem_range.mpr haq,‖c‖,hcoef,?_⟩
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hf (norm_mul _ _).le)

theorem mangoldtModelU2Uniformity_of_periodic {C : ℝ} (hc : 0 < C)
    (hp : PeriodicMangoldtBound C) : MangoldtModelU2Uniformity :=
  mangoldtModelU2Uniformity_of_rational_phases (by positivity : 0 ≤ (27:ℝ)^4)
    (rationalPhaseBound_of_periodic hc hp)

end Goldbach
