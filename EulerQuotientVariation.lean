module
public import EulerInverseVariation
@[expose] public section

namespace PrimeShifts
open Finset

/-- A telescoping estimate for three products, requiring no nonzero
assumption on any of the input values. -/
theorem norm_triple_product_sub_le (x y z x' y' z' : ℂ) :
    ‖x * y * z - x' * y' * z'‖ ≤
      ‖x - x'‖ * ‖y‖ * ‖z‖ +
      ‖x'‖ * ‖y - y'‖ * ‖z‖ +
      ‖x'‖ * ‖y'‖ * ‖z - z'‖ := by
  have hid : x*y*z - x'*y'*z' =
      (x-x')*y*z + x'*(y-y')*z + x'*y'*(z-z') := by ring
  rw [hid]
  calc
    _ ≤ ‖(x-x')*y*z + x'*(y-y')*z‖ + ‖x'*y'*(z-z')‖ := norm_add_le _ _
    _ ≤ (‖(x-x')*y*z‖ + ‖x'*(y-y')*z‖) + ‖x'*y'*(z-z')‖ :=
      by gcongr; exact norm_add_le _ _
    _ = _ := by simp only [norm_mul]

/-- Rewrite a source/comparison quotient into a source factor, the even
factor product, and the inverse odd factor product. -/
theorem primeSource_over_comparison_factorization {ι : Type*} [DecidableEq ι]
    (T O E : Finset (Finset ι)) (z : ι → ℂ) (q : ℝ) :
    primeSourceFamily T z q /
      localComparison O E (fun U => ∏ i ∈ U, z i) q =
    primeSourceFamily T z q *
      (∏ U ∈ E, (1 - (∏ i ∈ U, z i) / (q : ℂ))) *
      (∏ U ∈ O, (1 - (∏ i ∈ U, z i) / (q : ℂ)))⁻¹ := by
  simp only [localComparison, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- The source/comparison quotient has O(ε/q) coordinate variation,
uniformly over all residue and comparison subset families. -/
theorem primeSource_quotient_lipschitz (m : ℕ) (T O E : Finset (Finset (Fin m)))
    (z w : Fin m → ℂ) (q ε : ℝ) (hq : 2 ≤ q) (hε : 0 ≤ ε)
    (hz : ∀ i, ‖z i‖ ≤ 1) (hw : ∀ i, ‖w i‖ ≤ 1)
    (hzw : ∀ i, ‖z i - w i‖ ≤ ε) :
    let CT := 2 * (T.card : ℝ) * m
    let CD := (E.card : ℝ) * 3^E.card * m
    let CN := (O.card : ℝ) * 3^O.card * (Real.exp (2 * O.card))^2 * m
    let KT := Real.exp (2 * T.card)
    let KD := Real.exp (2 * E.card)
    let KN := Real.exp (2 * O.card)
    ‖primeSourceFamily T z q / localComparison O E (fun U => ∏ i ∈ U, z i) q -
      primeSourceFamily T w q / localComparison O E (fun U => ∏ i ∈ U, w i) q‖ ≤
      ((CT * KD + KT * CD) * KN + KT * KD * CN) * ε / q := by
  dsimp only
  let Z := fun U : Finset (Fin m) => ∏ i ∈ U, z i
  let W := fun U : Finset (Fin m) => ∏ i ∈ U, w i
  let Az := primeSourceFamily T z q
  let Aw := primeSourceFamily T w q
  let Dz := ∏ U ∈ E, (1 - Z U / (q : ℂ))
  let Dw := ∏ U ∈ E, (1 - W U / (q : ℂ))
  let Iz := (∏ U ∈ O, (1 - Z U / (q : ℂ)))⁻¹
  let Iw := (∏ U ∈ O, (1 - W U / (q : ℂ)))⁻¹
  let CT : ℝ := 2 * T.card * m
  let CD : ℝ := E.card * 3^E.card * m
  let CN : ℝ := O.card * 3^O.card * (Real.exp (2 * O.card))^2 * m
  let KT : ℝ := Real.exp (2 * T.card)
  let KD : ℝ := Real.exp (2 * E.card)
  let KN : ℝ := Real.exp (2 * O.card)
  have hq0 : 0 < q := by linarith
  have hratio : 1 / q ≤ 1 := (div_le_one hq0).2 (by linarith)
  have hmono (v : Fin m → ℂ) (hv : ∀ i, ‖v i‖ ≤ 1) (U : Finset (Fin m)) :
      ‖∏ i ∈ U, v i‖ ≤ 1 := by
    rw [Complex.norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hv i)
  have hZ (U : Finset (Fin m)) : ‖Z U‖ ≤ 1 := hmono z hz U
  have hW (U : Finset (Fin m)) : ‖W U‖ ≤ 1 := hmono w hw U
  have hZW (U : Finset (Fin m)) : ‖Z U - W U‖ ≤ (m : ℝ) * ε :=
    subsetMonomial_lipschitz m U z w ε hε hz hw hzw
  have hAzAw : ‖Az - Aw‖ ≤ CT * ε / q := by
    have hh := primeSourceFamily_lipschitz m T z w q ε hq hε hz hw hzw
    dsimp [Az, Aw, CT]
    exact hh
  have hAw : ‖Aw‖ ≤ KT := by
    have hh := primeSourceFamily_norm_exp T w q hq (fun U _ => hW U)
    apply hh.trans
    apply Real.exp_le_exp.mpr
    have hh' := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 2 * (T.card : ℝ) by positivity)
    convert hh' using 1 <;> ring
  have hDz : ‖Dz‖ ≤ KD := by
    have hh := (localProduct_and_inverse_exp E Z q hq (fun U _ => hZ U)).1
    apply hh.trans
    apply Real.exp_le_exp.mpr
    have hh' := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 2 * (E.card : ℝ) by positivity)
    convert hh' using 1 <;> ring
  have hDw : ‖Dw‖ ≤ KD := by
    have hh := (localProduct_and_inverse_exp E W q hq (fun U _ => hW U)).1
    apply hh.trans
    apply Real.exp_le_exp.mpr
    have hh' := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 2 * (E.card : ℝ) by positivity)
    convert hh' using 1 <;> ring
  have hDzDw : ‖Dz - Dw‖ ≤ CD * ε / q := by
    have hh := comparison_product_lipschitz E Z W q ((m : ℝ) * ε) (by linarith)
      (by positivity) (fun U _ => hZ U) (fun U _ => hW U) (fun U _ => hZW U)
    dsimp [Dz, Dw, CD]
    convert hh using 1
    ring
  have hIz : ‖Iz‖ ≤ KN := comparison_product_inverse_uniform O Z q hq (fun U _ => hZ U)
  have hIzIw : ‖Iz - Iw‖ ≤ CN * ε / q := by
    have hh := comparison_product_inverse_lipschitz O Z W q ((m : ℝ) * ε) hq
      (by positivity) (fun U _ => hZ U) (fun U _ => hW U) (fun U _ => hZW U)
    dsimp [Iz, Iw, CN]
    convert hh using 1
    ring
  have hKT : 0 ≤ KT := (Real.exp_pos _).le
  have hKD : 0 ≤ KD := (Real.exp_pos _).le
  have hKN : 0 ≤ KN := (Real.exp_pos _).le
  have hCT : 0 ≤ CT := by dsimp [CT]; positivity
  have hCD : 0 ≤ CD := by dsimp [CD]; positivity
  have hCN : 0 ≤ CN := by dsimp [CN]; positivity
  rw [primeSource_over_comparison_factorization, primeSource_over_comparison_factorization]
  change ‖Az * Dz * Iz - Aw * Dw * Iw‖ ≤ _
  calc
    _ ≤ ‖Az - Aw‖ * ‖Dz‖ * ‖Iz‖ + ‖Aw‖ * ‖Dz - Dw‖ * ‖Iz‖ +
        ‖Aw‖ * ‖Dw‖ * ‖Iz - Iw‖ := norm_triple_product_sub_le _ _ _ _ _ _
    _ ≤ (CT * ε / q) * KD * KN + KT * (CD * ε / q) * KN +
        KT * KD * (CN * ε / q) := by gcongr
    _ = _ := by dsimp [CT, CD, CN, KT, KD, KN]; ring

#print axioms primeSource_quotient_lipschitz
#print axioms norm_triple_product_sub_le
#print axioms primeSource_over_comparison_factorization
end PrimeShifts
