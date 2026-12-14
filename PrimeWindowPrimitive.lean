module
public import PrimeWindowZeroCounts
public import PrimeWindowRemainder

@[expose] public section

/-! # Mean square for the actual twists, including the principal character -/

namespace PrimeShifts
open Finset Real Complex.Hadamard
open BombieriVinogradov.SiegelWalfisz
open scoped Classical

noncomputable def windowCenteredTwist {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  mangoldtTwist χ n - if χ = 1 then (n:ℂ) else 0

/-- The last right endpoint, as well as the first left endpoint, lies in [X,2X]. -/
structure PrimeWindowGrid (X : ℝ) (l r H : ℕ) : Prop where
  large : 8 ≤ X
  log_large : 1 ≤ log X
  ordered : l ≤ r
  positive : 0 < H
  lower : X ≤ (l:ℝ)+1
  upper : ((r+H:ℕ):ℝ) ≤ 2*X
  span : (H:ℝ) ≤ X^(3/4:ℝ)

theorem PrimeWindowGrid.endpoints {X : ℝ} {l r H n : ℕ} (g : PrimeWindowGrid X l r H)
    (hn : n ∈ Ioc l r) : X ≤ n ∧ ((n+H:ℕ):ℝ) ≤ 2*X :=
  ⟨g.lower.trans (by exact_mod_cast Nat.succ_le_of_lt (mem_Ioc.mp hn).1),
    (Nat.cast_le.mpr (Nat.add_le_add_right (mem_Ioc.mp hn).2 H)).trans g.upper⟩

theorem window_primitive_mangoldt_grh (hg : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ} {l r H : ℕ}, PrimeWindowGrid X l r H →
      ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ X → χ.IsPrimitive →
        (∑ n ∈ Ioc l r, ‖windowCenteredTwist χ (n+H) - windowCenteredTwist χ n‖^2) ≤
          C * windowCost X l r H := by
  obtain ⟨A,hA,ha⟩ := ordinary_window_zero_mean_square (ordinaryCriticalLine_of_grh hg)
  obtain ⟨B,hB,hb⟩ := primitive_window_zero_mean_square hg
  obtain ⟨K,hK,hk⟩ := ordinary_explicit_formula_common_height
  obtain ⟨c,_,_,D,hD,hd⟩ := dirichletExplicitFormula
  let U := 2*(8*K+22*D)+1
  refine ⟨2*(A+B)+2*U^2,by positivity,?_⟩
  intro X l r H g q inst χ hq hp
  have hx := g.large
  have hL := g.log_large
  have hx₀ : 0 < X := by linarith
  let T := windowHeight X
  let R := windowRemainder X
  have hR : 0 ≤ R := by unfold R windowRemainder; positivity
  obtain ⟨hT,hT',_⟩ := window_height_bounds hx
  have ht : 1 ≤ T := by unfold T; linarith
  have ht' : T ≤ X := by unfold T; linarith
  have hgrid (x : ℕ) (hx₁ : X ≤ x) : 2 < x := by
    exact_mod_cast (show (2:ℝ) < x by linarith)
  have hpos : 0 ≤ (H:ℝ)^2 * T * log X^2 := by unfold T windowHeight; positivity
  have hcost := (mul_le_mul_of_nonneg_left (window_cost_zero_le X l r H)
    (show 0 ≤ A+B by positivity))
  by_cases hn : χ = 1
  · subst χ
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hp
    subst q
    let Z := fun x : ℕ => ∑ p ∈ ordinaryClosedZeroIndices T, ordinaryZeroTerm x p
    have he (x : ℕ) (hx₁ : X ≤ x) (hx₂ : (x:ℝ) ≤ 2*X) :
        ‖windowCenteredTwist (1 : DirichletCharacter ℂ 1) x + Z x + 0‖ ≤
        (8*K+22*D)*R := by
      simp only [windowCenteredTwist,ite_true,mangoldtTwist_principal_one,add_zero]
      have hr := (window_explicit_remainders hx hL hx₁ hx₂ (show 0 < (1:ℕ) by decide)
        (by norm_num; linarith)).1
      refine (hk x (hgrid x hx₁) T hT (hT'.trans hx₁)).trans ?_
      exact (mul_le_mul_of_nonneg_left hr hK.le).trans
        (by dsimp only [R] at hR ⊢; linarith only [mul_nonneg hD.le hR])
    refine window_cost_transfer (B := U) hx₀ (fun n => Z (n+H) - Z n) _ ?_ ?_
    · refine (ha X T l r H (by linarith) hL ht ht' g.ordered g.positive g.lower g.upper).trans ?_
      exact le_trans (by dsimp only [T] at hpos ⊢; linarith only [mul_nonneg hB.le hpos]) hcost
    intro n hn'
    obtain ⟨h₁,h₂⟩ := g.endpoints hn'
    have h₃ : (n:ℝ) ≤ ((n+H:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right n H
    refine (window_signed_error_le (he (n+H) (h₁.trans h₃) h₂) (he n h₁ (h₃.trans h₂))
      (show ‖(0:ℂ)-0‖ ≤ R by simpa using hR)).trans_eq ?_
    unfold U R
    ring
  obtain ⟨e,he⟩ : ∃ e, IsExceptionalZeroChoice c χ e := by
    by_cases h : ∃ s, IsExceptionalZero c χ s
    · obtain ⟨s,hs⟩ := h
      exact ⟨some s,hs⟩
    · exact ⟨none,h⟩
  let Z := fun x : ℕ => truncatedCriticalZeroSum χ x T e
  have hpt (x : ℕ) (hx₁ : X ≤ x) (hx₂ : (x:ℝ) ≤ 2*X) :
      ‖windowCenteredTwist χ x + Z x + exceptionalZeroContribution x e‖ ≤
        (8*K+22*D)*R := by
    rw [windowCenteredTwist,ite_eq_right hn,sub_zero,mangoldtTwist_eq_characterChebyshevSum]
    have hr := (window_explicit_remainders hx hL hx₁ hx₂ (NeZero.pos q) hq).2
    refine (hd hn (hgrid x hx₁).le hT (ht'.trans hx₁) e he).trans ?_
    exact (mul_le_mul_of_nonneg_left hr hD.le).trans
      (by dsimp only [R] at hR ⊢; linarith only [mul_nonneg hK.le hR])
  refine window_cost_transfer (B := U) hx₀ (fun n => Z (n+H) - Z n) _ ?_ ?_
  · refine (hb X T l r H (by linarith) hL ht ht' g.ordered g.positive g.lower g.upper
      hq hn hp e).trans ?_
    exact le_trans (by dsimp only [T] at hpos ⊢; linarith only [mul_nonneg hA.le hpos]) hcost
  intro n hn'
  obtain ⟨h₁,h₂⟩ := g.endpoints hn'
  have h₃ : (n:ℝ) ≤ ((n+H:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right n H
  have hi := window_isolated_zero hx hL h₁ g.span (e := e) (by
    intro s hs
    rw [hs] at he
    change IsExceptionalZero c χ s at he
    exact hg q χ s he.2.2.1 he.2.2.2.1 he.1)
  refine (window_signed_error_le (hpt (n+H) (h₁.trans h₃) h₂) (hpt n h₁ (h₃.trans h₂))
    hi).trans_eq ?_
  unfold U R
  ring

end PrimeShifts
