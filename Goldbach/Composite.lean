module
public import Goldbach.RealObstruction
@[expose] public section
namespace GoldbachEvenClasses
open Finset Filter PrimeShifts
open scoped Topology Classical

/-- Natural endpoints in a positive real half-open block are exactly those
between the floors of its endpoints. -/
theorem mem_floor_real_block (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ x+y) (n : ℕ) :
    n ∈ Finset.Ioc ⌊x⌋₊ ⌊x+y⌋₊ ↔ x < (n:ℝ) ∧ (n:ℝ) ≤ x+y := by
  rw [Finset.mem_Ioc]
  constructor
  · rintro ⟨hnlo,hnhi⟩
    have hlo : ((⌊x⌋₊+1:ℕ):ℝ) ≤ n := by exact_mod_cast hnlo
    have hu := Nat.lt_floor_add_one x
    exact ⟨by push_cast at hlo; linarith,(Nat.le_floor_iff hy).mp hnhi⟩
  · rintro ⟨hnlo,hnhi⟩
    have hf := Nat.floor_le hx
    have hl : (⌊x⌋₊:ℝ) < n := lt_of_le_of_lt hf hnlo
    exact ⟨by exact_mod_cast hl,(Nat.le_floor_iff hy).mpr hnhi⟩

/-- Original small summands leave complements at least two uniformly on
sufficiently large real blocks. -/
theorem real_block_complements_ge_two :
    ∀ᶠ x : ℝ in atTop, ∀ n p : ℕ,
      x < (n:ℝ) → p ≤ ⌊(Real.log x)^2⌋₊ → 2 ≤ n-p := by
  have hlim : Tendsto (fun x : ℝ => Real.exp (Real.log x)/(Real.log x)^2) atTop atTop :=
    (Real.tendsto_exp_div_pow_atTop 2).comp Real.tendsto_log_atTop
  filter_upwards [hlim.eventually_ge_atTop 8, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℝ)] with x hg hlog hx
  intro n p hn hp
  have hlpos : 0 < Real.log x := by linarith
  have hxpos : 0 < x := by linarith
  have he : 8*(Real.log x)^2 ≤ x := by
    have hh := (le_div_iff₀ (pow_pos hlpos 2)).mp hg
    simpa only [Real.exp_log hxpos] using hh
  have hpR : (p:ℝ) ≤ (Real.log x)^2 := by
    have hpR' : (p:ℝ) ≤ (⌊(Real.log x)^2⌋₊:ℝ) := by exact_mod_cast hp
    exact hpR'.trans (Nat.floor_le (sq_nonneg _))
  have hh : ((p+2:ℕ):ℝ) ≤ n := by push_cast; nlinarith
  have hn : p+2 ≤ n := by exact_mod_cast hh
  omega

/-- Manuscript-form real-block obstruction with actual composite witnesses. -/
theorem real_block_composite_fraction (θ C : ℝ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hC : 0 ≤ C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ x : ℝ in atTop, ∀ y : ℝ,
      Real.exp (θ*Real.log x) ≤ y → y ≤ x →
      ∀ P : Finset ℕ,
        (∀ p ∈ P, p ≤ ⌊(Real.log x)^2⌋₊ ∧ p % 2 = 1) → (P.card:ℝ) ≤ C*Real.log x →
        let B := Finset.Ioc ⌊x⌋₊ ⌊x+y⌋₊
        let E := B.filter (fun n => n % 2 = 0)
        ε ≤ (((E.filter (fun n => ∀ p ∈ P, ∃ a b : ℕ,
          a < n-p ∧ b < n-p ∧ a*b = n-p)).card:ℝ)/(E.card:ℝ)) := by
  classical
  obtain ⟨ε,hε,hobs⟩ := real_block_even_fraction θ C hθ hθ1 hC
  refine ⟨ε,hε,?_⟩
  filter_upwards [hobs,real_block_complements_ge_two,eventually_ge_atTop (1:ℝ)] with x hobsX hlarge hx
  intro y hy hyx P hP hcard
  have hypos : 0 ≤ y := le_trans (Real.exp_pos _).le hy
  let B := Finset.Ioc ⌊x⌋₊ ⌊x+y⌋₊
  let E := B.filter (fun n => n % 2 = 0)
  have heq : E.filter (fun n => ∀ p ∈ P, ¬ (n-p).Prime) =
      E.filter (fun n => ∀ p ∈ P, ∃ a b : ℕ, a < n-p ∧ b < n-p ∧ a*b = n-p) := by
    ext n
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hnE,hnP⟩
      refine ⟨hnE,?_⟩
      intro p hp
      have hnB := (Finset.mem_filter.mp hnE).1
      have hnx : x < (n:ℝ) := (mem_floor_real_block x y (by linarith) (by linarith) n).mp hnB |>.1
      exact (Nat.not_prime_iff_exists_mul_eq (hlarge n p hnx (hP p hp).1)).mp (hnP p hp)
    · rintro ⟨hnE,hnP⟩
      refine ⟨hnE,?_⟩
      intro p hp
      have hnB := (Finset.mem_filter.mp hnE).1
      have hnx : x < (n:ℝ) := (mem_floor_real_block x y (by linarith) (by linarith) n).mp hnB |>.1
      exact (Nat.not_prime_iff_exists_mul_eq (hlarge n p hnx (hP p hp).1)).mpr (hnP p hp)
  have hh := hobsX y hy hyx P hP hcard
  dsimp only at hh ⊢
  rw [← heq]
  exact hh

#print axioms mem_floor_real_block
#print axioms real_block_complements_ge_two
#print axioms real_block_composite_fraction
end GoldbachEvenClasses
