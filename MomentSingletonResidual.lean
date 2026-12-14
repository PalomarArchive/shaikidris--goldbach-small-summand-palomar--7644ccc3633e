module
public import CorrelationKernelGrowth
@[expose] public section
namespace PrimeShifts
open Finset

noncomputable def singletonResidualKernel {m : ℕ} (h : Fin m → ℤ)
    (i : Fin m) (y : Fin m → ℝ) : ℂ :=
  ∏ U ∈ (shiftSubsetFamily h).erase {i},
    (∑ q ∈ U, (1+Complex.I*(y q:ℂ))) ^ (-((-1:ℤ)^U.card))

theorem singleton_mem_shiftSubsetFamily {m : ℕ} (h : Fin m → ℤ) (i : Fin m) :
    {i} ∈ shiftSubsetFamily h := by
  classical
  simp [shiftSubsetFamily]

theorem singletonResidualKernel_factor {m : ℕ} (h : Fin m → ℤ)
    (i : Fin m) (y : Fin m → ℝ) :
    repeatedCoordinateKernel h y =
      (1 + Complex.I * (y i : ℂ)) * singletonResidualKernel h i y := by
  classical
  unfold repeatedCoordinateKernel singletonResidualKernel
  have hmem := singleton_mem_shiftSubsetFamily h i
  rw [← Finset.mul_prod_erase _ _ hmem]
  simp

theorem singletonResidualKernel_ignores_coordinate {m : ℕ} (h : Fin m → ℤ)
    (i : Fin m) (hi : ∀ q, h q = h i → q = i)
    (y z : Fin m → ℝ) (hyz : ∀ q, q ≠ i → y q = z q) :
    singletonResidualKernel h i y = singletonResidualKernel h i z := by
  classical
  unfold singletonResidualKernel
  apply Finset.prod_congr rfl
  intro U hU
  have hnot : i ∉ U := by
    intro hiU
    have hn : U ≠ {i} := (Finset.mem_erase.mp hU).1
    have hm := (Finset.mem_erase.mp hU).2
    have hw : ∃ q ∈ U, ∀ r ∈ U, h r = h q := by
      simpa [shiftSubsetFamily] using hm
    obtain ⟨q,hq,hqall⟩ := hw
    apply hn
    ext r
    simp only [mem_singleton]
    constructor
    · intro hr
      apply hi
      exact (hqall r hr).trans (hqall i hiU).symm
    · intro hr
      subst r
      exact hiU
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  have hqi : q ≠ i := by intro heq; subst q; exact hnot hq
  rw [hyz q hqi]

/-- A left-only shift is a unique coordinate of the appended tuple. -/
theorem append_left_unique {j k : ℕ} (h : Fin j → ℤ) (g : Fin k → ℤ)
    (hh : Function.Injective h) (i : Fin j) (hn : ∀ q, g q ≠ h i) :
    ∀ q, Fin.append h g q = Fin.append h g (Fin.castAdd k i) → q = Fin.castAdd k i := by
  intro q hq
  induction q using Fin.addCases with
  | left a =>
    simp only [Fin.append_left] at hq
    exact congrArg (Fin.castAdd k) (hh hq)
  | right a =>
    simp only [Fin.append_left, Fin.append_right] at hq
    exact False.elim (hn a hq)

/-- A right-only shift is a unique coordinate of the appended tuple. -/
theorem append_right_unique {j k : ℕ} (h : Fin j → ℤ) (g : Fin k → ℤ)
    (hg : Function.Injective g) (i : Fin k) (hn : ∀ q, h q ≠ g i) :
    ∀ q, Fin.append h g q = Fin.append h g (Fin.natAdd j i) → q = Fin.natAdd j i := by
  intro q hq
  induction q using Fin.addCases with
  | left a =>
    simp only [Fin.append_left, Fin.append_right] at hq
    exact False.elim (hn a hq)
  | right a =>
    simp only [Fin.append_right] at hq
    exact congrArg (Fin.natAdd j) (hg hq)

#print axioms append_left_unique
#print axioms append_right_unique

#print axioms singletonResidualKernel_factor
#print axioms singletonResidualKernel_ignores_coordinate
end PrimeShifts
