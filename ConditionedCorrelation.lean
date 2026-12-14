module
public import ConditionedPrimeErrors
@[expose] public section
namespace PrimeShifts
open Finset

/-- Finite conditioned correlation transfer. The sum ranges only over
squarefree moduli coprime to W, and errors are measured at qW. -/
theorem conditioned_correlation_transfer {m : ℕ}
    (P Q : Finset ℕ) (T : Finset (Fin m → ℕ))
    (h : Fin m → ℤ) (F : (Fin m → ℕ) → ℝ) (Y M K η : ℝ) (W b : ℕ)
    (hW : 0 < W) (hb : b < W) (hbc : b.Coprime W)
    (hY : 0 < Y) (hM : 0 ≤ M) (hF : ∀ d ∈ T, |F d| ≤ M)
    (hQ : ∀ q ∈ Q, 0 < q ∧ q.Coprime W)
    (hT : ∀ d ∈ T, correlationModulus d ∈ Q ∧ ∀ i, Squarefree (d i))
    (hP : ∀ p ∈ P, p.Prime ∧ ∀ q ∈ Q, q < p)
    (hEval : |divisorDensity T h F - K| ≤ η) :
    |divisorCorrelation (P.filter (fun p => p % W = b)) T h F /
      (Y / (Nat.totient W : ℝ)) - K| ≤
      M * (∑ q ∈ Q, ((2 ^ m) ^ q.primeFactors.card : ℕ) *
        maxReducedProgressionError P Y (q*W)) / (Y / (Nat.totient W : ℝ)) + η := by
  classical
  have hphi : 0 < (Nat.totient W : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr hW)
  have hAP : ∀ q ∈ Q, ∀ a < q, a.Coprime q →
      |logPrimeResidue (P.filter (fun p => p % W = b)) q a -
        (Y / (Nat.totient W : ℝ)) / q.totient| ≤
          maxReducedProgressionError P Y (q*W) := by
    intro q hq a ha hac
    obtain ⟨c,hclt,hcc,hfilter⟩ := conditioned_reduced_residue_filter P q W a b
      (hQ q hq).1 hW (hQ q hq).2 ha hb hac hbc
    have hf : (P.filter (fun p => p % W = b)).filter (fun p => p % q = a) =
        P.filter (fun p => p % (q*W) = c) := by
      rw [← hfilter]
      ext p
      simp only [Finset.mem_filter]
      tauto
    have hres : logPrimeResidue (P.filter (fun p => p % W = b)) q a =
        logPrimeResidue P (q*W) c := by
      unfold logPrimeResidue
      rw [hf]
    have hnorm : (Y / (Nat.totient W : ℝ)) / q.totient = Y / (q*W).totient := by
      rw [Nat.totient_mul (hQ q hq).2, Nat.cast_mul]
      ring
    rw [hres, hnorm]
    exact reduced_progression_error_le_max P Y (q*W) c hclt hcc
  apply divisorCorrelation_transfer (P.filter (fun p => p % W = b)) Q T h F
    (Y / (Nat.totient W : ℝ)) M K η
    (fun q => maxReducedProgressionError P Y (q*W))
    (div_pos hY hphi) hM hF
    (fun q => maxReducedProgressionError_nonneg P Y (q*W))
    (fun q hq => (hQ q hq).1) hT ?_ hAP hEval
  intro p hp
  exact hP p (Finset.mem_filter.mp hp).1

#print axioms conditioned_correlation_transfer
end PrimeShifts
