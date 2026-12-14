module
public import ConditionedCRT
public import ProgressionMaxError
@[expose] public section
namespace PrimeShifts
open Finset

theorem conditioned_reduced_residue_filter (P : Finset ℕ) (q W a b : ℕ)
    (hq : 0 < q) (hW : 0 < W) (hc : q.Coprime W)
    (ha : a < q) (hb : b < W) (hac : a.Coprime q) (hbc : b.Coprime W) :
    ∃ c : ℕ, c < q*W ∧ c.Coprime (q*W) ∧
      P.filter (fun p => p % q = a ∧ p % W = b) =
        P.filter (fun p => p % (q*W) = c) := by
  classical
  let c := Nat.chineseRemainder hc a b
  have hclt : (c:ℕ) < q*W := Nat.chineseRemainder_lt_mul hc a b hq.ne' hW.ne'
  have hcq : (c:ℕ).Coprime q := by
    change (c:ℕ).gcd q = 1
    rw [c.property.1.gcd_eq]
    exact hac
  have hcW : (c:ℕ).Coprime W := by
    change (c:ℕ).gcd W = 1
    rw [c.property.2.gcd_eq]
    exact hbc
  refine ⟨c,hclt,Nat.Coprime.mul_right hcq hcW,?_⟩
  ext p
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro hp
  have ha' : a % q = a := Nat.mod_eq_of_lt ha
  have hb' : b % W = b := Nat.mod_eq_of_lt hb
  have hc' : (c:ℕ) % (q*W) = c := Nat.mod_eq_of_lt hclt
  constructor
  · rintro ⟨hpq,hpW⟩
    have hqmod : p ≡ a [MOD q] := by change p%q = a%q; rw [ha']; exact hpq
    have hWmod : p ≡ b [MOD W] := by change p%W = b%W; rw [hb']; exact hpW
    have hprod := Nat.chineseRemainder_modEq_unique hc hqmod hWmod
    change p % (q*W) = (c:ℕ) % (q*W) at hprod
    simpa [hc'] using hprod
  · intro hpmod
    have hprod : p ≡ (c:ℕ) [MOD q*W] := by
      change p % (q*W) = (c:ℕ) % (q*W)
      simpa [hc'] using hpmod
    obtain ⟨hpq,hpW⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hc).mpr hprod
    have hqmod := hpq.trans c.property.1
    have hWmod := hpW.trans c.property.2
    constructor
    · change p%q = a%q at hqmod
      simpa [ha'] using hqmod
    · change p%W = b%W at hWmod
      simpa [hb'] using hWmod

/-- The actual conditioned residue error is controlled by the reduced-class
maximum at the product modulus, with the exact totient normalization. -/
theorem conditioned_prime_residue_error (P : Finset ℕ) (Y : ℝ) (q W a b : ℕ)
    (hq : 0 < q) (hW : 0 < W) (hc : q.Coprime W)
    (ha : a < q) (hb : b < W) (hac : a.Coprime q) (hbc : b.Coprime W) :
    |(Nat.totient W : ℝ) * logPrimeResidue (P.filter (fun p => p % W = b)) q a -
      Y / (Nat.totient q : ℝ)| ≤
      (Nat.totient W : ℝ) * maxReducedProgressionError P Y (q*W) := by
  classical
  obtain ⟨c,hclt,hcc,hfilter⟩ := conditioned_reduced_residue_filter P q W a b hq hW hc ha hb hac hbc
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
  have hn := conditioned_totient_normalization q W hq hW hc Y
  rw [hres, ← hn, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (reduced_progression_error_le_max P Y (q*W) c hclt hcc)
    (Nat.cast_nonneg _)

#print axioms conditioned_reduced_residue_filter
#print axioms conditioned_prime_residue_error
end PrimeShifts
