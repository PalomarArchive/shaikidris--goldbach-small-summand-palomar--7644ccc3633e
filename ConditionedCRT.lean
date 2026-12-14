module
public import CorrelationCoprime
@[expose] public section
namespace PrimeShifts
open Finset

/-- If every divisor coordinate avoids W, then so does their LCM. -/
theorem correlationModulus_coprime_of_coordinates {m : ℕ}
    (d : Fin m → ℕ) (W : ℕ) (hd : ∀ i, (d i).Coprime W) :
    (correlationModulus d).Coprime W := by
  have hp : (∏ i, d i).Coprime W := Nat.Coprime.prod_left (fun i _ => hd i)
  exact hp.coprime_dvd_left (correlation_modulus_dvd_prod d)

/-- The unique CRT class induced by reduced classes modulo q and W is
itself reduced modulo qW and preserves both residues. -/
theorem conditioned_reduced_CRT (q W a b : ℕ)
    (hq : 0 < q) (hW : 0 < W) (hc : q.Coprime W)
    (ha : a.Coprime q) (hb : b.Coprime W) :
    ∃ c : ℕ, c < q*W ∧ c.Coprime (q*W) ∧ c ≡ a [MOD q] ∧ c ≡ b [MOD W] := by
  let c := Nat.chineseRemainder hc a b
  have hcq : (c:ℕ).Coprime q := by
    change (c:ℕ).gcd q = 1
    rw [c.property.1.gcd_eq]
    exact ha
  have hcW : (c:ℕ).Coprime W := by
    change (c:ℕ).gcd W = 1
    rw [c.property.2.gcd_eq]
    exact hb
  exact ⟨c, Nat.chineseRemainder_lt_mul hc a b hq.ne' hW.ne',
    Nat.Coprime.mul_right hcq hcW, c.property.1, c.property.2⟩

/-- Multiplying a reduced qW-class main term by φ(W) gives the q-class
main term, exactly, for coprime positive moduli. -/
theorem conditioned_totient_normalization (q W : ℕ)
    (hq : 0 < q) (hW : 0 < W) (hc : q.Coprime W) (Y : ℝ) :
    (Nat.totient W:ℝ) * (Y / (Nat.totient (q*W):ℝ)) = Y / (Nat.totient q:ℝ) := by
  have hphiW : (Nat.totient W:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (Nat.totient_pos.mpr hW))
  have hphiq : (Nat.totient q:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (Nat.totient_pos.mpr hq))
  rw [Nat.totient_mul hc, Nat.cast_mul]
  field_simp

/-- Conditioning on the W-class and on a q-residue is exactly one residue
class modulo qW, with no extra multiplicity. -/
theorem conditioned_residue_filter_eq (P : Finset ℕ) (q W a b : ℕ)
    (hq : 0 < q) (hW : 0 < W) (hc : q.Coprime W)
    (ha : a < q) (hb : b < W) :
    ∃ c : ℕ, c < q*W ∧
      P.filter (fun p => p % q = a ∧ p % W = b) =
        P.filter (fun p => p % (q*W) = c) := by
  classical
  let c := Nat.chineseRemainder hc a b
  have hclt : (c:ℕ) < q*W := Nat.chineseRemainder_lt_mul hc a b hq.ne' hW.ne'
  refine ⟨c,hclt,?_⟩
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

#print axioms conditioned_residue_filter_eq

#print axioms correlationModulus_coprime_of_coordinates
#print axioms conditioned_reduced_CRT
#print axioms conditioned_totient_normalization
end PrimeShifts
