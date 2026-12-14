module
public import MomentLocalFactor
@[expose] public section
namespace PrimeShifts
open Finset

/-- For arbitrary positive moduli, all source and shifted residues must be
units. This reduces to nonzero residues only at prime moduli. -/
noncomputable def unitAllowedZMod {m : ℕ} (h : Fin m → ℤ) (q : ℕ) [NeZero q] : Finset (ZMod q) :=
  Finset.univ.filter (fun x => IsUnit x ∧ ∀ i, IsUnit (x + (h i : ZMod q)))

/-- Chinese remaindering gives an exact product count of the simultaneously
admissible unit residue classes for coprime positive moduli. -/
theorem unitAllowedZMod_card_mul {m a b : ℕ} [NeZero a] [NeZero b]
    (h : Fin m → ℤ) (hab : a.Coprime b) :
    letI : NeZero (a*b) := ⟨mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
    (unitAllowedZMod h (a*b)).card = (unitAllowedZMod h a).card * (unitAllowedZMod h b).card := by
  classical
  letI : NeZero (a*b) := ⟨mul_ne_zero (NeZero.ne a) (NeZero.ne b)⟩
  let e := ZMod.chineseRemainder hab
  have hcompat (x : ZMod (a*b)) :
      x ∈ unitAllowedZMod h (a*b) ↔
        (e x).1 ∈ unitAllowedZMod h a ∧ (e x).2 ∈ unitAllowedZMod h b := by
    simp only [unitAllowedZMod, mem_filter, mem_univ, true_and]
    have hu (y : ZMod (a*b)) : IsUnit y ↔ IsUnit (e y).1 ∧ IsUnit (e y).2 := by
      rw [← isUnit_map_iff e, Prod.isUnit_iff]
    simp only [hu, map_add, map_intCast, Prod.fst_add, Prod.snd_add, Prod.fst_intCast,
      Prod.snd_intCast, forall_and]
    tauto
  have himage : (unitAllowedZMod h (a*b)).map e.toEquiv.toEmbedding =
      (unitAllowedZMod h a).product (unitAllowedZMod h b) := by
    ext y
    simp only [mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact Finset.mem_product.mpr ((hcompat x).mp hx)
    · intro hy
      refine ⟨e.symm y, (hcompat _).mpr ?_, ?_⟩
      · simpa using (Finset.mem_product.mp hy)
      · exact e.apply_symm_apply y
  have hc := congrArg Finset.card himage
  rw [Finset.card_map, Finset.product_eq_sprod, Finset.card_product] at hc
  exact hc

/-- At a prime modulus units are exactly the nonzero residues. -/
theorem unitAllowedZMod_prime {m p : ℕ} (h : Fin m → ℤ) (hp : p.Prime) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    unitAllowedZMod h p = allowedZMod h p := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : Fact p.Prime := ⟨hp⟩
  ext x
  simp only [unitAllowedZMod, allowedZMod, mem_filter, mem_univ, true_and]
  simp only [isUnit_iff_ne_zero]

#print axioms unitAllowedZMod_card_mul
#print axioms unitAllowedZMod_prime
end PrimeShifts
