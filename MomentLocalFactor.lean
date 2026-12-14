module
public import MomentClassCoefficients
public import EulerZeroSource
public import Mathlib.Data.ZMod.Basic
@[expose] public section
namespace PrimeShifts
open Finset

/-- Nonzero shift residues in the finite field at p. -/
noncomputable def occupiedZMod {m : ℕ} (h : Fin m → ℤ) (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  (Finset.univ.image (fun i => (h i : ZMod p))).erase 0

/-- Source residues avoiding zero and every shifted zero. -/
noncomputable def allowedZMod {m : ℕ} (h : Fin m → ℤ) (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  Finset.univ.filter (fun x => x ≠ 0 ∧ ∀ i, x + (h i : ZMod p) ≠ 0)

/-- The locally forbidden source classes are zero and the negatives of the
occupied nonzero shift residues, including repeated residues. -/
theorem allowedZMod_complement {m : ℕ} (h : Fin m → ℤ) (p : ℕ) [NeZero p] :
    allowedZMod h p = Finset.univ \ insert 0 ((occupiedZMod h p).image Neg.neg) := by
  classical
  ext x
  simp only [allowedZMod, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_image,
    occupiedZMod, mem_erase]
  constructor
  · rintro ⟨hx,hshift⟩
    rintro (h0 | ⟨y,⟨hy,hmem⟩,hyx⟩)
    · exact hx h0
    · obtain ⟨i,hiy⟩ := hmem
      apply hshift i
      rw [hiy, ← hyx]
      simp
  · intro hnot
    constructor
    · intro hx
      exact hnot (Or.inl hx)
    · intro i hx
      apply hnot
      right
      refine ⟨(h i : ZMod p),⟨?_,⟨i,rfl⟩⟩,?_⟩
      · intro hz
        apply hnot
        left
        simpa [hz] using hx
      · exact (eq_neg_iff_add_eq_zero.mpr hx).symm

/-- Exact local allowed-residue count p−1−ν, with all collisions retained. -/
theorem allowedZMod_card {m : ℕ} (h : Fin m → ℤ) (p : ℕ) [NeZero p] :
    (allowedZMod h p).card = p - ((occupiedZMod h p).card+1) := by
  classical
  rw [allowedZMod_complement, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card]
  have hzero : (0 : ZMod p) ∉ (occupiedZMod h p).image Neg.neg := by
    intro hx
    obtain ⟨y,hy,hy0⟩ := mem_image.mp hx
    have : y = 0 := neg_eq_zero.mp hy0
    exact (Finset.mem_erase.mp hy).1 this
  have himg : ((occupiedZMod h p).image Neg.neg).card = (occupiedZMod h p).card :=
    Finset.card_image_of_injective _ neg_injective
  rw [Finset.card_insert_of_notMem hzero, himg]

/-- The ZMod occupied set is the cast image of the manuscript's integer
remainder set; in particular zero residues are handled identically. -/
theorem occupiedZMod_eq_cast_image {m : ℕ} (h : Fin m → ℤ) (p : ℕ) [NeZero p] :
    occupiedZMod h p = (occupiedNonzeroResidues h p).image (fun z : ℤ => (z : ZMod p)) := by
  classical
  ext z
  simp only [occupiedZMod, occupiedNonzeroResidues, shiftValues, mem_erase, mem_image, mem_univ,
    true_and]
  constructor
  · rintro ⟨hz,⟨i,hi⟩⟩
    refine ⟨h i % (p:ℤ), ⟨?_,⟨i,rfl⟩⟩, ?_⟩
    · intro heq
      apply hz
      rw [← hi, ← ZMod.intCast_mod (h i) p, heq]
      simp
    · rw [ZMod.intCast_mod]
      exact hi
  · rintro ⟨r,⟨hr,⟨i,hir⟩⟩,hrz⟩
    constructor
    · intro hz
      apply hr
      have hc : ((h i : ℤ) : ZMod p) = 0 := by
        rw [← ZMod.intCast_mod (h i) p, hir, hrz, hz]
      have hm := (ZMod.intCast_eq_intCast_iff' (h i) 0 p).mp (by simpa using hc)
      simpa [hir] using hm
    · refine ⟨i,?_⟩
      rw [← ZMod.intCast_mod (h i) p, hir]
      exact hrz

/-- The two presentations of occupied nonzero residues have the same
cardinality, including collisions among shift coordinates. -/
theorem occupiedZMod_card_eq {m : ℕ} (h : Fin m → ℤ) (p : ℕ) [NeZero p] :
    (occupiedZMod h p).card = (occupiedNonzeroResidues h p).card := by
  classical
  rw [occupiedZMod_eq_cast_image, Finset.card_image_iff.mpr]
  intro a ha b hb hab
  have ha' := (Finset.mem_erase.mp ha).2
  have hb' := (Finset.mem_erase.mp hb).2
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha'
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb'
  have hmod := (ZMod.intCast_eq_intCast_iff' (h i % (p:ℤ)) (h j % (p:ℤ)) p).mp hab
  simpa only [Int.emod_emod] using hmod

/-- The manuscript's singular Euler factor is exactly the local allowed
source-class density divided by the independent baseline. -/
theorem singular_factor_eq_allowed_density {m : ℕ} (h : Fin m → ℤ)
    (p : ℕ) (hp : p.Prime) :
    let _ : NeZero p := ⟨hp.ne_zero⟩
    singularPrimeFactor m h p =
      (((allowedZMod h p).card : ℂ) / (p:ℂ)) /
        (1 - 1/(p:ℂ))^((shiftValues h).card+1) := by
  classical
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hbound : (occupiedZMod h p).card+1 ≤ p := by
    have hc := Finset.card_le_univ (insert (0:ZMod p) ((occupiedZMod h p).image Neg.neg))
    rw [ZMod.card] at hc
    have hzero : (0 : ZMod p) ∉ (occupiedZMod h p).image Neg.neg := by
      intro hx
      obtain ⟨y,hy,hy0⟩ := mem_image.mp hx
      exact (mem_erase.mp hy).1 (neg_eq_zero.mp hy0)
    have himg : ((occupiedZMod h p).image Neg.neg).card = (occupiedZMod h p).card :=
      Finset.card_image_of_injective _ neg_injective
    rw [card_insert_of_notMem hzero, himg] at hc
    omega
  have hpz : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  unfold singularPrimeFactor
  simp only [hp, ↓reduceIte]
  rw [allowedZMod_card, Nat.cast_sub hbound, occupiedZMod_card_eq]
  push_cast
  congr 1
  field_simp

#print axioms singular_factor_eq_allowed_density
#print axioms occupiedZMod_card_eq
#print axioms occupiedZMod_eq_cast_image
#print axioms allowedZMod_complement
#print axioms allowedZMod_card
end PrimeShifts
