module
public import Mathlib
@[expose] public section
namespace GoldbachEvenClasses
open Finset

/-- A finite list can be padded to any requested size using a disjoint
finite supply, without losing any original entry. -/
theorem extend_with_disjoint_supply {α : Type*} [DecidableEq α]
    (P Q : Finset α) (m : ℕ) (hPQ : Disjoint P Q)
    (hP : P.card ≤ m) (hQ : m ≤ P.card + Q.card) :
    ∃ S : Finset α, P ⊆ S ∧ S ⊆ P ∪ Q ∧ S.card = m := by
  have hcard : m ≤ (P ∪ Q).card := by
    rw [Finset.card_union_of_disjoint hPQ]
    exact hQ
  exact Finset.exists_subsuperset_card_eq (Finset.subset_union_left) hP hcard

/-- Consecutive terms of a positive-step progression above H give a disjoint
supply of the requested cardinality. -/
theorem progression_padding_supply (H W r m : ℕ) (hW : 0 < W)
    (hr : r < W) :
    ∃ Q : Finset ℕ, Q.card = m ∧
      ∀ q ∈ Q, H < q ∧ q < H + (m+1)*W ∧ q % W = r := by
  classical
  let f : ℕ → ℕ := fun k => r + (H/W+1+k)*W
  let Q := (Finset.range m).image f
  have hinj : Function.Injective f := by
    intro x y hxy
    dsimp [f] at hxy
    have hmul : (H/W+1+x)*W = (H/W+1+y)*W := Nat.add_left_cancel hxy
    have hh := Nat.eq_of_mul_eq_mul_right hW hmul
    omega
  refine ⟨Q, ?_, ?_⟩
  · simp [Q, Finset.card_image_iff.mpr hinj.injOn]
  · intro q hq
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hq
    have hk' := Finset.mem_range.mp hk
    have hkm : (k+1)*W ≤ m*W := Nat.mul_le_mul_right W (by omega)
    have hpart : (H/W+1+k)*W ≤ (H/W+m)*W := Nat.mul_le_mul_right W (by omega)
    have hbase : H/W*W ≤ H := Nat.div_mul_le_self H W
    have hmod : H % W < W := Nat.mod_lt H hW
    have hdiv := Nat.mod_add_div H W
    dsimp [f]
    refine ⟨?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · simp [Nat.add_mod, Nat.mod_eq_of_lt hr]

/-- Pad bounded odd summands to exactly m offsets in the chosen even class.
Every new offset has complement congruent to one modulo W. -/
theorem pad_even_class_offsets (W H m : ℕ) [NeZero W] (hW : 2 ∣ W)
    (a : ZMod W) (ha : ZMod.castHom hW (ZMod 2) a = 0)
    (P : Finset ℕ) (hcard : P.card ≤ m)
    (hP : ∀ p ∈ P, p ≤ H ∧ p % 2 = 1 ∧ IsUnit (a-(p:ZMod W))) :
    ∃ S : Finset ℕ, P ⊆ S ∧ S.card = m ∧
      ∀ s ∈ S, s < H+(m+1)*W ∧ s % 2 = 1 ∧ IsUnit (a-(s:ZMod W)) := by
  classical
  let r := (a-1).val
  have hw : 0 < W := NeZero.pos W
  have hr : r < W := ZMod.val_lt _
  have hrcast : (r:ZMod W) = a-1 := ZMod.natCast_zmod_val _
  have hr2 : r % 2 = 1 := by
    have hh := congrArg (ZMod.castHom hW (ZMod 2)) hrcast
    have hneg : (-(1:ZMod 2)) = 1 := by decide
    rw [map_natCast, map_sub, ha, map_one, zero_sub, hneg] at hh
    have hv := congrArg ZMod.val hh
    simpa [ZMod.val_natCast, ZMod.val_one_eq_one_mod] using hv
  obtain ⟨Q,hQcard,hQ⟩ := progression_padding_supply H W r m hw hr
  have hdisj : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro x hxP hxQ
    have hp := (hP x hxP).1
    have hq := (hQ x hxQ).1
    omega
  obtain ⟨S,hPS,hSQ,hScard⟩ := extend_with_disjoint_supply P Q m hdisj hcard (by omega)
  refine ⟨S,hPS,hScard,?_⟩
  intro s hs
  have hs' := hSQ hs
  rcases Finset.mem_union.mp hs' with hp | hq
  · obtain ⟨hpH,hpodd,hpunit⟩ := hP s hp
    have hpos : 0 < (m+1)*W := Nat.mul_pos (by omega) hw
    exact ⟨by omega,hpodd,hpunit⟩
  · obtain ⟨hsH,hsbound,hsmod⟩ := hQ s hq
    have hsodd : s % 2 = 1 := by
      have heq := Nat.mod_mod_of_dvd s hW
      rw [hsmod,hr2] at heq
      exact heq.symm
    have hsr : (s:ZMod W) = (r:ZMod W) := by
      apply (ZMod.natCast_eq_natCast_iff' s r W).2
      simpa [Nat.mod_eq_of_lt hr] using hsmod
    have hu : IsUnit (a-(s:ZMod W)) := by
      rw [hsr, hrcast]
      simp
    exact ⟨hsbound,hsodd,hu⟩

#print axioms extend_with_disjoint_supply
#print axioms progression_padding_supply
#print axioms pad_even_class_offsets
end GoldbachEvenClasses
