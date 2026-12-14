module
public import SmallRadiusPrimePartition
public import DensityOneLowerAssembly
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set

/-- Lower bounds on disjoint selected residue fibres add without counting
any missed source more than once. -/
theorem selected_fibres_lower_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (C : Finset β) (res : α → β) (miss : α → Prop)
    [DecidablePred miss] (w : α → ℝ) (a : ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p)
    (hclass : ∀ b ∈ C, a ≤ ∑ p ∈ P.filter (fun p => res p = b ∧ miss p), w p) :
    (C.card:ℝ)*a ≤ ∑ p ∈ P.filter miss, w p := by
  classical
  let Q := P.filter (fun p => miss p ∧ res p ∈ C)
  have hm : ∀ p ∈ Q, res p ∈ C := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2.2
  have hs := Finset.sum_fiberwise_of_maps_to hm w
  have hlocal : (C.card:ℝ)*a ≤
      ∑ b ∈ C, ∑ p ∈ Q.filter (fun p => res p = b), w p := by
    calc
      _ = ∑ _b ∈ C, a := by simp
      _ ≤ ∑ b ∈ C, ∑ p ∈ P.filter (fun p => res p = b ∧ miss p), w p :=
        Finset.sum_le_sum hclass
      _ = ∑ b ∈ C, ∑ p ∈ Q.filter (fun p => res p = b), w p := by
        apply Finset.sum_congr rfl
        intro b hb
        apply Finset.sum_congr
        · ext p
          simp only [Q, Finset.mem_filter]
          constructor
          · rintro ⟨hp, heq, hmiss⟩
            exact ⟨⟨hp,hmiss,heq ▸ hb⟩,heq⟩
          · rintro ⟨⟨hp,hmiss,_⟩,heq⟩
            exact ⟨hp,heq,hmiss⟩
        · intro p hp
          rfl
  rw [hs] at hlocal
  exact hlocal.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (by intro p hp; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2.1⟩)
    (by intro p hp _; exact hw p (Finset.mem_filter.mp hp).1))

/-- The same second/mixed gap and fourth-moment bound on each selected
class give a lower bound on the combined weight of missed sources. -/
theorem selected_classes_moment_obstruction {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (C : Finset β) (res : α → β) (miss : α → Prop) [DecidablePred miss]
    (w : α → ℝ) (z : β → α → ℝ) (hits : β → α → ℕ) (a b : ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (ha : 0 ≤ a) (hb : 0 < b)
    (hzero : ∀ c ∈ C, ∀ p ∈ P, res p = c → (hits c p = 0 ↔ miss p))
    (hgap : ∀ c ∈ C, a ≤
      (∑ p ∈ P.filter (fun p => res p = c), w p * (z c p)^2) -
      ∑ p ∈ P.filter (fun p => res p = c), w p * (hits c p : ℝ) * (z c p)^2)
    (hfourth : ∀ c ∈ C,
      (∑ p ∈ P.filter (fun p => res p = c), w p * (z c p)^4) ≤ b) :
    (C.card:ℝ)*(a^2/b) ≤ ∑ p ∈ P.filter miss, w p := by
  classical
  apply selected_fibres_lower_bound P C res miss w (a^2/b) hw
  intro c hc
  have he := weighted_zero_hits_of_moments (P.filter (fun p => res p = c)) w (z c) (hits c) a b
    (by intro p hp; exact hw p (Finset.mem_filter.mp hp).1) ha hb (hgap c hc) (hfourth c hc)
  have hs : (P.filter (fun p => res p = c)).filter (fun p => hits c p = 0) =
      P.filter (fun p => res p = c ∧ miss p) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp,heq⟩,hh⟩
      exact ⟨hp,heq,(hzero c hc p hp heq).mp hh⟩
    · rintro ⟨hp,heq,hm⟩
      exact ⟨⟨hp,heq⟩,(hzero c hc p hp heq).mpr hm⟩
  simpa only [hs] using he

#print axioms selected_fibres_lower_bound
#print axioms selected_classes_moment_obstruction
end PrimeShifts
