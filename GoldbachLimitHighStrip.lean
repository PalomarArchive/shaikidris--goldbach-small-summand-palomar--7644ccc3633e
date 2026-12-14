module
public import Goldbach.RectangleSoundness
@[expose] public section
namespace GoldbachLimit
open Goldbach

def limitingHighStrip : List (QFrac × ℕ × ℕ) := [
  (⟨9,442⟩, 18, 7),
  (⟨9,416⟩, 17, 7),
  (⟨25,1092⟩, 16, 7),
  (⟨3,130⟩, 16, 6),
  (⟨9,364⟩, 15, 6),
  (⟨9,338⟩, 14, 6),
  (⟨5,182⟩, 13, 6),
  (⟨3,104⟩, 13, 5),
  (⟨9,286⟩, 12, 5),
  (⟨25,728⟩, 11, 5),
  (⟨9,260⟩, 11, 4),
  (⟨1,26⟩, 10, 4),
  (⟨9,208⟩, 9, 4),
  (⟨25,546⟩, 8, 4),
  (⟨9,182⟩, 8, 3),
  (⟨3,52⟩, 7, 3),
  (⟨25,364⟩, 6, 3),
  (⟨9,130⟩, 6, 2),
  (⟨9,104⟩, 5, 2),
  (⟨3,26⟩, 4, 2),
  (⟨25,182⟩, 3, 2),
  (⟨9,52⟩, 3, 1),
  (⟨63,200⟩, 2, 1),
  (⟨315001,1000000⟩, 2, 1)
]

theorem limitingHighStrip_valid :
    checkHighStripF ⟨63,100⟩ ⟨1,4⟩ ⟨91,50⟩
      ⟨1,50⟩ ⟨63,200⟩ limitingHighStrip = true := by
  decide

theorem limiting_high_strip_witnesses :
    ∀ ν : ℝ, (1:ℝ)/50 ≤ ν → ν ≤ 63/200 →
      ∃ ku kd : ℕ, 1 ≤ ku ∧ ku ≤ 36 ∧ 1 ≤ kd ∧ kd ≤ 36 ∧
        (63:ℝ)/100 ≤ (ku:ℝ)*(91/50)*ν ∧
        (1:ℝ)/4 ≤ (kd:ℝ)*(91/50)*ν ∧
        ((ku+kd:ℕ):ℝ)*ν < 1 := by
  intro ν hlo hhi
  have h := checkHighStripF_sound (u := ⟨63,100⟩) (d := ⟨1,4⟩) (scale := ⟨91,50⟩)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    limitingHighStrip ⟨1,50⟩ ⟨63,200⟩ (by norm_num) (by norm_num) limitingHighStrip_valid ν
    (by unfold QFrac.val; norm_num; exact hlo)
    (by unfold QFrac.val; norm_num; exact hhi)
  simpa [QFrac.val] using h

#print axioms limitingHighStrip_valid
#print axioms limiting_high_strip_witnesses
end GoldbachLimit
