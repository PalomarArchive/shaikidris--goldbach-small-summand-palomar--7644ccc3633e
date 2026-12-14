module
public import GoldbachLimitExterior1
public import GoldbachLimitExterior2
public import GoldbachLimitExterior3
public import GoldbachLimitExterior4
@[expose] public section
namespace GoldbachLimit
open Goldbach

/-- The four checked trees cover the complement of the transition box in
the compact strip and prove the strict zero-density exponent margin. -/
theorem limiting_exterior_compact_margin (s ν : ℝ)
    (hs0 : (1:ℝ)/2 ≤ s) (hs1 : s ≤ 97/100)
    (hv0 : (1:ℝ)/50 ≤ ν) (hv1 : ν ≤ 63/200)
    (hout : s ≤ 69/100 ∨ 71/100 ≤ s ∨ ν ≤ 17/100 ∨ 18/100 ≤ ν) :
    0 < zeroDensityMargin (3/4) (63/100) s ν := by
  have h1 (h : s ≤ (69:ℝ)/100) : 0 < zeroDensityMargin (3/4) (63/100) s ν := by
    have hh := checkCertTreeF_sound (θ := 3/4) (d := ⟨1,4⟩) (u := ⟨63,100⟩)
      (by unfold QFrac.val; norm_num) (by norm_num) (by norm_num) (by norm_num)
      exteriorTree1 50 69 100 4 63 200
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exteriorTree1_valid s ν
      (by norm_num at *; linarith) (by norm_num at *; linarith)
      (by norm_num at *; linarith) (by norm_num at *; linarith)
    simpa [QFrac.val] using hh
  have h2 (h : (71:ℝ)/100 ≤ s) : 0 < zeroDensityMargin (3/4) (63/100) s ν := by
    have hh := checkCertTreeF_sound (θ := 3/4) (d := ⟨1,4⟩) (u := ⟨63,100⟩)
      (by unfold QFrac.val; norm_num) (by norm_num) (by norm_num) (by norm_num)
      exteriorTree2 71 97 100 4 63 200
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exteriorTree2_valid s ν
      (by norm_num at *; linarith) (by norm_num at *; linarith)
      (by norm_num at *; linarith) (by norm_num at *; linarith)
    simpa [QFrac.val] using hh
  by_cases hl : s ≤ 69/100
  · exact h1 hl
  by_cases hh : 71/100 ≤ s
  · exact h2 hh
  have hslo : (69:ℝ)/100 ≤ s := by linarith
  have hshi : s ≤ (71:ℝ)/100 := by linarith
  have hv : ν ≤ (17:ℝ)/100 ∨ (18:ℝ)/100 ≤ ν := by
    rcases hout with h | h | h | h <;> try linarith
    · exact Or.inl h
    · exact Or.inr h
  rcases hv with hv | hv
  · have hx := checkCertTreeF_sound (θ := 3/4) (d := ⟨1,4⟩) (u := ⟨63,100⟩)
      (by unfold QFrac.val; norm_num) (by norm_num) (by norm_num) (by norm_num)
      exteriorTree3 69 71 100 4 34 200
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exteriorTree3_valid s ν
      (by norm_num at *; linarith) (by norm_num at *; linarith)
      (by norm_num at *; linarith) (by norm_num at *; linarith)
    simpa [QFrac.val] using hx
  · have hx := checkCertTreeF_sound (θ := 3/4) (d := ⟨1,4⟩) (u := ⟨63,100⟩)
      (by unfold QFrac.val; norm_num) (by norm_num) (by norm_num) (by norm_num)
      exteriorTree4 69 71 100 36 63 200
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exteriorTree4_valid s ν
      (by norm_num at *; linarith) (by norm_num at *; linarith)
      (by norm_num at *; linarith) (by norm_num at *; linarith)
    simpa [QFrac.val] using hx

#print axioms limiting_exterior_compact_margin
end GoldbachLimit
