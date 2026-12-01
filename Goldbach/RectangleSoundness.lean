module
public import Goldbach.Definitions
public import Mathlib.Tactic
@[expose] public section

/-!
# Closed-Rectangle Kernel-Decidable `QFrac` Soundness (G1-T7)

Uses unreduced `Int / Nat` fractions (`QFrac`) so Lean's kernel `decide` reduces
all 1,652 bisection leaves and 23 high-strip pieces without invoking `Rat`
normalization or `native_decide`.
-/

namespace Goldbach

/-- Unreduced fraction `num / den` for fast kernel `decide` arithmetic. -/
structure QFrac where
  num : ℤ
  den : ℕ

noncomputable def QFrac.val (q : QFrac) : ℝ := (q.num : ℝ) / (q.den : ℝ)

def QFrac.ofInt (n : ℤ) : QFrac := ⟨n, 1⟩

theorem QFrac.ofInt_den_pos (n : ℤ) : 0 < (QFrac.ofInt n).den := Nat.one_pos

def QFrac.add (a b : QFrac) : QFrac :=
  ⟨a.num * (b.den : ℤ) + b.num * (a.den : ℤ), a.den * b.den⟩

def QFrac.sub (a b : QFrac) : QFrac :=
  ⟨a.num * (b.den : ℤ) - b.num * (a.den : ℤ), a.den * b.den⟩

def QFrac.mul (a b : QFrac) : QFrac :=
  ⟨a.num * b.num, a.den * b.den⟩

def QFrac.le (a b : QFrac) : Bool :=
  decide (a.num * (b.den : ℤ) ≤ b.num * (a.den : ℤ))

def QFrac.lt (a b : QFrac) : Bool :=
  decide (a.num * (b.den : ℤ) < b.num * (a.den : ℤ))

def QFrac.min (a b : QFrac) : QFrac := if a.le b then a else b
def QFrac.max (a b : QFrac) : QFrac := if a.le b then b else a

theorem QFrac.val_ofInt (n : ℤ) : (QFrac.ofInt n).val = (n : ℝ) := by
  simp [QFrac.val, QFrac.ofInt]

theorem QFrac.val_add {a b : QFrac} (ha : 0 < a.den) (hb : 0 < b.den) :
    (a.add b).val = a.val + b.val := by
  unfold QFrac.val QFrac.add
  have ha' : (a.den : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt ha)
  have hb' : (b.den : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hb)
  push_cast; field_simp [ha', hb']

theorem QFrac.val_sub {a b : QFrac} (ha : 0 < a.den) (hb : 0 < b.den) :
    (a.sub b).val = a.val - b.val := by
  unfold QFrac.val QFrac.sub
  have ha' : (a.den : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt ha)
  have hb' : (b.den : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hb)
  push_cast; field_simp [ha', hb']

theorem QFrac.val_mul (a b : QFrac) :
    (a.mul b).val = a.val * b.val := by
  unfold QFrac.val QFrac.mul
  push_cast; ring

theorem QFrac.le_sound {a b : QFrac} (ha : 0 < a.den) (hb : 0 < b.den) (h : a.le b = true) :
    a.val ≤ b.val := by
  unfold QFrac.le at h
  rw [decide_eq_true_eq] at h
  have ha' : (0 : ℝ) < (a.den : ℝ) := by exact_mod_cast ha
  have hb' : (0 : ℝ) < (b.den : ℝ) := by exact_mod_cast hb
  unfold QFrac.val
  rw [div_le_div_iff₀ ha' hb']
  exact_mod_cast h

theorem QFrac.le_false_sound {a b : QFrac} (ha : 0 < a.den) (hb : 0 < b.den) (h : a.le b = false) :
    b.val ≤ a.val := by
  unfold QFrac.le at h
  rw [decide_eq_false_iff_not] at h
  have hlt : b.num * (a.den : ℤ) < a.num * (b.den : ℤ) := lt_of_not_ge h
  have ha' : (0 : ℝ) < (a.den : ℝ) := by exact_mod_cast ha
  have hb' : (0 : ℝ) < (b.den : ℝ) := by exact_mod_cast hb
  unfold QFrac.val
  rw [div_le_div_iff₀ hb' ha']
  exact_mod_cast le_of_lt hlt

theorem QFrac.lt_sound {a b : QFrac} (ha : 0 < a.den) (hb : 0 < b.den) (h : a.lt b = true) :
    a.val < b.val := by
  unfold QFrac.lt at h
  rw [decide_eq_true_eq] at h
  have ha' : (0 : ℝ) < (a.den : ℝ) := by exact_mod_cast ha
  have hb' : (0 : ℝ) < (b.den : ℝ) := by exact_mod_cast hb
  unfold QFrac.val
  rw [div_lt_div_iff₀ ha' hb']
  exact_mod_cast h

theorem QFrac.val_min {a b : QFrac} (ha : 0 < a.den) (hb : 0 < b.den) :
    (a.min b).val = Min.min a.val b.val := by
  unfold QFrac.min
  cases h : a.le b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (min_eq_right (QFrac.le_false_sound ha hb h)).symm
  · simp only [↓reduceIte]
    exact (min_eq_left (QFrac.le_sound ha hb h)).symm

theorem QFrac.val_max {a b : QFrac} (ha : 0 < a.den) (hb : 0 < b.den) :
    (a.max b).val = Max.max a.val b.val := by
  unfold QFrac.max
  cases h : a.le b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (max_eq_left (QFrac.le_false_sound ha hb h)).symm
  · simp only [↓reduceIte]
    exact (max_eq_right (QFrac.le_sound ha hb h)).symm

theorem QFrac.min_den_pos {a b : QFrac} (ha : 0 < a.den) (hb : 0 < b.den) :
    0 < (a.min b).den := by
  unfold QFrac.min; split_ifs <;> assumption

theorem QFrac.max_den_pos {a b : QFrac} (ha : 0 < a.den) (hb : 0 < b.den) :
    0 < (a.max b).den := by
  unfold QFrac.max; split_ifs <;> assumption

/-- Upper bound for `c * ν` on `ν ∈ [lo, hi]` using `QFrac`. -/
def upperProductF (c lo hi : QFrac) : QFrac :=
  if 0 ≤ c.num then c.mul hi else c.mul lo

theorem upperProductF_den_pos {c lo hi : QFrac} (hc : 0 < c.den) (hlo : 0 < lo.den) (hhi : 0 < hi.den) :
    0 < (upperProductF c lo hi).den := by
  unfold upperProductF; split_ifs <;> exact Nat.mul_pos hc ‹_›

theorem upperProductF_sound {c lo hi : QFrac} {ν : ℝ}
    (hc : 0 < c.den) (_hlo_d : 0 < lo.den) (_hhi_d : 0 < hi.den)
    (hlo : lo.val ≤ ν) (hhi : ν ≤ hi.val) :
    c.val * ν ≤ (upperProductF c lo hi).val := by
  unfold upperProductF
  have hc_d : (0 : ℝ) < (c.den : ℝ) := by exact_mod_cast hc
  split_ifs with hcn
  · rw [QFrac.val_mul]
    have hc_nn : 0 ≤ c.val := div_nonneg (by exact_mod_cast hcn) (le_of_lt hc_d)
    exact mul_le_mul_of_nonneg_left hhi hc_nn
  · rw [QFrac.val_mul]
    have hc_np : c.val ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (by exact_mod_cast le_of_lt (lt_of_not_ge hcn)) (le_of_lt hc_d)
    exact mul_le_mul_of_nonpos_left hlo hc_np

/-- Helper: `List.foldl (fun acc x => min acc (g x)) a l ≤ a`. -/
theorem foldl_min_le_init {α : Type*} (g : α → ℝ) (a : ℝ) (l : List α) :
    l.foldl (fun acc x => min acc (g x)) a ≤ a := by
  induction l generalizing a with
  | nil => exact le_refl a
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact le_trans (ih (min a (g x))) (min_le_left a (g x))

/-- Helper: if `x ∈ l`, then `List.foldl (fun acc y => min acc (g y)) a l ≤ g x`. -/
theorem foldl_min_le_mem {α : Type*} (g : α → ℝ) (a : ℝ) {l : List α} {x : α} (hx : x ∈ l) :
    l.foldl (fun acc y => min acc (g y)) a ≤ g x := by
  induction l generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_trans (foldl_min_le_init g (min a (g x)) ys) (min_le_right a (g x))
    · exact ih (min a (g y)) hmem

theorem zeroDensityCount_le_init (τ s ν : ℝ) :
    zeroDensityCount τ s ν ≤ τ := by
  unfold zeroDensityCount
  exact foldl_min_le_init (fun k : ℕ =>
    let kr : ℝ := (k : ℝ)
    let off := min (τ + kr * (1 - 2 * s) * ν)
      (min (τ + kr * (4 - 6 * s) * ν)
        (max (kr * ((18 : ℝ) / 5 - 4 * s) * ν) (τ + kr * ((12 : ℝ) / 5 - 4 * s) * ν)))
    max (kr * (2 * (1 - s) * ν)) off) τ (List.range' 1 36)

/-- Single-power `k ∈ {1, …, 36}` `QFrac` upper bound on `zeroDensityCount τ s ν`. -/
def countAtKF (τ : QFrac) (slo : ℤ) (sDen : ℕ) (lo hi : ℤ) (vDen : ℕ) (k : ℕ) : QFrac :=
  let loF : QFrac := ⟨lo, vDen⟩
  let hiF : QFrac := ⟨hi, vDen⟩
  let kf : QFrac := QFrac.ofInt (k : ℤ)
  let cMV : QFrac := ⟨(sDen : ℤ) - 2 * slo, sDen⟩
  let cHux : QFrac := ⟨4 * (sDen : ℤ) - 6 * slo, sDen⟩
  let cGML : QFrac := ⟨18 * (sDen : ℤ) - 20 * slo, 5 * sDen⟩
  let cGMH : QFrac := ⟨12 * (sDen : ℤ) - 20 * slo, 5 * sDen⟩
  let cDiag : QFrac := ⟨2 * ((sDen : ℤ) - slo), sDen⟩
  let diag := kf.mul (cDiag.mul hiF)
  let tMV := τ.add (kf.mul (upperProductF cMV loF hiF))
  let tHux := τ.add (kf.mul (upperProductF cHux loF hiF))
  let tGML := kf.mul (upperProductF cGML loF hiF)
  let tGMH := τ.add (kf.mul (upperProductF cGMH loF hiF))
  let off := tMV.min (tHux.min (tGML.max tGMH))
  diag.max off

theorem countAtKF_den_pos {τ : QFrac} {slo lo hi : ℤ} {sDen vDen k : ℕ}
    (hτ : 0 < τ.den) (hsD : 0 < sDen) (hvD : 0 < vDen) :
    0 < (countAtKF τ slo sDen lo hi vDen k).den := by
  unfold countAtKF
  have h5s : 0 < 5 * sDen := Nat.mul_pos (by norm_num) hsD
  have h1 : 0 < (upperProductF ⟨(sDen : ℤ) - 2 * slo, sDen⟩ ⟨lo, vDen⟩ ⟨hi, vDen⟩).den :=
    upperProductF_den_pos hsD hvD hvD
  have h2 : 0 < (upperProductF ⟨4 * (sDen : ℤ) - 6 * slo, sDen⟩ ⟨lo, vDen⟩ ⟨hi, vDen⟩).den :=
    upperProductF_den_pos hsD hvD hvD
  have h3 : 0 < (upperProductF ⟨18 * (sDen : ℤ) - 20 * slo, 5 * sDen⟩ ⟨lo, vDen⟩ ⟨hi, vDen⟩).den :=
    upperProductF_den_pos h5s hvD hvD
  have h4 : 0 < (upperProductF ⟨12 * (sDen : ℤ) - 20 * slo, 5 * sDen⟩ ⟨lo, vDen⟩ ⟨hi, vDen⟩).den :=
    upperProductF_den_pos h5s hvD hvD
  have hk_d : 0 < (QFrac.ofInt (k : ℤ)).den := QFrac.ofInt_den_pos _
  apply QFrac.max_den_pos
  · exact Nat.mul_pos hk_d (Nat.mul_pos hsD hvD)
  · apply QFrac.min_den_pos
    · exact Nat.mul_pos hτ (Nat.mul_pos hk_d h1)
    · apply QFrac.min_den_pos
      · exact Nat.mul_pos hτ (Nat.mul_pos hk_d h2)
      · apply QFrac.max_den_pos
        · exact Nat.mul_pos hk_d h3
        · exact Nat.mul_pos hτ (Nat.mul_pos hk_d h4)

theorem zeroDensityCount_le_countAtKF {τ : QFrac} {slo lo hi : ℤ} {sDen vDen k : ℕ} {s ν : ℝ}
    (hτ : 0 < τ.den) (hsD : 0 < sDen) (hvD : 0 < vDen)
    (hk1 : 1 ≤ k) (hk36 : k ≤ 36) (hslo1 : slo ≤ (sDen : ℤ))
    (hs : (slo : ℝ) / (sDen : ℝ) ≤ s) (hlo0 : 0 ≤ lo)
    (hlo : (lo : ℝ) / (vDen : ℝ) ≤ ν) (hhi : ν ≤ (hi : ℝ) / (vDen : ℝ)) :
    zeroDensityCount τ.val s ν ≤ (countAtKF τ slo sDen lo hi vDen k).val := by
  have hmem : k ∈ List.range' 1 36 := by
    rw [List.mem_range']; exact ⟨k - 1, by omega, by omega⟩
  unfold zeroDensityCount
  have hfold := foldl_min_le_mem
    (fun k : ℕ =>
      let kr : ℝ := (k : ℝ)
      let off := min (τ.val + kr * (1 - 2 * s) * ν)
        (min (τ.val + kr * (4 - 6 * s) * ν)
          (max (kr * ((18 : ℝ) / 5 - 4 * s) * ν) (τ.val + kr * ((12 : ℝ) / 5 - 4 * s) * ν)))
      max (kr * (2 * (1 - s) * ν)) off)
    τ.val hmem
  refine le_trans hfold ?_
  have hsD_pos : (0 : ℝ) < (sDen : ℝ) := by exact_mod_cast hsD
  have hvD_pos : (0 : ℝ) < (vDen : ℝ) := by exact_mod_cast hvD
  have h5s : 0 < 5 * sDen := Nat.mul_pos (by norm_num) hsD
  have hν_nn : 0 ≤ ν := le_trans (div_nonneg (by exact_mod_cast hlo0) (le_of_lt hvD_pos)) hlo
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  unfold countAtKF
  have hup1 : 0 < (upperProductF ⟨(sDen : ℤ) - 2 * slo, sDen⟩ ⟨lo, vDen⟩ ⟨hi, vDen⟩).den :=
    upperProductF_den_pos hsD hvD hvD
  have hup2 : 0 < (upperProductF ⟨4 * (sDen : ℤ) - 6 * slo, sDen⟩ ⟨lo, vDen⟩ ⟨hi, vDen⟩).den :=
    upperProductF_den_pos hsD hvD hvD
  have hup3 : 0 < (upperProductF ⟨18 * (sDen : ℤ) - 20 * slo, 5 * sDen⟩ ⟨lo, vDen⟩ ⟨hi, vDen⟩).den :=
    upperProductF_den_pos h5s hvD hvD
  have hup4 : 0 < (upperProductF ⟨12 * (sDen : ℤ) - 20 * slo, 5 * sDen⟩ ⟨lo, vDen⟩ ⟨hi, vDen⟩).den :=
    upperProductF_den_pos h5s hvD hvD
  have hk_d : 0 < (QFrac.ofInt (k : ℤ)).den := QFrac.ofInt_den_pos _
  rw [QFrac.val_max (Nat.mul_pos hk_d (Nat.mul_pos hsD hvD))
      (QFrac.min_den_pos (Nat.mul_pos hτ (Nat.mul_pos hk_d hup1))
        (QFrac.min_den_pos (Nat.mul_pos hτ (Nat.mul_pos hk_d hup2))
          (QFrac.max_den_pos (Nat.mul_pos hk_d hup3)
            (Nat.mul_pos hτ (Nat.mul_pos hk_d hup4))))),
    QFrac.val_min (Nat.mul_pos hτ (Nat.mul_pos hk_d hup1))
      (QFrac.min_den_pos (Nat.mul_pos hτ (Nat.mul_pos hk_d hup2))
        (QFrac.max_den_pos (Nat.mul_pos hk_d hup3)
          (Nat.mul_pos hτ (Nat.mul_pos hk_d hup4)))),
    QFrac.val_min (Nat.mul_pos hτ (Nat.mul_pos hk_d hup2))
      (QFrac.max_den_pos (Nat.mul_pos hk_d hup3)
        (Nat.mul_pos hτ (Nat.mul_pos hk_d hup4))),
    QFrac.val_max (Nat.mul_pos hk_d hup3)
      (Nat.mul_pos hτ (Nat.mul_pos hk_d hup4)),
    QFrac.val_add hτ (Nat.mul_pos hk_d hup1),
    QFrac.val_add hτ (Nat.mul_pos hk_d hup2),
    QFrac.val_add hτ (Nat.mul_pos hk_d hup4),
    QFrac.val_mul, QFrac.val_mul, QFrac.val_mul, QFrac.val_mul, QFrac.val_mul, QFrac.val_mul,
    QFrac.val_ofInt]
  have hstep : ∀ cF : QFrac, ∀ cR : ℝ, 0 < cF.den → cR ≤ cF.val →
      (k : ℝ) * cR * ν ≤ ((k : ℤ) : ℝ) * (upperProductF cF ⟨lo, vDen⟩ ⟨hi, vDen⟩).val := by
    intro cF cR hcD hc
    have hk_eq : ((k : ℤ) : ℝ) = (k : ℝ) := by push_cast; rfl
    rw [hk_eq]
    calc (k : ℝ) * cR * ν = (k : ℝ) * (cR * ν) := by ring
      _ ≤ (k : ℝ) * (cF.val * ν) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hν_nn) hk_nn
      _ ≤ (k : ℝ) * (upperProductF cF ⟨lo, vDen⟩ ⟨hi, vDen⟩).val :=
          mul_le_mul_of_nonneg_left (upperProductF_sound hcD hvD hvD hlo hhi) hk_nn
  apply max_le_max
  · have hk_eq : ((k : ℤ) : ℝ) = (k : ℝ) := by push_cast; rfl
    rw [hk_eq]
    apply mul_le_mul_of_nonneg_left _ hk_nn
    have hdiag_eq : (QFrac.mk (2 * ((sDen : ℤ) - slo)) sDen).val = 2 * (1 - (slo : ℝ) / (sDen : ℝ)) := by
      unfold QFrac.val; push_cast; field_simp [ne_of_gt hsD_pos]
    rw [hdiag_eq]
    have h1 : 2 * (1 - s) ≤ 2 * (1 - (slo : ℝ) / (sDen : ℝ)) := by linarith
    have h2 : 2 * (1 - s) * ν ≤ 2 * (1 - (slo : ℝ) / (sDen : ℝ)) * ν := mul_le_mul_of_nonneg_right h1 hν_nn
    have hslo_le1 : (slo : ℝ) / (sDen : ℝ) ≤ 1 := (div_le_one hsD_pos).mpr (by exact_mod_cast hslo1)
    have h3 : 2 * (1 - (slo : ℝ) / (sDen : ℝ)) * ν ≤ 2 * (1 - (slo : ℝ) / (sDen : ℝ)) * (QFrac.mk hi vDen).val :=
      mul_le_mul_of_nonneg_left hhi (by linarith)
    linarith
  · apply min_le_min
    · exact add_le_add (le_refl _) (hstep ⟨(sDen : ℤ) - 2 * slo, sDen⟩ (1 - 2 * s) hsD (by
        unfold QFrac.val; push_cast; rw [sub_div, div_self (ne_of_gt hsD_pos), mul_div_assoc]; linarith))
    · apply min_le_min
      · exact add_le_add (le_refl _) (hstep ⟨4 * (sDen : ℤ) - 6 * slo, sDen⟩ (4 - 6 * s) hsD (by
          unfold QFrac.val; push_cast; rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt hsD_pos), mul_div_assoc]; linarith))
      · apply max_le_max
        · exact hstep ⟨18 * (sDen : ℤ) - 20 * slo, 5 * sDen⟩ ((18 : ℝ) / 5 - 4 * s) h5s (by
            unfold QFrac.val; push_cast
            have : (18 * (sDen : ℝ) - 20 * (slo : ℝ)) / (5 * (sDen : ℝ)) =
                (18 : ℝ) / 5 - 4 * ((slo : ℝ) / (sDen : ℝ)) := by field_simp [ne_of_gt hsD_pos]; ring
            linarith)
        · exact add_le_add (le_refl _) (hstep ⟨12 * (sDen : ℤ) - 20 * slo, 5 * sDen⟩ ((12 : ℝ) / 5 - 4 * s) h5s (by
            unfold QFrac.val; push_cast
            have : (12 * (sDen : ℝ) - 20 * (slo : ℝ)) / (5 * (sDen : ℝ)) =
                (12 : ℝ) / 5 - 4 * ((slo : ℝ) / (sDen : ℝ)) := by field_simp [ne_of_gt hsD_pos]; ring
            linarith))

/-- Global fixed-conductor `QFrac` upper bound at `slo / sDen` (with `slo ≤ sDen`). -/
def globalBoundF (u : QFrac) (slo : ℤ) (sDen : ℕ) : QFrac :=
  let b1 : QFrac := ⟨12, 5⟩
  let b2 : QFrac := ⟨3 * (sDen : ℤ), (2 * (sDen : ℤ) - slo).toNat⟩
  let oneMinusS : QFrac := ⟨(sDen : ℤ) - slo, sDen⟩
  (b1.min b2).mul (u.mul oneMinusS)

theorem globalBoundF_den_pos {u : QFrac} {slo : ℤ} {sDen : ℕ}
    (hu : 0 < u.den) (hsD : 0 < sDen) (hslo1 : slo ≤ (sDen : ℤ)) :
    0 < (globalBoundF u slo sDen).den := by
  unfold globalBoundF
  have hb2 : 0 < (2 * (sDen : ℤ) - slo).toNat := by omega
  exact Nat.mul_pos (QFrac.min_den_pos (by norm_num) hb2) (Nat.mul_pos hu hsD)

theorem zeroDensityGlobal_le_globalBoundF {u : QFrac} {slo : ℤ} {sDen : ℕ} {s : ℝ}
    (hu_d : 0 < u.den) (hu0 : 0 ≤ u.num) (hsD : 0 < sDen) (hslo1 : slo ≤ (sDen : ℤ))
    (hs : (slo : ℝ) / (sDen : ℝ) ≤ s) (hs1 : s ≤ 1) :
    zeroDensityGlobal u.val s ≤ (globalBoundF u slo sDen).val := by
  unfold zeroDensityGlobal globalBoundF
  have hsD_pos : (0 : ℝ) < (sDen : ℝ) := by exact_mod_cast hsD
  have hb2_pos : 0 < (2 * (sDen : ℤ) - slo).toNat := by omega
  rw [QFrac.val_mul, QFrac.val_mul, QFrac.val_min (by norm_num) hb2_pos]
  have hu_nn : 0 ≤ u.val := div_nonneg (by exact_mod_cast hu0) (Nat.cast_nonneg _)
  have hslo_r : (slo : ℝ) / (sDen : ℝ) ≤ 1 := (div_le_one hsD_pos).mpr (by exact_mod_cast hslo1)
  have hb1_eq : (QFrac.mk 12 5).val = (12 : ℝ) / 5 := by unfold QFrac.val; push_cast; rfl
  have hb2_eq : (QFrac.mk (3 * (sDen : ℤ)) (2 * (sDen : ℤ) - slo).toNat).val =
      3 / (2 - (slo : ℝ) / (sDen : ℝ)) := by
    unfold QFrac.val
    have hto : ((2 * (sDen : ℤ) - slo).toNat : ℝ) = 2 * (sDen : ℝ) - (slo : ℝ) := by
      have : ((2 * (sDen : ℤ) - slo).toNat : ℤ) = 2 * (sDen : ℤ) - slo := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [hto]; push_cast
    have hne : 2 - (slo : ℝ) / (sDen : ℝ) ≠ 0 := by linarith
    have hne2 : 2 * (sDen : ℝ) - (slo : ℝ) ≠ 0 := by
      have : (slo : ℝ) ≤ (sDen : ℝ) := by exact_mod_cast hslo1
      linarith
    field_simp [ne_of_gt hsD_pos, hne, hne2]
  have h1s_eq : (QFrac.mk ((sDen : ℤ) - slo) sDen).val = 1 - (slo : ℝ) / (sDen : ℝ) := by
    unfold QFrac.val; push_cast; rw [sub_div, div_self (ne_of_gt hsD_pos)]
  rw [hb1_eq, hb2_eq, h1s_eq]
  have h2s_pos : 0 < 2 - s := by linarith
  have h2slo_pos : 0 < 2 - (slo : ℝ) / (sDen : ℝ) := by linarith
  have h1s_nn : 0 ≤ 1 - s := by linarith
  have h1slo_nn : 0 ≤ 1 - (slo : ℝ) / (sDen : ℝ) := by linarith
  have hpart1 : (12 : ℝ) / 5 * (1 - s) ≤ (12 : ℝ) / 5 * (1 - (slo : ℝ) / (sDen : ℝ)) := by linarith
  have hpart2 : 3 / (2 - s) * (1 - s) ≤ 3 / (2 - (slo : ℝ) / (sDen : ℝ)) * (1 - (slo : ℝ) / (sDen : ℝ)) := by
    have h1 : (1 - s) / (2 - s) = 1 - 1 / (2 - s) := by field_simp [ne_of_gt h2s_pos]; ring
    have h2 : (1 - (slo : ℝ) / (sDen : ℝ)) / (2 - (slo : ℝ) / (sDen : ℝ)) =
        1 - 1 / (2 - (slo : ℝ) / (sDen : ℝ)) := by
      set x : ℝ := (slo : ℝ) / (sDen : ℝ)
      have hx : 2 - x ≠ 0 := ne_of_gt h2slo_pos
      field_simp [hx]; ring
    have hinv : 1 / (2 - (slo : ℝ) / (sDen : ℝ)) ≤ 1 / (2 - s) :=
      div_le_div_of_nonneg_left (by norm_num) h2s_pos (by linarith)
    have hfrac : (1 - s) / (2 - s) ≤ (1 - (slo : ℝ) / (sDen : ℝ)) / (2 - (slo : ℝ) / (sDen : ℝ)) := by linarith
    have hl : 3 / (2 - s) * (1 - s) = 3 * ((1 - s) / (2 - s)) := by ring
    have hr : 3 / (2 - (slo : ℝ) / (sDen : ℝ)) * (1 - (slo : ℝ) / (sDen : ℝ)) =
        3 * ((1 - (slo : ℝ) / (sDen : ℝ)) / (2 - (slo : ℝ) / (sDen : ℝ))) := by ring
    linarith
  have hmin_le : min ((12 : ℝ) / 5) (3 / (2 - s)) * (1 - s) ≤
      min ((12 : ℝ) / 5) (3 / (2 - (slo : ℝ) / (sDen : ℝ))) * (1 - (slo : ℝ) / (sDen : ℝ)) := by
    rw [min_mul_of_nonneg _ _ h1s_nn, min_mul_of_nonneg _ _ h1slo_nn]
    exact min_le_min hpart1 hpart2
  have hmul := mul_le_mul_of_nonneg_left hmin_le hu_nn
  linarith

def nBoundF (u : QFrac) (slo : ℤ) (sDen : ℕ) (lo hi : ℤ) (vDen : ℕ) (code : ℕ) : QFrac :=
  if code = 0 then globalBoundF u slo sDen
  else if code ≤ 36 then countAtKF u slo sDen lo hi vDen code
  else u

def mBoundF (d : QFrac) (slo : ℤ) (sDen : ℕ) (lo hi : ℤ) (vDen : ℕ) (nVal : QFrac) (code : ℕ) : QFrac :=
  if code = 0 then nVal
  else if code ≤ 36 then countAtKF d slo sDen lo hi vDen code
  else d

theorem nBoundF_den_pos {u : QFrac} {slo lo hi : ℤ} {sDen vDen code : ℕ}
    (hu : 0 < u.den) (hsD : 0 < sDen) (hvD : 0 < vDen) (hslo1 : slo ≤ (sDen : ℤ)) :
    0 < (nBoundF u slo sDen lo hi vDen code).den := by
  unfold nBoundF
  split_ifs
  · exact globalBoundF_den_pos hu hsD hslo1
  · exact countAtKF_den_pos hu hsD hvD
  · exact hu

theorem mBoundF_den_pos {d nVal : QFrac} {slo lo hi : ℤ} {sDen vDen code : ℕ}
    (hd : 0 < d.den) (hn : 0 < nVal.den) (hsD : 0 < sDen) (hvD : 0 < vDen) :
    0 < (mBoundF d slo sDen lo hi vDen nVal code).den := by
  unfold mBoundF
  split_ifs
  · exact hn
  · exact countAtKF_den_pos hd hsD hvD
  · exact hd

/-- Binary bisection certificate tree. -/
inductive CertTree where
  | leaf (kn km : ℕ) : CertTree
  | splitS (left right : CertTree) : CertTree
  | splitV (left right : CertTree) : CertTree

/-- Pure `Int`/`Nat` kernel-decidable checker for `CertTree`. -/
def checkCertTreeF (d u : QFrac) : CertTree → ℤ → ℤ → ℕ → ℤ → ℤ → ℕ → Bool
  | .leaf kn km, slo, shi, sDen, lo, hi, vDen =>
      let nVal := nBoundF u slo sDen lo hi vDen kn
      let mVal := mBoundF d slo sDen lo hi vDen nVal km
      let lhs := QFrac.add nVal mVal
      let rhs : QFrac := ⟨2 * ((sDen : ℤ) - shi), sDen⟩
      lhs.lt rhs
  | .splitS l r, slo, shi, sDen, lo, hi, vDen =>
      let mid := slo + shi
      let sDen' := 2 * sDen
      checkCertTreeF d u l (2 * slo) mid sDen' lo hi vDen &&
      checkCertTreeF d u r mid (2 * shi) sDen' lo hi vDen
  | .splitV l r, slo, shi, sDen, lo, hi, vDen =>
      let mid := lo + hi
      let vDen' := 2 * vDen
      checkCertTreeF d u l slo shi sDen (2 * lo) mid vDen' &&
      checkCertTreeF d u r slo shi sDen mid (2 * hi) vDen'

theorem checkCertTreeF_sound {θ : ℝ} {d u : QFrac}
    (hd_eq : d.val = 1 - θ) (hd_pos : 0 < d.den) (hu_pos : 0 < u.den) (hu0 : 0 ≤ u.num) :
    ∀ (t : CertTree) (slo shi : ℤ) (sDen : ℕ) (lo hi : ℤ) (vDen : ℕ),
      0 < sDen → 0 < vDen → shi ≤ (sDen : ℤ) → 0 ≤ lo →
      checkCertTreeF d u t slo shi sDen lo hi vDen = true →
      ∀ s ν : ℝ,
        (slo : ℝ) / (sDen : ℝ) ≤ s → s ≤ (shi : ℝ) / (sDen : ℝ) →
        (lo : ℝ) / (vDen : ℝ) ≤ ν → ν ≤ (hi : ℝ) / (vDen : ℝ) →
        0 < zeroDensityMargin θ u.val s ν := by
  intro t
  induction t with
  | leaf kn km =>
    intro slo shi sDen lo hi vDen hsD hvD hshi1 hlo0 hchk s ν hsl hsh hvl hvh
    simp only [checkCertTreeF] at hchk
    have hsD_pos : (0 : ℝ) < (sDen : ℝ) := by exact_mod_cast hsD
    have hslo_le_shi : slo ≤ shi := by
      have : (slo : ℝ) / (sDen : ℝ) ≤ (shi : ℝ) / (sDen : ℝ) := le_trans hsl hsh
      have h1 : (slo : ℝ) ≤ (shi : ℝ) := (div_le_div_iff_of_pos_right hsD_pos).mp this
      exact_mod_cast h1
    have hslo1 : slo ≤ (sDen : ℤ) := le_trans hslo_le_shi hshi1
    have hs1 : s ≤ 1 := le_trans hsh ((div_le_one hsD_pos).mpr (by exact_mod_cast hshi1))
    set nVal := nBoundF u slo sDen lo hi vDen kn
    set mVal := mBoundF d slo sDen lo hi vDen nVal km
    have hn_d : 0 < nVal.den := nBoundF_den_pos hu_pos hsD hvD hslo1
    have hm_d : 0 < mVal.den := mBoundF_den_pos hd_pos hn_d hsD hvD
    have hlt := QFrac.lt_sound (Nat.mul_pos hn_d hm_d) hsD hchk
    rw [QFrac.val_add hn_d hm_d] at hlt
    have hrhs_eq : (QFrac.mk (2 * ((sDen : ℤ) - shi)) sDen).val = 2 * (1 - (shi : ℝ) / (sDen : ℝ)) := by
      unfold QFrac.val; push_cast; field_simp [ne_of_gt hsD_pos]
    rw [hrhs_eq] at hlt
    have hn_le : min (zeroDensityCount u.val s ν) (zeroDensityGlobal u.val s) ≤ nVal.val := by
      dsimp [nVal]; unfold nBoundF
      split_ifs with h0 h36
      · exact le_trans (min_le_right _ _) (zeroDensityGlobal_le_globalBoundF hu_pos hu0 hsD hslo1 hsl hs1)
      · exact le_trans (min_le_left _ _)
          (zeroDensityCount_le_countAtKF hu_pos hsD hvD (by omega) h36 hslo1 hsl hlo0 hvl hvh)
      · exact le_trans (min_le_left _ _) (zeroDensityCount_le_init u.val s ν)
    have hm_le : min (min (zeroDensityCount u.val s ν) (zeroDensityGlobal u.val s))
        (zeroDensityCount d.val s ν) ≤ mVal.val := by
      dsimp [mVal]; unfold mBoundF
      split_ifs with h0 h36
      · exact le_trans (min_le_left _ _) hn_le
      · exact le_trans (min_le_right _ _)
          (zeroDensityCount_le_countAtKF hd_pos hsD hvD (by omega) h36 hslo1 hsl hlo0 hvl hvh)
      · exact le_trans (min_le_right _ _) (zeroDensityCount_le_init d.val s ν)
    unfold zeroDensityMargin
    rw [← hd_eq]
    linarith
  | splitS l r ihl ihr =>
    intro slo shi sDen lo hi vDen hsD hvD hshi1 hlo0 hchk s ν hsl hsh hvl hvh
    simp only [checkCertTreeF, Bool.and_eq_true] at hchk
    have hsD_pos : (0 : ℝ) < (sDen : ℝ) := by exact_mod_cast hsD
    have hsD' : 0 < 2 * sDen := Nat.mul_pos (by norm_num) hsD
    have hslo_le_shi : slo ≤ shi := by
      have : (slo : ℝ) / (sDen : ℝ) ≤ (shi : ℝ) / (sDen : ℝ) := le_trans hsl hsh
      have h1 : (slo : ℝ) ≤ (shi : ℝ) := (div_le_div_iff_of_pos_right hsD_pos).mp this
      exact_mod_cast h1
    have hmid1 : slo + shi ≤ ((2 * sDen : ℕ) : ℤ) := by push_cast; omega
    have hshi1' : 2 * shi ≤ ((2 * sDen : ℕ) : ℤ) := by push_cast; omega
    have hlo_eq : ((2 * slo : ℤ) : ℝ) / ((2 * sDen : ℕ) : ℝ) = (slo : ℝ) / (sDen : ℝ) := by
      push_cast; field_simp [ne_of_gt hsD_pos]
    have hhi_eq : ((2 * shi : ℤ) : ℝ) / ((2 * sDen : ℕ) : ℝ) = (shi : ℝ) / (sDen : ℝ) := by
      push_cast; field_simp [ne_of_gt hsD_pos]
    rcases le_total s (((slo + shi : ℤ) : ℝ) / ((2 * sDen : ℕ) : ℝ)) with hle | hge
    · exact ihl (2 * slo) (slo + shi) (2 * sDen) lo hi vDen hsD' hvD hmid1 hlo0 hchk.1 s ν
        (by rw [hlo_eq]; exact hsl) hle hvl hvh
    · exact ihr (slo + shi) (2 * shi) (2 * sDen) lo hi vDen hsD' hvD hshi1' hlo0 hchk.2 s ν
        hge (by rw [hhi_eq]; exact hsh) hvl hvh
  | splitV l r ihl ihr =>
    intro slo shi sDen lo hi vDen hsD hvD hshi1 hlo0 hchk s ν hsl hsh hvl hvh
    simp only [checkCertTreeF, Bool.and_eq_true] at hchk
    have hvD_pos : (0 : ℝ) < (vDen : ℝ) := by exact_mod_cast hvD
    have hvD' : 0 < 2 * vDen := Nat.mul_pos (by norm_num) hvD
    have hlo_le_hi : lo ≤ hi := by
      have : (lo : ℝ) / (vDen : ℝ) ≤ (hi : ℝ) / (vDen : ℝ) := le_trans hvl hvh
      have h1 : (lo : ℝ) ≤ (hi : ℝ) := (div_le_div_iff_of_pos_right hvD_pos).mp this
      exact_mod_cast h1
    have hlo_eq : ((2 * lo : ℤ) : ℝ) / ((2 * vDen : ℕ) : ℝ) = (lo : ℝ) / (vDen : ℝ) := by
      push_cast; field_simp [ne_of_gt hvD_pos]
    have hhi_eq : ((2 * hi : ℤ) : ℝ) / ((2 * vDen : ℕ) : ℝ) = (hi : ℝ) / (vDen : ℝ) := by
      push_cast; field_simp [ne_of_gt hvD_pos]
    rcases le_total ν (((lo + hi : ℤ) : ℝ) / ((2 * vDen : ℕ) : ℝ)) with hle | hge
    · exact ihl slo shi sDen (2 * lo) (lo + hi) (2 * vDen) hsD hvD' hshi1 (by omega) hchk.1 s ν
        hsl hsh (by rw [hlo_eq]; exact hvl) hle
    · exact ihr slo shi sDen (lo + hi) (2 * hi) (2 * vDen) hsD hvD' hshi1 (by omega) hchk.2 s ν
        hsl hsh hge (by rw [hhi_eq]; exact hvh)

/-- Pure `QFrac` high-strip checker: each piece is `(hi, ku, kd)`. -/
def checkHighStripF (u d scale : QFrac) : QFrac → QFrac → List (QFrac × ℕ × ℕ) → Bool
  | lo, targetHi, [] => targetHi.lt lo
  | lo, targetHi, (hi, ku, kd) :: rest =>
      decide (1 ≤ ku ∧ ku ≤ 36 ∧ 1 ≤ kd ∧ kd ≤ 36) &&
      decide (0 < hi.den) &&
      u.le ((QFrac.ofInt (ku : ℤ)).mul (scale.mul lo)) &&
      d.le ((QFrac.ofInt (kd : ℤ)).mul (scale.mul lo)) &&
      ((QFrac.ofInt ((ku + kd : ℕ) : ℤ)).mul hi).lt (QFrac.ofInt 1) &&
      checkHighStripF u d scale hi targetHi rest

theorem checkHighStripF_sound {u d scale : QFrac}
    (hu_d : 0 < u.den) (hd_d : 0 < d.den) (hs_d : 0 < scale.den) (hs0 : 0 ≤ scale.num) :
    ∀ (pieces : List (QFrac × ℕ × ℕ)) (lo targetHi : QFrac),
      0 < lo.den → 0 < targetHi.den →
      checkHighStripF u d scale lo targetHi pieces = true →
      ∀ ν : ℝ, lo.val ≤ ν → ν ≤ targetHi.val →
        ∃ ku kd : ℕ, 1 ≤ ku ∧ ku ≤ 36 ∧ 1 ≤ kd ∧ kd ≤ 36 ∧
          u.val ≤ (ku : ℝ) * scale.val * ν ∧
          d.val ≤ (kd : ℝ) * scale.val * ν ∧
          ((ku + kd : ℕ) : ℝ) * ν < 1 := by
  intro pieces
  induction pieces with
  | nil =>
    intro lo targetHi hlo_d hth_d hchk ν hlo hhi
    simp only [checkHighStripF] at hchk
    have hlt := QFrac.lt_sound hth_d hlo_d hchk
    linarith
  | cons p rest ih =>
    intro lo targetHi hlo_d hth_d hchk ν hlo hhi
    rcases p with ⟨hi, ku, kd⟩
    simp only [checkHighStripF, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨hku1, hku36, hkd1, hkd36⟩, hhi_d⟩, hu_le⟩, hd_le⟩, hsum_lt⟩, hrest⟩
    rcases le_total ν hi.val with hle | hge
    · have hsc_nn : 0 ≤ scale.val := div_nonneg (by exact_mod_cast hs0) (Nat.cast_nonneg _)
      refine ⟨ku, kd, hku1, hku36, hkd1, hkd36, ?_, ?_, ?_⟩
      · have h1 := QFrac.le_sound hu_d (Nat.mul_pos (QFrac.ofInt_den_pos _) (Nat.mul_pos hs_d hlo_d)) hu_le
        rw [QFrac.val_mul, QFrac.val_mul, QFrac.val_ofInt] at h1
        have h1' : u.val ≤ (ku : ℝ) * scale.val * lo.val := by push_cast at h1; linarith
        exact le_trans h1' (mul_le_mul_of_nonneg_left hlo (mul_nonneg (Nat.cast_nonneg _) hsc_nn))
      · have h1 := QFrac.le_sound hd_d (Nat.mul_pos (QFrac.ofInt_den_pos _) (Nat.mul_pos hs_d hlo_d)) hd_le
        rw [QFrac.val_mul, QFrac.val_mul, QFrac.val_ofInt] at h1
        have h1' : d.val ≤ (kd : ℝ) * scale.val * lo.val := by push_cast at h1; linarith
        exact le_trans h1' (mul_le_mul_of_nonneg_left hlo (mul_nonneg (Nat.cast_nonneg _) hsc_nn))
      · have h1 := QFrac.lt_sound (Nat.mul_pos (QFrac.ofInt_den_pos _) hhi_d) (QFrac.ofInt_den_pos _) hsum_lt
        rw [QFrac.val_mul, QFrac.val_ofInt, QFrac.val_ofInt] at h1
        have h1' : ((ku + kd : ℕ) : ℝ) * hi.val < 1 := by push_cast at h1 ⊢; linarith
        have h2 : ((ku + kd : ℕ) : ℝ) * ν ≤ ((ku + kd : ℕ) : ℝ) * hi.val :=
          mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
        linarith
    · exact ih hi targetHi hhi_d hth_d hrest ν hge hhi

end Goldbach
