module
public import MomentPhysicalOperators
@[expose] public section
namespace PrimeShifts
open MeasureTheory Set
open scoped Topology

noncomputable def coordShift {m : ℕ} (v : Fin m → ℝ) (i : Fin m) (t : ℝ) : Fin m → ℝ :=
  fun q => v q + if q = i then t else 0

theorem coordShift_comm {m : ℕ} (v : Fin m → ℝ) (a b : Fin m) (s t : ℝ) :
    coordShift (coordShift v a s) b t = coordShift (coordShift v b t) a s := by
  funext q
  simp only [coordShift]
  ring

/-- Mixed pair differentiation factors when each function ignores the other
coordinate. Other coordinates may enter either function in arbitrary ways. -/
theorem physicalPairOperator_split {m : ℕ} (F G : (Fin m → ℝ) → ℂ)
    (a b : Fin m)
    (hF : ∀ v, DifferentiableAt ℝ (fun t : ℝ => F (coordShift v a t)) 0)
    (hG : ∀ v, DifferentiableAt ℝ (fun t : ℝ => G (coordShift v b t)) 0)
    (hFb : ∀ v t, F (coordShift v b t) = F v)
    (hGa : ∀ v t, G (coordShift v a t) = G v)
    (v : Fin m → ℝ) :
    physicalPairOperator (fun u => F u * G u) a b v =
      ∫ x : ℝ in Set.Ioi 0,
        negativeCoordinateDerivative F a (coordShift (coordShift v a x) b x) *
        negativeCoordinateDerivative G b (coordShift (coordShift v a x) b x) := by
  classical
  have hfirst : negativeCoordinateDerivative (fun u => F u * G u) a =
      fun u => negativeCoordinateDerivative F a u * G u := by
    funext u
    unfold negativeCoordinateDerivative
    have heq : (fun t : ℝ => F (coordShift u a t) * G (coordShift u a t)) =
        (fun t : ℝ => F (coordShift u a t) * G u) := by
      funext t
      rw [hGa]
    change -deriv (fun t : ℝ => F (coordShift u a t) * G (coordShift u a t)) 0 = _
    rw [heq]
    have hd := (hF u).hasDerivAt.mul (hasDerivAt_const (0:ℝ) (G u))
    change HasDerivAt (fun t : ℝ => F (coordShift u a t) * G u) _ 0 at hd
    rw [hd.deriv]
    change -(deriv (fun t : ℝ => F (coordShift u a t)) 0 * G u +
      F (coordShift u a 0) * 0) = -deriv (fun t : ℝ => F (coordShift u a t)) 0 * G u
    ring
  have hcross (u : Fin m → ℝ) (t : ℝ) :
      negativeCoordinateDerivative F a (coordShift u b t) = negativeCoordinateDerivative F a u := by
    have heq : (fun s : ℝ => F (coordShift (coordShift u b t) a s)) =
        (fun s : ℝ => F (coordShift u a s)) := by
      funext s
      rw [coordShift_comm, hFb]
    change -deriv (fun s : ℝ => F (coordShift (coordShift u b t) a s)) 0 =
      -deriv (fun s : ℝ => F (coordShift u a s)) 0
    rw [heq]
  have hsecond : negativeCoordinateDerivative
      (negativeCoordinateDerivative (fun u => F u * G u) a) b =
      fun u => negativeCoordinateDerivative F a u * negativeCoordinateDerivative G b u := by
    rw [hfirst]
    funext u
    unfold negativeCoordinateDerivative at ⊢
    have heq : (fun t : ℝ => negativeCoordinateDerivative F a (coordShift u b t) * G (coordShift u b t)) =
        (fun t : ℝ => negativeCoordinateDerivative F a u * G (coordShift u b t)) := by
      funext t
      rw [hcross]
    change -deriv (fun t : ℝ => negativeCoordinateDerivative F a (coordShift u b t) * G (coordShift u b t)) 0 = _
    rw [heq]
    have hd := (hasDerivAt_const (0:ℝ) (negativeCoordinateDerivative F a u)).mul (hG u).hasDerivAt
    change HasDerivAt (fun t : ℝ => negativeCoordinateDerivative F a u * G (coordShift u b t)) _ 0 at hd
    simp only [zero_mul, zero_add] at hd
    rw [hd.deriv]
    unfold negativeCoordinateDerivative
    change -((-deriv (fun t : ℝ => F (coordShift u a t)) 0) *
      deriv (fun t : ℝ => G (coordShift u b t)) 0) =
      (-deriv (fun t : ℝ => F (coordShift u a t)) 0) *
      (-deriv (fun t : ℝ => G (coordShift u b t)) 0)
    ring
  unfold physicalPairOperator
  rw [hsecond]
  rfl

/-- The two halves of the paired test satisfy the split conditions, even when
coordinates inside each half are coupled. -/
theorem physicalPairOperator_appended {j k : ℕ}
    (U : (Fin j → ℝ) → ℂ) (V : (Fin k → ℝ) → ℂ)
    (hU : Differentiable ℝ U) (hV : Differentiable ℝ V)
    (i : Fin j) (l : Fin k) (v : Fin (j+k) → ℝ) :
    let F : (Fin (j+k) → ℝ) → ℂ := fun u => U (fun q => u (Fin.castAdd k q))
    let G : (Fin (j+k) → ℝ) → ℂ := fun u => V (fun q => u (Fin.natAdd j q))
    physicalPairOperator (fun u => F u * G u) (Fin.castAdd k i) (Fin.natAdd j l) v =
      ∫ x : ℝ in Set.Ioi 0,
        negativeCoordinateDerivative F (Fin.castAdd k i)
          (coordShift (coordShift v (Fin.castAdd k i) x) (Fin.natAdd j l) x) *
        negativeCoordinateDerivative G (Fin.natAdd j l)
          (coordShift (coordShift v (Fin.castAdd k i) x) (Fin.natAdd j l) x) := by
  classical
  dsimp only
  apply physicalPairOperator_split
  · intro u
    apply (hU _).comp 0
    apply differentiableAt_pi.mpr
    intro q
    simp only [coordShift]
    split_ifs <;> fun_prop
  · intro u
    apply (hV _).comp 0
    apply differentiableAt_pi.mpr
    intro q
    simp only [coordShift]
    split_ifs <;> fun_prop
  · intro u t
    congr 1
    funext q
    have hne : Fin.castAdd k q ≠ Fin.natAdd j l := by
      intro hh
      have hv := congrArg Fin.val hh
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    simp [coordShift, hne]
  · intro u t
    congr 1
    funext q
    have hne : Fin.natAdd j q ≠ Fin.castAdd k i := by
      intro hh
      have hv := congrArg Fin.val hh
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    simp [coordShift, hne]

#print axioms physicalPairOperator_split
#print axioms physicalPairOperator_appended
end PrimeShifts
