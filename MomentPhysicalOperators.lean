module
public import MomentPairOperators
public import MomentDiagonalOperators
@[expose] public section
namespace PrimeShifts
open MeasureTheory Filter Finset
open scoped SchwartzMap Topology

noncomputable def physicalDamp {m : ℕ} (f : (Fin m → ℝ) → ℂ) (v : Fin m → ℝ) : ℂ :=
  Complex.exp (∑ q, (v q : ℂ)) * f v

noncomputable def negativeCoordinateDerivative {m : ℕ} (f : (Fin m → ℝ) → ℂ)
    (i : Fin m) (v : Fin m → ℝ) : ℂ :=
  -deriv (fun t : ℝ => f (fun q => v q + if q = i then t else 0)) 0

/-- One Fourier boundary operator cancels the exponential derivative and
becomes a negative physical coordinate derivative. -/
theorem boundaryOperator_physicalDamp {m : ℕ} (f : (Fin m → ℝ) → ℂ) (i : Fin m)
    (hdiff : ∀ v : Fin m → ℝ, DifferentiableAt ℝ
      (fun t : ℝ => f (fun q => v q + if q = i then t else 0)) 0) :
    coordinateBoundaryOperator (physicalDamp f) i = physicalDamp (negativeCoordinateDerivative f i) := by
  classical
  funext v
  have hline (t : ℝ) :
      physicalDamp f (fun q => v q + if q = i then t else 0) =
      Complex.exp ((∑ q, (v q : ℂ)) + (t : ℂ)) *
        f (fun q => v q + if q = i then t else 0) := by
    change Complex.exp (∑ q, ((v q + if q = i then t else 0 : ℝ) : ℂ)) * _ = _
    congr 2
    simp only [Complex.ofReal_add, Finset.sum_add_distrib]
    have hi : (∑ q : Fin m, ((if q = i then t else 0 : ℝ) : ℂ)) = (t : ℂ) := by
      rw [← Complex.ofReal_sum]
      simp
    rw [hi]
  have he : HasDerivAt (fun t : ℝ => Complex.exp ((∑ q, (v q : ℂ)) + (t : ℂ)))
      (Complex.exp (∑ q, (v q : ℂ))) 0 := by
    have hd := (Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).const_add (∑ q, (v q : ℂ))
    simpa using hd.cexp
  have hprod := he.mul (hdiff v).hasDerivAt
  have hderiv : deriv (fun t : ℝ => physicalDamp f (fun q => v q + if q = i then t else 0)) 0 =
      Complex.exp (∑ q, (v q : ℂ)) * f v +
      Complex.exp (∑ q, (v q : ℂ)) *
        deriv (fun t : ℝ => f (fun q => v q + if q = i then t else 0)) 0 := by
    have hfun : (fun t : ℝ => physicalDamp f (fun q => v q + if q = i then t else 0)) =
        (fun t : ℝ => Complex.exp ((∑ q, (v q : ℂ)) + (t : ℂ)) *
          f (fun q => v q + if q = i then t else 0)) := funext hline
    rw [hfun]
    convert hprod.deriv using 1 <;> simp [mul_comm]
  change physicalDamp f v - deriv (fun t : ℝ => physicalDamp f
    (fun q => v q + if q = i then t else 0)) 0 = physicalDamp (negativeCoordinateDerivative f i) v
  rw [hderiv]
  simp only [physicalDamp, negativeCoordinateDerivative]
  ring

noncomputable def physicalPairOperator {m : ℕ} (f : (Fin m → ℝ) → ℂ)
    (a b : Fin m) (v : Fin m → ℝ) : ℂ :=
  ∫ x : ℝ in Set.Ioi 0,
    negativeCoordinateDerivative (negativeCoordinateDerivative f a) b
      (fun q => v q + (if q = a then x else 0) + (if q = b then x else 0))

/-- A pair Laplace operator acts on the physical test by integration of the
corresponding mixed derivative, after exact cancellation of the damping. -/
theorem pairBoundaryOperator_physicalDamp {m : ℕ} (f : (Fin m → ℝ) → ℂ) (a b : Fin m)
    (ha : ∀ v : Fin m → ℝ, DifferentiableAt ℝ
      (fun t : ℝ => f (fun q => v q + if q = a then t else 0)) 0)
    (hb : ∀ v : Fin m → ℝ, DifferentiableAt ℝ
      (fun t : ℝ => negativeCoordinateDerivative f a (fun q => v q + if q = b then t else 0)) 0) :
    pairBoundaryOperator (physicalDamp f) a b = physicalDamp (physicalPairOperator f a b) := by
  classical
  unfold pairBoundaryOperator
  rw [boundaryOperator_physicalDamp f a ha,
    boundaryOperator_physicalDamp (negativeCoordinateDerivative f a) b hb]
  funext v
  unfold physicalDamp physicalPairOperator
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [← mul_assoc, ← Complex.exp_add]
  congr 1
  congr 1
  simp only [Complex.ofReal_add, Finset.sum_add_distrib]
  have ha' : (∑ q : Fin m, ((if q = a then x else 0 : ℝ) : ℂ)) = (x : ℂ) := by
    rw [← Complex.ofReal_sum]
    simp
  have hb' : (∑ q : Fin m, ((if q = b then x else 0 : ℝ) : ℂ)) = (x : ℂ) := by
    rw [← Complex.ofReal_sum]
    simp
  rw [ha', hb']
  push_cast
  ring

noncomputable def physicalPairOperators {m : ℕ} (f : (Fin m → ℝ) → ℂ) :
    List (Fin m × Fin m) → (Fin m → ℝ) → ℂ
  | [] => f
  | (a,b) :: ps => physicalPairOperators (physicalPairOperator f a b) ps

/-- Differentiability needed at every stage of the nested physical operator. -/
def physicalPairDifferentiable {m : ℕ} (f : (Fin m → ℝ) → ℂ) :
    List (Fin m × Fin m) → Prop
  | [] => True
  | (a,b) :: ps =>
      (∀ v : Fin m → ℝ, DifferentiableAt ℝ
        (fun t : ℝ => f (fun q => v q + if q = a then t else 0)) 0) ∧
      (∀ v : Fin m → ℝ, DifferentiableAt ℝ
        (fun t : ℝ => negativeCoordinateDerivative f a (fun q => v q + if q = b then t else 0)) 0) ∧
      physicalPairDifferentiable (physicalPairOperator f a b) ps

/-- Iterated Fourier-Laplace pair operators become iterated physical mixed
coordinate derivative integrals when the stagewise derivatives exist. -/
theorem pairBoundaryOperators_physicalDamp {m : ℕ} (f : (Fin m → ℝ) → ℂ)
    (ps : List (Fin m × Fin m)) (hdiff : physicalPairDifferentiable f ps) :
    pairBoundaryOperators (physicalDamp f) ps = physicalDamp (physicalPairOperators f ps) := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨a,b⟩
    obtain ⟨ha,hb,hrest⟩ := hdiff
    simp only [pairBoundaryOperators, physicalPairOperators]
    rw [pairBoundaryOperator_physicalDamp f a b ha hb]
    exact ih (physicalPairOperator f a b) hrest

/-- The damped pair-factor Fourier coefficient is the iterated physical
mixed-derivative integral, with stagewise differentiability explicit. -/
theorem damped_pair_factors_eq_physical {m : ℕ}
    (F : EuclideanSpace ℝ (Fin m) → ℂ) (W : 𝓢((Fin m → ℝ), ℂ))
    (hrep : ∀ x : Fin m → ℝ,
      F (WithLp.toLp 2 x) = ∫ y : Fin m → ℝ,
        Complex.exp ((-(∑ i, (x i : ℂ))) -
          ((inner ℝ (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin m))
            (WithLp.toLp 2 x) : ℝ) : ℂ) * Complex.I) * W y)
    (ps : List (Fin m × Fin m))
    (hdiff : physicalPairDifferentiable (fun x => F (WithLp.toLp 2 x)) ps)
    (v : Fin m → ℝ) :
    (∫ y, coordinateModulation v y * W y *
      (ps.map fun p => pairFrequency p.1 p.2 y).prod) =
      physicalDamp (physicalPairOperators (fun x => F (WithLp.toLp 2 x)) ps) v := by
  rw [damped_fourier_pair_factors F W hrep]
  exact congrFun (pairBoundaryOperators_physicalDamp (fun x => F (WithLp.toLp 2 x)) ps hdiff) v

/-- The actual diagonal kernel coefficient is the nested physical derivative
integral, conditional only on the displayed stagewise differentiability. -/
theorem diagonal_kernel_eq_physical {j : ℕ}
    (F : EuclideanSpace ℝ (Fin (j+j)) → ℂ) (W : 𝓢((Fin (j+j) → ℝ), ℂ))
    (hrep : ∀ x : Fin (j+j) → ℝ,
      F (WithLp.toLp 2 x) = ∫ y : Fin (j+j) → ℝ,
        Complex.exp ((-(∑ i, (x i : ℂ))) -
          ((inner ℝ (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (j+j)))
            (WithLp.toLp 2 x) : ℝ) : ℂ) * Complex.I) * W y)
    (h : Fin j → ℤ) (hh : Function.Injective h)
    (hdiff : physicalPairDifferentiable (fun x => F (WithLp.toLp 2 x)) (diagonalPairList j)) :
    (∫ y, W y * repeatedCoordinateKernel (Fin.append h h) y) =
      physicalPairOperators (fun x => F (WithLp.toLp 2 x)) (diagonalPairList j) (fun _ => 0) := by
  rw [diagonal_kernel_eq_pair_operators F W hrep h hh]
  have he := pairBoundaryOperators_physicalDamp (fun x => F (WithLp.toLp 2 x)) (diagonalPairList j) hdiff
  change (pairBoundaryOperators (physicalDamp (fun x => F (WithLp.toLp 2 x))) (diagonalPairList j))
    (fun _ => 0) = _
  rw [he]
  simp [physicalDamp]

#print axioms diagonal_kernel_eq_physical

#print axioms pairBoundaryOperators_physicalDamp
#print axioms damped_pair_factors_eq_physical

#print axioms boundaryOperator_physicalDamp
#print axioms pairBoundaryOperator_physicalDamp
end PrimeShifts
