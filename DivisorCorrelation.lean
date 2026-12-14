module
public import PrimeShifts.PairRootsCRT
public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
@[expose] public section

/-! The finite prime-source density replacement in Appendix A. -/

namespace PrimeShifts

open Finset
open scoped ArithmeticFunction.Moebius

/-- Least common multiple of the divisors in a tuple of coordinates. -/
def correlationModulus {m : ℕ} (d : Fin m → ℕ) : ℕ :=
  univ.lcm d

/-- The divisibility conditions at the chosen offsets, with signed targets. -/
def correlationCompatible {m : ℕ} (h : Fin m → ℤ) (d : Fin m → ℕ) (n : ℕ) : Prop :=
  ∀ i, (d i : ℤ) ∣ (n : ℤ) + h i

instance {m : ℕ} (h : Fin m → ℤ) (d : Fin m → ℕ) (n : ℕ) :
    Decidable (correlationCompatible h d n) :=
  inferInstanceAs (Decidable (∀ i : Fin m, (d i : ℤ) ∣ (n : ℤ) + h i))

theorem correlation_dvd_modulus {m : ℕ} (d : Fin m → ℕ) (i : Fin m) :
    d i ∣ correlationModulus d := dvd_lcm (mem_univ i)

theorem correlation_modulus_dvd_prod {m : ℕ} (d : Fin m → ℕ) :
    correlationModulus d ∣ ∏ i, d i := by
  apply Finset.lcm_dvd
  intro i hi
  exact dvd_prod_of_mem d hi

private theorem compatibility_congr {m : ℕ} (h : Fin m → ℤ) (d : Fin m → ℕ)
    {a b : ℕ} (hab : a ≡ b [MOD correlationModulus d]) :
    correlationCompatible h d a ↔ correlationCompatible h d b := by
  unfold correlationCompatible
  apply forall_congr'
  intro i
  have hi : a ≡ b [MOD d i] := Nat.ModEq.of_dvd (correlation_dvd_modulus d i) hab
  have hiz : (a : ℤ) ≡ (b : ℤ) [ZMOD (d i : ℤ)] := Int.natCast_modEq_iff.mpr hi
  have hsum := hiz.add_right (h i)
  constructor
  · intro ha
    have hd := Int.dvd_add ha hsum.dvd
    convert hd using 1
    ring
  · intro hb
    have hd := Int.dvd_sub hb hsum.dvd
    convert hd using 1
    ring

private theorem compatibility_unique_mod {m : ℕ} {h : Fin m → ℤ} {d : Fin m → ℕ}
    {a b : ℕ} (ha : correlationCompatible h d a) (hb : correlationCompatible h d b) :
    a ≡ b [MOD correlationModulus d] := by
  have hd : (correlationModulus d : ℤ) ∣ (b : ℤ) - (a : ℤ) := by
    let k := ((b : ℤ) - (a : ℤ)).natAbs
    have hk : correlationModulus d ∣ k := by
      apply Finset.lcm_dvd
      intro i _
      have hsub := dvd_sub (hb i) (ha i)
      have hs : (d i : ℤ) ∣ (b : ℤ) - (a : ℤ) := by
        convert hsub using 1
        ring
      exact Int.natCast_dvd.mp hs
    exact (Int.natCast_dvd).mpr hk
  exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hd)

/-- Prime weight on one residue class, as a raw sum. -/
noncomputable def logPrimeResidue (P : Finset ℕ) (q a : ℕ) : ℝ :=
  ∑ p ∈ P.filter (fun p => p % q = a), Real.log p

/-- The prime-source density of a compatible tuple, including the reduced
residue condition. Incompatible tuples have zero density. -/
noncomputable def primeTupleDensity {m : ℕ} (h : Fin m → ℤ) (d : Fin m → ℕ) : ℝ := by
  classical
  exact if ∃ a : ℕ, a < correlationModulus d ∧ a.Coprime (correlationModulus d) ∧
      correlationCompatible h d a
  then 1 / (correlationModulus d).totient else 0

/-- Actual prime weight of a divisor tuple differs from its reduced-class
model by at most the supplied progression error for the tuple's modulus. -/
theorem tuple_prime_weight_error {m : ℕ} (P : Finset ℕ) (h : Fin m → ℤ)
    (d : Fin m → ℕ) (Y E : ℝ)
    (hP : ∀ p ∈ P, p.Prime ∧ correlationModulus d < p)
    (hq : 0 < correlationModulus d) (hE : 0 ≤ E)
    (hAP : ∀ a < correlationModulus d, a.Coprime (correlationModulus d) →
      |logPrimeResidue P (correlationModulus d) a -
        Y / (correlationModulus d).totient| ≤ E) :
    |(∑ p ∈ P.filter (correlationCompatible h d), Real.log p) -
      Y * primeTupleDensity h d| ≤ E := by
  classical
  let q := correlationModulus d
  by_cases hex : ∃ a : ℕ, a < q ∧ a.Coprime q ∧ correlationCompatible h d a
  · obtain ⟨a, ha, hcop, hcomp⟩ := hex
    have hs : P.filter (correlationCompatible h d) = P.filter (fun p => p % q = a) := by
      ext p
      simp only [mem_filter]
      apply and_congr_right
      intro _
      constructor
      · intro hp
        have heq := compatibility_unique_mod hp hcomp
        change p % q = a % q at heq
        simpa [Nat.mod_eq_of_lt ha] using heq
      · intro hp
        have heq : p ≡ a [MOD q] := by
          change p % q = a % q
          rwa [Nat.mod_eq_of_lt ha]
        exact (compatibility_congr h d heq).mpr hcomp
    rw [hs, primeTupleDensity, ite_eq_left ⟨a, ha, hcop, hcomp⟩, mul_one_div]
    exact hAP a ha hcop
  · have hempty : P.filter (correlationCompatible h d) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hpP, hpc⟩ := mem_filter.mp hp
      have hcop : p.Coprime q := (hP p hpP).1.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt hq (hP p hpP).2)
      have hmod : p % q ≡ p [MOD q] := Nat.mod_modEq p q
      exact hex ⟨p % q, Nat.mod_lt _ hq, by simpa using hcop,
        (compatibility_congr h d hmod).mpr hpc⟩
    rw [hempty, sum_empty, primeTupleDensity, ite_eq_right hex]
    simpa using hE

/-- Multiply any supported test function by the product of Möbius signs. -/
noncomputable def divisorCoefficient {m : ℕ} (F : (Fin m → ℕ) → ℝ) (d : Fin m → ℕ) : ℝ :=
  (∏ i, (ArithmeticFunction.moebius (d i) : ℝ)) * F d

/-- Finite expansion of the divisor sum against any selected prime block.
The same function of all coordinates can encode a product of test functions. -/
noncomputable def divisorCorrelation {m : ℕ} (P : Finset ℕ) (T : Finset (Fin m → ℕ))
    (h : Fin m → ℤ) (F : (Fin m → ℕ) → ℝ) : ℝ := by
  classical
  exact ∑ p ∈ P, Real.log p *
    ∑ d ∈ T.filter (fun d => correlationCompatible h d p), divisorCoefficient F d

/-- The finite density sum obtained by replacing every prime progression by
its reduced-class main term. -/
noncomputable def divisorDensity {m : ℕ} (T : Finset (Fin m → ℕ))
    (h : Fin m → ℤ) (F : (Fin m → ℕ) → ℝ) : ℝ :=
  ∑ d ∈ T, divisorCoefficient F d * primeTupleDensity h d

private theorem divisorCoefficient_abs_le {m : ℕ} (F : (Fin m → ℕ) → ℝ) (d : Fin m → ℕ)
    {M : ℝ} (hF : |F d| ≤ M) : |divisorCoefficient F d| ≤ M := by
  rw [divisorCoefficient, abs_mul, Finset.abs_prod]
  have hprod : (∏ i, |(ArithmeticFunction.moebius (d i) : ℝ)|) ≤ 1 := by
    calc
      _ ≤ ∏ _ : Fin m, (1 : ℝ) := by
        apply Finset.prod_le_prod₀ (fun i _ => abs_nonneg (ArithmeticFunction.moebius (d i) : ℝ))
        intro i _
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d i)
      _ = _ := by simp
  exact (mul_le_mul hprod hF (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Expand the short-block average and bound its error by the sum of the
progression errors over the supported divisor tuples. -/
theorem divisorCorrelation_error_sum {m : ℕ} (P : Finset ℕ) (T : Finset (Fin m → ℕ))
    (h : Fin m → ℤ) (F : (Fin m → ℕ) → ℝ) (Y M : ℝ) (E : ℕ → ℝ)
    (hM : 0 ≤ M) (hF : ∀ d ∈ T, |F d| ≤ M)
    (hE : ∀ q, 0 ≤ E q)
    (hq : ∀ d ∈ T, 0 < correlationModulus d)
    (hP : ∀ p ∈ P, p.Prime ∧ ∀ d ∈ T, correlationModulus d < p)
    (hAP : ∀ d ∈ T, ∀ a < correlationModulus d, a.Coprime (correlationModulus d) →
      |logPrimeResidue P (correlationModulus d) a -
        Y / (correlationModulus d).totient| ≤ E (correlationModulus d)) :
    |divisorCorrelation P T h F - Y * divisorDensity T h F| ≤
      M * ∑ d ∈ T, E (correlationModulus d) := by
  classical
  have hrewrite : divisorCorrelation P T h F =
      ∑ d ∈ T, divisorCoefficient F d *
        ∑ p ∈ P.filter (correlationCompatible h d), Real.log p := by
    simp only [divisorCorrelation, sum_filter, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro p _
    split_ifs <;> ring
  rw [hrewrite, divisorDensity, mul_sum, ← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  have hs := tuple_prime_weight_error P h d Y (E (correlationModulus d))
    (fun p hp => ⟨(hP p hp).1, (hP p hp).2 d hd⟩) (hq d hd) (hE _) (hAP d hd)
  rw [show divisorCoefficient F d *
      (∑ p ∈ P.filter (correlationCompatible h d), Real.log p) -
      Y * (divisorCoefficient F d * primeTupleDensity h d) =
      divisorCoefficient F d *
        ((∑ p ∈ P.filter (correlationCompatible h d), Real.log p) -
          Y * primeTupleDensity h d) by ring, abs_mul]
  exact mul_le_mul (divisorCoefficient_abs_le F d (hF d hd)) hs (abs_nonneg _) hM

/-- Each squarefree tuple with common modulus `q` is determined by the set of
prime factors of `q` assigned to each coordinate. -/
theorem correlation_fiber_card_le {m : ℕ} (T : Finset (Fin m → ℕ)) (q : ℕ) (hq : q ≠ 0)
    (hT : ∀ d ∈ T, ∀ i, Squarefree (d i)) :
    (T.filter (fun d => correlationModulus d = q)).card ≤
      (2 ^ m) ^ q.primeFactors.card := by
  classical
  let fiber := T.filter (fun d => correlationModulus d = q)
  let key := fun (d : Fin m → ℕ) i => (d i).primeFactors
  let codes := Fintype.piFinset (fun _ : Fin m => q.primeFactors.powerset)
  have hmap : Set.MapsTo key (↑fiber : Set (Fin m → ℕ)) ↑codes := by
    intro d hd
    obtain ⟨_, heq⟩ := mem_filter.mp (show d ∈ fiber from hd)
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Finset.mem_powerset.mpr
    intro p hp
    obtain ⟨hpprime, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hpprime, hpd.trans (heq ▸ correlation_dvd_modulus d i), hq⟩
  have hinj : Set.InjOn key (↑fiber : Set (Fin m → ℕ)) := by
    intro a ha b hb hab
    funext i
    have hpa := Nat.prod_primeFactors_of_squarefree (hT a (mem_filter.mp ha).1 i)
    have hpb := Nat.prod_primeFactors_of_squarefree (hT b (mem_filter.mp hb).1 i)
    have hkey : (a i).primeFactors = (b i).primeFactors := congrFun hab i
    exact hpa.symm.trans (hkey ▸ hpb)
  have hc := card_le_card_of_injOn key hmap hinj
  refine hc.trans_eq ?_
  simp only [codes, Fintype.card_piFinset, card_powerset, prod_const, card_univ, Fintype.card_fin]
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

/-- Finite modulus-grouped density replacement used before the Fourier
evaluation of (A.4). The sum of progression errors is weighted by the
number of possible divisor-coordinate assignments for each prime. -/
theorem divisorCorrelation_error_weighted {m : ℕ}
    (P Q : Finset ℕ) (T : Finset (Fin m → ℕ))
    (h : Fin m → ℤ) (F : (Fin m → ℕ) → ℝ) (Y M : ℝ) (E : ℕ → ℝ)
    (hM : 0 ≤ M) (hF : ∀ d ∈ T, |F d| ≤ M)
    (hE : ∀ q, 0 ≤ E q)
    (hQ : ∀ q ∈ Q, 0 < q)
    (hT : ∀ d ∈ T, correlationModulus d ∈ Q ∧ ∀ i, Squarefree (d i))
    (hP : ∀ p ∈ P, p.Prime ∧ ∀ q ∈ Q, q < p)
    (hAP : ∀ q ∈ Q, ∀ a < q, a.Coprime q →
      |logPrimeResidue P q a - Y / q.totient| ≤ E q) :
    |divisorCorrelation P T h F - Y * divisorDensity T h F| ≤
      M * ∑ q ∈ Q, ((2 ^ m) ^ q.primeFactors.card : ℕ) * E q := by
  classical
  have hbase := divisorCorrelation_error_sum P T h F Y M E hM hF hE
    (fun d hd => hQ _ (hT d hd).1)
    (fun p hp => ⟨(hP p hp).1, fun d hd => (hP p hp).2 _ (hT d hd).1⟩)
    (fun d hd => hAP _ (hT d hd).1)
  refine hbase.trans (mul_le_mul_of_nonneg_left ?_ hM)
  rw [← sum_fiberwise_of_maps_to (fun d hd => (hT d hd).1)
    (fun d => E (correlationModulus d))]
  apply sum_le_sum
  intro q hq
  calc
    _ = ((T.filter (fun d => correlationModulus d = q)).card : ℝ) * E q := by
      calc
        _ = ∑ d ∈ T.filter (fun d => correlationModulus d = q), E q := by
          apply sum_congr rfl
          intro d hd
          rw [(mem_filter.mp hd).2]
        _ = _ := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      exact_mod_cast correlation_fiber_card_le T q (hQ q hq).ne' (fun d hd => (hT d hd).2))
      (hE q)

/-- The product support bound implies the required squarefree LCM bound. -/
theorem correlation_modulus_squarefree {m : ℕ} (d : Fin m → ℕ)
    (hd : ∀ i, Squarefree (d i)) : Squarefree (correlationModulus d) := by
  classical
  let P := univ.biUnion (fun i : Fin m => (d i).primeFactors)
  have hprime (p : ℕ) (hp : p ∈ P) : p.Prime := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
    exact (Nat.mem_primeFactors.mp hi).1
  have hp : Squarefree (∏ p ∈ P, p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hne => ?_)
      (fun p hp => (hprime p hp).squarefree)
    simpa only [← Nat.coprime_iff_isRelPrime] using (Nat.coprime_primes (hprime p hp) (hprime q hq)).2 hne
  have hdiv : correlationModulus d ∣ ∏ p ∈ P, p := by
    apply Finset.lcm_dvd
    intro i _
    rw [← Nat.prod_primeFactors_of_squarefree (hd i)]
    exact prod_dvd_prod_of_subset _ _ id (fun p hp => mem_biUnion.mpr ⟨i, mem_univ i, hp⟩)
  exact hp.squarefree_of_dvd hdiv

/-- Finite Cauchy–Schwarz upgrade of the unweighted progression error,
used in (A.5). The pointwise envelope in the paper is `A/q`. -/
theorem weightedProgressionErrors_sq_le (Q : Finset ℕ) (E W : ℕ → ℝ) (A : ℝ)
    (hA : 0 ≤ A) (he : ∀ q ∈ Q, 0 ≤ E q)
    (hbound : ∀ q ∈ Q, E q ≤ A / q) :
    (∑ q ∈ Q, W q * E q)^2
      ≤ (∑ q ∈ Q, E q) * ∑ q ∈ Q, (W q)^2 * (A / q) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Q he
  · intro q _
    exact mul_nonneg (sq_nonneg _) (div_nonneg hA (by positivity))
  · intro q hq
    have h := mul_le_mul_of_nonneg_left (hbound q hq) (he q hq)
    calc
      (W q * E q)^2 = (W q)^2 * (E q * E q) := by ring
      _ ≤ (W q)^2 * (E q * (A / q)) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = _ := by ring

/-- Normalized transfer to a density-sum approximation, with its analytic
evaluation and progression error kept as separate inputs. -/
theorem divisorCorrelation_transfer
    {m : ℕ} (P Q : Finset ℕ) (T : Finset (Fin m → ℕ))
    (h : Fin m → ℤ) (F : (Fin m → ℕ) → ℝ) (Y M K η : ℝ) (E : ℕ → ℝ)
    (hY : 0 < Y) (hM : 0 ≤ M) (hF : ∀ d ∈ T, |F d| ≤ M)
    (hE : ∀ q, 0 ≤ E q) (hQ : ∀ q ∈ Q, 0 < q)
    (hT : ∀ d ∈ T, correlationModulus d ∈ Q ∧ ∀ i, Squarefree (d i))
    (hP : ∀ p ∈ P, p.Prime ∧ ∀ q ∈ Q, q < p)
    (hAP : ∀ q ∈ Q, ∀ a < q, a.Coprime q →
      |logPrimeResidue P q a - Y / q.totient| ≤ E q)
    (hEval : |divisorDensity T h F - K| ≤ η) :
    |divisorCorrelation P T h F / Y - K| ≤
      M * (∑ q ∈ Q, ((2 ^ m) ^ q.primeFactors.card : ℕ) * E q) / Y + η := by
  let A := divisorCorrelation P T h F
  let B := divisorDensity T h F
  have hsum := divisorCorrelation_error_weighted P Q T h F Y M E hM hF hE hQ hT hP hAP
  have hnormalized : |A / Y - B| ≤
      M * (∑ q ∈ Q, ((2 ^ m) ^ q.primeFactors.card : ℕ) * E q) / Y := by
    calc
      |A / Y - B| = |(A - Y * B) / Y| := by congr 1; field_simp
      _ = |A - Y * B| / Y := by rw [abs_div, abs_of_pos hY]
      _ ≤ M * (∑ q ∈ Q, ((2 ^ m) ^ q.primeFactors.card : ℕ) * E q) / Y :=
        div_le_div_of_nonneg_right hsum hY.le
  change |A / Y - K| ≤ _
  rw [show A / Y - K = (A / Y - B) + (B - K) by ring]
  exact (abs_add_le _ _).trans (add_le_add hnormalized hEval)

/-- Supported divisor tuples can be restricted to squarefree coordinates
and to the product cutoff. -/
def supportedDivisorTuples {m : ℕ} (T : Finset (Fin m → ℕ)) (N : ℕ) :
    Finset (Fin m → ℕ) :=
  T.filter (fun d => (∀ i, Squarefree (d i)) ∧ (∏ i, d i) ≤ N)

/-- The squarefree moduli needed for the progression estimate. -/
def squarefreeCorrelationModuli (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter Squarefree

theorem correlationModulus_mem_cutoff {m N : ℕ} (d : Fin m → ℕ)
    (hd : ∀ i, Squarefree (d i)) (hprod : (∏ i, d i) ≤ N) :
    correlationModulus d ∈ squarefreeCorrelationModuli N := by
  have hs := correlation_modulus_squarefree d hd
  have hpos : 0 < ∏ i, d i := by
    exact Finset.prod_pos (fun i _ => Nat.pos_of_ne_zero (hd i).ne_zero)
  apply mem_filter.mpr
  exact ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hs.ne_zero,
    (Nat.le_of_dvd hpos (correlation_modulus_dvd_prod d)).trans hprod⟩, hs⟩

theorem divisorCorrelation_restrict_support {m : ℕ} (P : Finset ℕ)
    (T : Finset (Fin m → ℕ)) (N : ℕ) (h : Fin m → ℤ) (F : (Fin m → ℕ) → ℝ)
    (hF : ∀ d ∈ T, N < (∏ i, d i) → F d = 0) :
    divisorCorrelation P (supportedDivisorTuples T N) h F = divisorCorrelation P T h F := by
  classical
  unfold divisorCorrelation
  apply sum_congr rfl
  intro p _
  congr 1
  apply sum_subset
  · intro d hd
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hd).1).1, (mem_filter.mp hd).2⟩
  · intro d hd hnot
    obtain ⟨hdT, hdc⟩ := mem_filter.mp hd
    by_cases hsf : ∀ i, Squarefree (d i)
    · have hlarge : N < (∏ i, d i) := by
        apply lt_of_not_ge
        intro hs
        exact hnot (mem_filter.mpr ⟨mem_filter.mpr ⟨hdT, hsf, hs⟩, hdc⟩)
      simp [divisorCoefficient, hF d hdT hlarge]
    · obtain ⟨i, hi⟩ := not_forall.mp hsf
      unfold divisorCoefficient
      rw [Finset.prod_eq_zero (mem_univ i) (by simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hi]),
        zero_mul]

/-- The finite input-to-error bridge of (A.4), starting with all candidate
divisor tuples. A Fourier evaluation of the truncated density sum belongs
in `hEval`. The progression estimate supplies the weighted sum separately. -/
theorem divisorCorrelation_transfer_of_support
    {m : ℕ} (P : Finset ℕ) (T : Finset (Fin m → ℕ)) (N : ℕ)
    (h : Fin m → ℤ) (F : (Fin m → ℕ) → ℝ) (Y M K η : ℝ) (E : ℕ → ℝ)
    (hY : 0 < Y) (hM : 0 ≤ M) (hF : ∀ d ∈ T, |F d| ≤ M)
    (hSupport : ∀ d ∈ T, N < (∏ i, d i) → F d = 0)
    (hE : ∀ q, 0 ≤ E q) (hP : ∀ p ∈ P, p.Prime ∧ N < p)
    (hAP : ∀ q ∈ squarefreeCorrelationModuli N, ∀ a < q, a.Coprime q →
      |logPrimeResidue P q a - Y / q.totient| ≤ E q)
    (hEval : |divisorDensity (supportedDivisorTuples T N) h F - K| ≤ η) :
    |divisorCorrelation P T h F / Y - K| ≤
      M * (∑ q ∈ squarefreeCorrelationModuli N,
        ((2 ^ m) ^ q.primeFactors.card : ℕ) * E q) / Y + η := by
  rw [← divisorCorrelation_restrict_support P T N h F hSupport]
  apply divisorCorrelation_transfer P (squarefreeCorrelationModuli N)
    (supportedDivisorTuples T N) h F Y M K η E hY hM
  · exact fun d hd => hF d (mem_filter.mp hd).1
  · exact hE
  · exact fun q hq => (mem_Icc.mp (mem_filter.mp hq).1).1
  · intro d hd
    obtain ⟨_, hsf, hprod⟩ := mem_filter.mp hd
    exact ⟨correlationModulus_mem_cutoff d hsf hprod, hsf⟩
  · exact fun p hp => ⟨(hP p hp).1, fun q hq =>
      (mem_Icc.mp (mem_filter.mp hq).1).2.trans_lt (hP p hp).2⟩
  · exact hAP
  · exact hEval

private theorem nonemptySubsetSigns {α : Type*} [DecidableEq α] (S : Finset α)
    (hS : S.Nonempty) : ∑ U ∈ S.powerset.erase ∅, (-1 : ℝ) ^ U.card = -1 := by
  have hfull : ∑ U ∈ S.powerset, (-1 : ℝ) ^ U.card = 0 := by
    calc
      _ = ∏ i ∈ S, (1 + (-1 : ℝ)) := by
        rw [Finset.prod_one_add (f := fun _ => (-1 : ℝ))]
        simp only [Finset.prod_const]
      _ = 0 := by
        obtain ⟨i, hi⟩ := hS
        exact Finset.prod_eq_zero hi (by norm_num)
  have h := sum_erase_add (f := fun U : Finset α => (-1 : ℝ) ^ U.card)
    (s := S.powerset) (a := ∅) (by simp)
  simp only [card_empty, pow_zero, hfull] at h
  linarith

/-- At zero frequencies, the signed sum of allowed nonempty coordinate
sets contributes exactly minus one for each occupied nonzero residue.
Repeated shifts and coincident residues are both allowed. -/
theorem primeSourceLocalFactor_zero {m : ℕ} (h : Fin m → ℤ) (p : ℕ) (hp : 1 < p) :
    let R := (univ.image (fun i => h i % (p : ℤ))).erase 0
    let S := fun r : ℤ => univ.filter (fun i => h i % (p : ℤ) = r)
    1 + (∑ r ∈ R, ∑ U ∈ (S r).powerset.erase ∅, (-1 : ℝ) ^ U.card) / ((p : ℝ) - 1)
      = (1 - ((R.card + 1 : ℕ) : ℝ) / p) / (1 - 1 / p) := by
  classical
  dsimp only
  let R := (univ.image (fun i => h i % (p : ℤ))).erase 0
  let S := fun r : ℤ => univ.filter (fun i => h i % (p : ℤ) = r)
  change 1 + (∑ r ∈ R, ∑ U ∈ (S r).powerset.erase ∅, (-1 : ℝ) ^ U.card) / ((p : ℝ) - 1)
      = (1 - ((R.card + 1 : ℕ) : ℝ) / p) / (1 - 1 / p)
  have hc : (∑ r ∈ R, ∑ U ∈ (S r).powerset.erase ∅, (-1 : ℝ) ^ U.card)
      = -(R.card : ℝ) := by
    calc
      _ = ∑ _ ∈ R, (-1 : ℝ) := by
        apply sum_congr rfl
        intro r hr
        apply nonemptySubsetSigns
        obtain ⟨i, _, hi⟩ := mem_image.mp (mem_erase.mp hr).2
        exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
      _ = _ := by simp
  rw [hc]
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  push_cast
  field_simp
  ring

end PrimeShifts

#print axioms PrimeShifts.divisorCorrelation_error_weighted
#print axioms PrimeShifts.divisorCorrelation_transfer
#print axioms PrimeShifts.primeSourceLocalFactor_zero
#print axioms PrimeShifts.divisorCorrelation_transfer_of_support
#print axioms PrimeShifts.weightedProgressionErrors_sq_le
