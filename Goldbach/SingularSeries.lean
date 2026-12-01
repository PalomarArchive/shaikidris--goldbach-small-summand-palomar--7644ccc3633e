module
public import Goldbach.Definitions
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic
@[expose] public section

/-!
# Singular Series, Primorial Approximant, and Block `L²` Convergence (G1-T2 & G1-T3)

Proves:
- `twinPrimeConst > 0`, `goldbachConst > 0`, and `singularSeries n ≥ 2 * twinPrimeConst > 0`;
- CRT factorization of the `W`-rough primorial approximant `primorialApprox w n` (`F_W(n)`)
  for `W = primorial w`, `w ≥ 3`;
- Exact period mean square `(1 / W) * ∑_{n < W, Even n} F_W(n)^2 = goldbachPartial w` and
  block convergence `blockL2Sq X (X ^ θ) (primorialApprox w) → goldbachPartial w`;
- Uniform Euler-product tail `blockL2Sq X (X ^ θ) (fun n => F_W(n) - singularSeries n) → 0`
  as `X → ∞` then `w → ∞`, and `blockL2Sq X (X ^ θ) singularSeries → goldbachConst`.
-/

namespace Goldbach

open Filter Finset

/-! ## Section 1: Primorial arithmetic -/

theorem primorial_pos (w : ℕ) : 0 < primorial w := by
  unfold primorial
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos

theorem primorial_ne_zero (w : ℕ) : primorial w ≠ 0 :=
  ne_of_gt (primorial_pos w)

theorem prime_dvd_primorial_iff {w p : ℕ} (hp : p.Prime) :
    p ∣ primorial w ↔ p < w := by
  unfold primorial
  rw [hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q, hq, hqp⟩
    have hqf := Finset.mem_filter.mp hq
    have hEq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqf.2).mp hqp
    rw [hEq]
    exact Finset.mem_range.mp hqf.1
  · intro hlt
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp⟩, dvd_rfl⟩

theorem primorial_even {w : ℕ} (hw : 3 ≤ w) : Even (primorial w) := by
  rw [even_iff_two_dvd]
  exact (prime_dvd_primorial_iff Nat.prime_two).mpr (by omega)

theorem primorial_squarefree (w : ℕ) : Squarefree (primorial w) := by
  unfold primorial
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have h1 : p ∣ ∏ q ∈ (Finset.range w).filter Nat.Prime, q := dvd_trans (dvd_mul_left p p) hpp
  have hp_mem : p ∈ (Finset.range w).filter Nat.Prime := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨(prime_dvd_primorial_iff hp).mp h1, hp⟩
  rw [← Finset.mul_prod_erase _ _ hp_mem] at hpp
  have h2 : p ∣ ∏ q ∈ ((Finset.range w).filter Nat.Prime).erase p, q :=
    (Nat.mul_dvd_mul_iff_left hp.pos).mp hpp
  rw [hp.prime.dvd_finsetProd_iff] at h2
  rcases h2 with ⟨q, hq, hqp⟩
  have hne : q ≠ p := (Finset.mem_erase.mp hq).1
  have hqp' : q.Prime := (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hqp').mp hqp).symm

theorem primorial_primeFactors (w : ℕ) :
    (primorial w).primeFactors = (Finset.range w).filter Nat.Prime := by
  ext p
  rw [Nat.mem_primeFactors]
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    exact ⟨(prime_dvd_primorial_iff hp).mp hdvd, hp⟩
  · rintro ⟨hlt, hp⟩
    exact ⟨hp, (prime_dvd_primorial_iff hp).mpr hlt, primorial_ne_zero w⟩

theorem totient_primorial (w : ℕ) :
    Nat.totient (primorial w) = ∏ p ∈ (Finset.range w).filter Nat.Prime, (p - 1) := by
  have hsq := primorial_squarefree w
  have hpos := primorial_pos w
  -- Prove by induction on any Finset of primes via `Nat.totient_mul`
  suffices h : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      Nat.totient (∏ p ∈ s, p) = ∏ p ∈ s, (p - 1) by
    exact h _ (fun p hp => (Finset.mem_filter.mp hp).2)
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert p s hp_not ih =>
    intro hprimes
    have hp : p.Prime := hprimes p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hprimes q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqp : q.Prime := hs q hq
      have hne : p ≠ q := fun heq => hp_not (heq ▸ hq)
      exact (Nat.coprime_primes hp hqp).mpr hne
    rw [Finset.prod_insert hp_not, Nat.totient_mul hcop, Nat.totient_prime hp,
      ih hs, Finset.prod_insert hp_not]

theorem totient_primorial_pos (w : ℕ) : 0 < Nat.totient (primorial w) :=
  Nat.totient_pos.mpr (primorial_pos w)

/-! ## Section 2: Infinite Euler products `twinPrimeConst` and `goldbachConst` -/

noncomputable def twinPrimePartial (w : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range w).filter (fun p => p.Prime ∧ 2 < p), (1 - 1 / ((p : ℝ) - 1) ^ 2)

noncomputable def goldbachPartial (w : ℕ) : ℝ :=
  ∏ p ∈ (Finset.range w).filter Nat.Prime, (1 + 1 / ((p : ℝ) - 1) ^ 3)

private theorem one_le_finset_prod {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have h2 : 1 ≤ ∏ i ∈ s, f i := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith

private theorem finset_prod_le_prod {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hf1 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfg1 : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfg1 hih hfs (le_trans hf1 hfg1)

private theorem twinPrimeFactor_pos {p : ℕ} (hp2 : 2 < p) :
    0 < (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 := by
  have hp : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hden : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
  have h1 : 1 / ((p : ℝ) - 1) ^ 2 ≤ (1 : ℝ) / 4 :=
    one_div_le_one_div_of_le (by norm_num) hden
  linarith

private theorem goldbachFactor_pos {p : ℕ} (hp : p.Prime) :
    0 < (1 : ℝ) + 1 / ((p : ℝ) - 1) ^ 3 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hden : (0 : ℝ) < ((p : ℝ) - 1) ^ 3 := pow_pos hp1 3
  positivity

private theorem summable_inv_sub_one_sq :
    Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} => (1 : ℝ) / (((p : ℕ) : ℝ) - 1) ^ 2) := by
  have hnat : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) := by
    simp [one_div]
  have hinj : Function.Injective (fun p : {p : ℕ // p.Prime ∧ 2 < p} => (p : ℕ) - 1) := by
    intro a b hab
    dsimp at hab
    apply Subtype.ext
    have ha := a.2.2
    have hb := b.2.2
    omega
  have hcomp := hnat.comp_injective hinj
  refine hcomp.congr fun p => ?_
  have hp1 : 1 ≤ (p : ℕ) := by have := p.2.2; omega
  simp [Nat.cast_sub hp1]

private theorem summable_log_twinPrime :
    Summable (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      Real.log (1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2)) := by
  refine Summable.of_norm_bounded (g := fun p => 2 * (1 / (((p : ℕ) : ℝ) - 1) ^ 2))
    (summable_inv_sub_one_sq.mul_left 2) ?_
  intro p
  set x : ℝ := 1 / (((p : ℕ) : ℝ) - 1) ^ 2
  have hp3 : (3 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.2
  have hx_nn : 0 ≤ x := by dsimp [x]; positivity
  have hx_le : x ≤ 1 / 2 := by
    dsimp [x]
    have h4 : (4 : ℝ) ≤ (((p : ℕ) : ℝ) - 1) ^ 2 := by nlinarith
    have := one_div_le_one_div_of_le (by norm_num) h4
    linarith
  have h1x_pos : 0 < 1 - x := by linarith
  have h1x_le : 1 - x ≤ 1 := by linarith
  rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos (le_of_lt h1x_pos) h1x_le)]
  -- `-log(1 - x) = log(1 / (1 - x)) ≤ 1/(1 - x) - 1 = x / (1 - x) ≤ 2 x`
  have hlog_inv : -Real.log (1 - x) = Real.log ((1 - x)⁻¹) := by rw [Real.log_inv]
  rw [hlog_inv]
  have hle1 : Real.log ((1 - x)⁻¹) ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x_pos)
  have hle2 : (1 - x)⁻¹ - 1 ≤ 2 * x := by
    have hEq : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [ne_of_gt h1x_pos]; ring
    rw [hEq, div_le_iff₀ h1x_pos]
    nlinarith
  linarith

theorem hasProd_twinPrime :
    HasProd (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      (1 : ℝ) - 1 / (((p : ℕ) : ℝ) - 1) ^ 2)
      (Real.exp (∑' p : {p : ℕ // p.Prime ∧ 2 < p},
        Real.log (1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2))) := by
  have hsum := summable_log_twinPrime.hasSum
  have hexp := hsum.rexp
  have hEq : (Real.exp ∘ fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      Real.log (1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2)) =
      fun p : {p : ℕ // p.Prime ∧ 2 < p} => (1 : ℝ) - 1 / (((p : ℕ) : ℝ) - 1) ^ 2 := by
    funext p
    exact Real.exp_log (twinPrimeFactor_pos p.2.2)
  rwa [hEq] at hexp

theorem multipliable_twinPrime :
    Multipliable (fun p : {p : ℕ // p.Prime ∧ 2 < p} =>
      (1 : ℝ) - 1 / (((p : ℕ) : ℝ) - 1) ^ 2) :=
  ⟨_, hasProd_twinPrime⟩

theorem twinPrimeConst_pos : 0 < twinPrimeConst := by
  unfold twinPrimeConst
  rw [hasProd_twinPrime.tprod_eq]
  exact Real.exp_pos _

theorem twinPrimeConst_le_one : twinPrimeConst ≤ 1 := by
  unfold twinPrimeConst
  rw [hasProd_twinPrime.tprod_eq]
  apply Real.exp_le_one_iff.mpr
  apply tsum_nonpos
  intro p
  have hp3 : (3 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.2
  have hpos := twinPrimeFactor_pos p.2.2
  have hle : (1 : ℝ) - 1 / (((p : ℕ) : ℝ) - 1) ^ 2 ≤ 1 := by
    have : 0 ≤ 1 / (((p : ℕ) : ℝ) - 1) ^ 2 := by positivity
    linarith
  exact Real.log_nonpos (le_of_lt hpos) hle

theorem tendsto_twinPrimePartial :
    Filter.Tendsto twinPrimePartial Filter.atTop (nhds twinPrimeConst) := by
  have hp := hasProd_twinPrime
  rw [← hp.tprod_eq] at hp
  change Filter.Tendsto (fun s : Finset {p : ℕ // p.Prime ∧ 2 < p} =>
    ∏ p ∈ s, ((1 : ℝ) - 1 / (((p : ℕ) : ℝ) - 1) ^ 2)) Filter.atTop (nhds twinPrimeConst) at hp
  let emb : ℕ → Finset {p : ℕ // p.Prime ∧ 2 < p} := fun w =>
    ((Finset.range w).filter (fun p => p.Prime ∧ 2 < p)).attach.map
      ⟨fun x => ⟨x.1, by exact (Finset.mem_filter.mp x.2).2⟩, by
        intro a b h
        apply Subtype.ext
        exact congrArg (fun z : {p : ℕ // p.Prime ∧ 2 < p} => z.1) h⟩
  have hemb_tendsto : Filter.Tendsto emb Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup (fun p : {p : ℕ // p.Prime ∧ 2 < p} => (p : ℕ)) + 1, fun w hw => ?_⟩
    intro p hp_mem
    simp only [emb, Finset.mem_map, Finset.mem_attach, true_and]
    have hlt : (p : ℕ) < w := by
      have hle : (p : ℕ) ≤ s.sup (fun q : {p : ℕ // p.Prime ∧ 2 < p} => (q : ℕ)) :=
        Finset.le_sup (f := fun q : {p : ℕ // p.Prime ∧ 2 < p} => (q : ℕ)) hp_mem
      omega
    exact ⟨⟨(p : ℕ), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, p.2⟩⟩, Subtype.ext rfl⟩
  have hcomp := hp.comp hemb_tendsto
  refine hcomp.congr fun w => ?_
  simp only [Function.comp_apply, emb, Finset.prod_map, twinPrimePartial]
  exact Finset.prod_attach ((Finset.range w).filter (fun p => p.Prime ∧ 2 < p))
    (fun p : ℕ => (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2)

private theorem summable_inv_sub_one_cube :
    Summable (fun p : {p : ℕ // p.Prime} => (1 : ℝ) / (((p : ℕ) : ℝ) - 1) ^ 3) := by
  have hnat : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 3)) := by
    simp [one_div]
  have hinj : Function.Injective (fun p : {p : ℕ // p.Prime} => (p : ℕ) - 1) := by
    intro a b hab
    dsimp at hab
    apply Subtype.ext
    have ha := a.2.two_le
    have hb := b.2.two_le
    omega
  have hcomp := hnat.comp_injective hinj
  refine hcomp.congr fun p => ?_
  have hp1 : 1 ≤ (p : ℕ) := by have := p.2.two_le; omega
  simp [Nat.cast_sub hp1]

private theorem summable_log_goldbach :
    Summable (fun p : {p : ℕ // p.Prime} =>
      Real.log (1 + 1 / (((p : ℕ) : ℝ) - 1) ^ 3)) := by
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) summable_inv_sub_one_cube
  · apply Real.log_nonneg
    have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
    have hp1 : (0 : ℝ) < ((p : ℕ) : ℝ) - 1 := by linarith
    have : 0 ≤ 1 / (((p : ℕ) : ℝ) - 1) ^ 3 := by positivity
    linarith
  · have hpos := goldbachFactor_pos p.2
    have := Real.log_le_sub_one_of_pos hpos
    linarith

theorem hasProd_goldbach :
    HasProd (fun p : {p : ℕ // p.Prime} =>
      (1 : ℝ) + 1 / (((p : ℕ) : ℝ) - 1) ^ 3)
      (Real.exp (∑' p : {p : ℕ // p.Prime},
        Real.log (1 + 1 / (((p : ℕ) : ℝ) - 1) ^ 3))) := by
  have hsum := summable_log_goldbach.hasSum
  have hexp := hsum.rexp
  have hEq : (Real.exp ∘ fun p : {p : ℕ // p.Prime} =>
      Real.log (1 + 1 / (((p : ℕ) : ℝ) - 1) ^ 3)) =
      fun p : {p : ℕ // p.Prime} => (1 : ℝ) + 1 / (((p : ℕ) : ℝ) - 1) ^ 3 := by
    funext p
    exact Real.exp_log (goldbachFactor_pos p.2)
  rwa [hEq] at hexp

theorem multipliable_goldbach :
    Multipliable (fun p : {p : ℕ // p.Prime} =>
      (1 : ℝ) + 1 / (((p : ℕ) : ℝ) - 1) ^ 3) :=
  ⟨_, hasProd_goldbach⟩

theorem goldbachConst_pos : 0 < goldbachConst := by
  unfold goldbachConst
  rw [hasProd_goldbach.tprod_eq]
  exact Real.exp_pos _

theorem tendsto_goldbachPartial :
    Filter.Tendsto goldbachPartial Filter.atTop (nhds goldbachConst) := by
  have hp := hasProd_goldbach
  rw [← hp.tprod_eq] at hp
  change Filter.Tendsto (fun s : Finset {p : ℕ // p.Prime} =>
    ∏ p ∈ s, ((1 : ℝ) + 1 / (((p : ℕ) : ℝ) - 1) ^ 3)) Filter.atTop (nhds goldbachConst) at hp
  let emb : ℕ → Finset {p : ℕ // p.Prime} := fun w =>
    ((Finset.range w).filter Nat.Prime).attach.map
      ⟨fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩, by
        intro a b h
        apply Subtype.ext
        have h1 : (a : ℕ) = (b : ℕ) := congrArg (fun z : {p : ℕ // p.Prime} => z.1) h
        exact h1⟩
  have hemb_tendsto : Filter.Tendsto emb Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup (fun p : {p : ℕ // p.Prime} => (p : ℕ)) + 1, fun w hw => ?_⟩
    intro p hp_mem
    simp only [emb, Finset.mem_map, Finset.mem_attach, true_and]
    have hlt : (p : ℕ) < w := by
      have hle : (p : ℕ) ≤ s.sup (fun q : {p : ℕ // p.Prime} => (q : ℕ)) :=
        Finset.le_sup (f := fun q : {p : ℕ // p.Prime} => (q : ℕ)) hp_mem
      omega
    exact ⟨⟨(p : ℕ), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, p.2⟩⟩, Subtype.ext rfl⟩
  have hcomp := hp.comp hemb_tendsto
  refine hcomp.congr fun w => ?_
  simp only [Function.comp_apply, emb, Finset.prod_map, goldbachPartial]
  exact Finset.prod_attach ((Finset.range w).filter Nat.Prime)
    (fun p : ℕ => (1 : ℝ) + 1 / ((p : ℝ) - 1) ^ 3)

/-- Singular factor `∏_{p ∣ n, p > 2} (p - 1)/(p - 2)`. -/
noncomputable def singularFactor (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))

theorem one_le_singularFactor (n : ℕ) : 1 ≤ singularFactor n := by
  unfold singularFactor
  apply one_le_finset_prod
  intro p hp
  have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
  rw [one_le_div (by linarith)]
  linarith

theorem singularSeries_eq_two_twinPrimeConst_mul (n : ℕ) :
    singularSeries n = 2 * twinPrimeConst * singularFactor n := rfl

theorem singularSeries_ge_two_twinPrimeConst (n : ℕ) :
    2 * twinPrimeConst ≤ singularSeries n := by
  rw [singularSeries_eq_two_twinPrimeConst_mul]
  have h2c : 0 ≤ 2 * twinPrimeConst := by linarith [twinPrimeConst_pos]
  nlinarith [one_le_singularFactor n]

theorem singularSeries_pos (n : ℕ) : 0 < singularSeries n :=
  lt_of_lt_of_le (by linarith [twinPrimeConst_pos]) (singularSeries_ge_two_twinPrimeConst n)

/-! ## Section 3: Primorial approximant `F_W(n)`, CRT factorization, and period mean square -/

/-- The `W`-rough primorial approximant `F_W(n)` for `W = primorial w`. -/
noncomputable def primorialApprox (w n : ℕ) : ℝ :=
  ((primorial w : ℝ) / ((Nat.totient (primorial w) : ℝ) ^ 2)) *
    (((Finset.range (primorial w)).filter
      (fun a => Nat.Coprime a (primorial w) ∧ Nat.Coprime (n + primorial w - a) (primorial w))).card : ℝ)

/-- Number of residues `a mod M` with `gcd(a, M) = 1` and `gcd(n - a, M) = 1`. -/
def coprimePairResidueCount (M n : ℕ) : ℕ :=
  ((Finset.range M).filter (fun a => Nat.Coprime a M ∧ Nat.Coprime (n + M - a) M)).card

theorem coprimePairResidueCount_mod (M n : ℕ) (hM : 0 < M) :
    coprimePairResidueCount M n = coprimePairResidueCount M (n % M) := by
  unfold coprimePairResidueCount
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun ha => and_congr_right fun _ => ?_
  have h1 : (n + M - a) % M = (n % M + M - a) % M := by
    have hge1 : a ≤ n + M := by omega
    have hge2 : a ≤ n % M + M := by omega
    have hmod : (n + M - a) + a = n + M := Nat.sub_add_cancel hge1
    have hmod2 : (n % M + M - a) + a = n % M + M := Nat.sub_add_cancel hge2
    have hq : n = M * (n / M) + n % M := (Nat.div_add_mod n M).symm
    have hdiff : n + M - a = M * (n / M) + (n % M + M - a) := by omega
    rw [hdiff, Nat.mul_add_mod]
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, h1,
    ← Nat.gcd_rec, Nat.gcd_comm, ← Nat.coprime_iff_gcd_eq_one]

theorem primorialApprox_periodic (w n : ℕ) :
    primorialApprox w (n + primorial w) = primorialApprox w n := by
  unfold primorialApprox
  have hM := primorial_pos w
  change ((primorial w : ℝ) / ((Nat.totient (primorial w) : ℝ) ^ 2)) *
      (coprimePairResidueCount (primorial w) (n + primorial w) : ℝ) =
    ((primorial w : ℝ) / ((Nat.totient (primorial w) : ℝ) ^ 2)) *
      (coprimePairResidueCount (primorial w) n : ℝ)
  rw [coprimePairResidueCount_mod _ _ hM, Nat.add_mod_right,
    ← coprimePairResidueCount_mod _ _ hM]

theorem coprimePairResidueCount_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    coprimePairResidueCount p n = if p ∣ n then p - 1 else p - 2 := by
  unfold coprimePairResidueCount
  have hp_pos : 0 < p := hp.pos
  have hp2 : 2 ≤ p := hp.two_le
  have hcop_iff : ∀ a < p, (Nat.Coprime a p ∧ Nat.Coprime (n + p - a) p) ↔
      (a ≠ 0 ∧ a ≠ n % p) := by
    intro a ha
    have ha_cop : Nat.Coprime a p ↔ a ≠ 0 := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      constructor
      · intro hndvd ha0; subst ha0; exact hndvd (dvd_zero p)
      · intro hne hdvd; exact hne (Nat.eq_zero_of_dvd_of_lt hdvd ha)
    have hna_cop : Nat.Coprime (n + p - a) p ↔ a ≠ n % p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      have hdiv : p ∣ (n + p - a) ↔ a = n % p := by
        have hq : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
        have hdiff : n + p - a = p * (n / p) + (n % p + p - a) := by omega
        rw [hdiff, Nat.dvd_add_right (dvd_mul_right p _)]
        have hlt : n % p < p := Nat.mod_lt n hp_pos
        constructor
        · intro hd
          rcases hd with ⟨k, hk⟩
          have hk_le : k ≤ 1 := by
            by_contra hgt
            have h2 : 2 ≤ k := by omega
            have hmul : p * 2 ≤ p * k := Nat.mul_le_mul_left p h2
            omega
          have hk_ge : 1 ≤ k := by
            by_contra h0
            have : k = 0 := by omega
            subst this; omega
          have : k = 1 := by omega
          subst this; omega
        · intro heq; subst heq; simp
      exact not_congr hdiv
    exact and_congr ha_cop hna_cop
  have hset : (Finset.range p).filter (fun a => Nat.Coprime a p ∧ Nat.Coprime (n + p - a) p) =
      ((Finset.range p).erase 0).erase (n % p) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨ha, hcop⟩
      have ⟨h1, h2⟩ := (hcop_iff a ha).mp hcop
      exact ⟨h2, h1, ha⟩
    · rintro ⟨h2, h1, ha⟩
      exact ⟨ha, (hcop_iff a ha).mpr ⟨h1, h2⟩⟩
  rw [hset]
  split_ifs with hdvd
  · have hmod0 : n % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [hmod0, Finset.erase_idem, Finset.card_erase_of_mem (Finset.mem_range.mpr hp_pos),
      Finset.card_range]
  · have hmod_ne : n % p ≠ 0 := fun h => hdvd (Nat.dvd_of_mod_eq_zero h)
    have hmem : n % p ∈ (Finset.range p).erase 0 :=
      Finset.mem_erase.mpr ⟨hmod_ne, Finset.mem_range.mpr (Nat.mod_lt n hp_pos)⟩
    rw [Finset.card_erase_of_mem hmem,
      Finset.card_erase_of_mem (Finset.mem_range.mpr hp_pos), Finset.card_range]
    omega

theorem coprimePairResidueCount_mul {M₁ M₂ : ℕ} (hcop : Nat.Coprime M₁ M₂)
    (h1 : 0 < M₁) (h2 : 0 < M₂) (n : ℕ) :
    coprimePairResidueCount (M₁ * M₂) n =
      coprimePairResidueCount M₁ n * coprimePairResidueCount M₂ n := by
  unfold coprimePairResidueCount
  rw [← Finset.card_product]
  refine Finset.card_bij (fun a _ => (a % M₁, a % M₂)) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at ha ⊢
    rcases ha with ⟨hlt, hca, hcna⟩
    have hca1 : Nat.Coprime a M₁ := hca.coprime_dvd_right (dvd_mul_right M₁ M₂)
    have hca2 : Nat.Coprime a M₂ := hca.coprime_dvd_right (dvd_mul_left M₂ M₁)
    have hcna1 : Nat.Coprime (n + M₁ * M₂ - a) M₁ := hcna.coprime_dvd_right (dvd_mul_right M₁ M₂)
    have hcna2 : Nat.Coprime (n + M₁ * M₂ - a) M₂ := hcna.coprime_dvd_right (dvd_mul_left M₂ M₁)
    have hmod1 : (n + M₁ - a % M₁) % M₁ = (n + M₁ * M₂ - a) % M₁ := by
      have hq : a = M₁ * (a / M₁) + a % M₁ := (Nat.div_add_mod a M₁).symm
      have hge1 : a % M₁ ≤ n + M₁ := le_trans (le_of_lt (Nat.mod_lt a h1)) (Nat.le_add_left _ _)
      have hge2 : a ≤ n + M₁ * M₂ := le_trans (le_of_lt hlt) (Nat.le_add_left _ _)
      have hcong : ((n + M₁ - a % M₁ : ℕ) : ℤ) ≡ ((n + M₁ * M₂ - a : ℕ) : ℤ) [ZMOD (M₁ : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨(M₂ : ℤ) - 1 - ((a / M₁ : ℕ) : ℤ), ?_⟩
        rw [Nat.cast_sub hge2, Nat.cast_sub hge1]
        have hqZ : (a : ℤ) = (M₁ : ℤ) * ((a / M₁ : ℕ) : ℤ) + ((a % M₁ : ℕ) : ℤ) := by exact_mod_cast hq
        push_cast; linarith
      exact_mod_cast hcong
    have hmod2 : (n + M₂ - a % M₂) % M₂ = (n + M₁ * M₂ - a) % M₂ := by
      have hq : a = M₂ * (a / M₂) + a % M₂ := (Nat.div_add_mod a M₂).symm
      have hge1 : a % M₂ ≤ n + M₂ := le_trans (le_of_lt (Nat.mod_lt a h2)) (Nat.le_add_left _ _)
      have hge2 : a ≤ n + M₁ * M₂ := le_trans (le_of_lt hlt) (Nat.le_add_left _ _)
      have hcong : ((n + M₂ - a % M₂ : ℕ) : ℤ) ≡ ((n + M₁ * M₂ - a : ℕ) : ℤ) [ZMOD (M₂ : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨(M₁ : ℤ) - 1 - ((a / M₂ : ℕ) : ℤ), ?_⟩
        rw [Nat.cast_sub hge2, Nat.cast_sub hge1]
        have hqZ : (a : ℤ) = (M₂ : ℤ) * ((a / M₂ : ℕ) : ℤ) + ((a % M₂ : ℕ) : ℤ) := by exact_mod_cast hq
        push_cast; linarith
      exact_mod_cast hcong
    refine ⟨⟨Nat.mod_lt a h1, ?_, ?_⟩, ⟨Nat.mod_lt a h2, ?_, ?_⟩⟩
    · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, Nat.mod_mod]
      rwa [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec] at hca1
    · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod1]
      rwa [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec] at hcna1
    · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, Nat.mod_mod]
      rwa [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec] at hca2
    · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod2]
      rwa [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec] at hcna2
  · intro a₁ ha₁ a₂ ha₂ heq
    have hlt₁ := (Finset.mem_range.mp (Finset.mem_filter.mp ha₁).1)
    have hlt₂ := (Finset.mem_range.mp (Finset.mem_filter.mp ha₂).1)
    have hm1 : a₁ ≡ a₂ [MOD M₁] := congrArg Prod.fst heq
    have hm2 : a₁ ≡ a₂ [MOD M₂] := congrArg Prod.snd heq
    have hm : a₁ ≡ a₂ [MOD M₁ * M₂] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm1, hm2⟩
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hm
  · rintro ⟨b₁, b₂⟩ hb
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hb
    rcases hb with ⟨⟨hb1, hcb1, hcn1⟩, ⟨hb2, hcb2, hcn2⟩⟩
    let c := Nat.chineseRemainder hcop b₁ b₂
    let a := c.1 % (M₁ * M₂)
    have ha_lt : a < M₁ * M₂ := Nat.mod_lt _ (Nat.mul_pos h1 h2)
    have ha1 : a % M₁ = b₁ := by
      have h1' : a ≡ c.1 [MOD M₁] := (Nat.mod_modEq c.1 (M₁ * M₂)).of_dvd (dvd_mul_right M₁ M₂)
      have h2' : a ≡ b₁ [MOD M₁] := h1'.trans c.2.1
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hb1] at h2'
    have ha2 : a % M₂ = b₂ := by
      have h1' : a ≡ c.1 [MOD M₂] := (Nat.mod_modEq c.1 (M₁ * M₂)).of_dvd (dvd_mul_left M₂ M₁)
      have h2' : a ≡ b₂ [MOD M₂] := h1'.trans c.2.2
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hb2] at h2'
    refine ⟨a, ?_, Prod.ext ha1 ha2⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨ha_lt, Nat.Coprime.mul_right ?_ ?_, Nat.Coprime.mul_right ?_ ?_⟩
    · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, ha1]
      rwa [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, Nat.mod_eq_of_lt hb1] at hcb1
    · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, ha2]
      rwa [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, Nat.mod_eq_of_lt hb2] at hcb2
    · have hmod1 : (n + M₁ * M₂ - a) % M₁ = (n + M₁ - b₁) % M₁ := by
        have hq : a = M₁ * (a / M₁) + b₁ := by rw [← ha1]; exact (Nat.div_add_mod a M₁).symm
        have hge1 : b₁ ≤ n + M₁ := le_trans (le_of_lt hb1) (Nat.le_add_left _ _)
        have hge2 : a ≤ n + M₁ * M₂ := le_trans (le_of_lt ha_lt) (Nat.le_add_left _ _)
        have hcong : ((n + M₁ * M₂ - a : ℕ) : ℤ) ≡ ((n + M₁ - b₁ : ℕ) : ℤ) [ZMOD (M₁ : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          refine ⟨((a / M₁ : ℕ) : ℤ) + 1 - (M₂ : ℤ), ?_⟩
          rw [Nat.cast_sub hge2, Nat.cast_sub hge1]
          have hqZ : (a : ℤ) = (M₁ : ℤ) * ((a / M₁ : ℕ) : ℤ) + (b₁ : ℤ) := by exact_mod_cast hq
          push_cast; linarith
        exact_mod_cast hcong
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod1]
      rwa [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec] at hcn1
    · have hmod2 : (n + M₁ * M₂ - a) % M₂ = (n + M₂ - b₂) % M₂ := by
        have hq : a = M₂ * (a / M₂) + b₂ := by rw [← ha2]; exact (Nat.div_add_mod a M₂).symm
        have hge1 : b₂ ≤ n + M₂ := le_trans (le_of_lt hb2) (Nat.le_add_left _ _)
        have hge2 : a ≤ n + M₁ * M₂ := le_trans (le_of_lt ha_lt) (Nat.le_add_left _ _)
        have hcong : ((n + M₁ * M₂ - a : ℕ) : ℤ) ≡ ((n + M₂ - b₂ : ℕ) : ℤ) [ZMOD (M₂ : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          refine ⟨((a / M₂ : ℕ) : ℤ) + 1 - (M₁ : ℤ), ?_⟩
          rw [Nat.cast_sub hge2, Nat.cast_sub hge1]
          have hqZ : (a : ℤ) = (M₂ : ℤ) * ((a / M₂ : ℕ) : ℤ) + (b₂ : ℤ) := by exact_mod_cast hq
          push_cast; linarith
        exact_mod_cast hcong
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod2]
      rwa [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec] at hcn2

theorem coprimePairResidueCount_primorial (w n : ℕ) :
    coprimePairResidueCount (primorial w) n =
      ∏ p ∈ (Finset.range w).filter Nat.Prime, (if p ∣ n then p - 1 else p - 2) := by
  suffices h : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      coprimePairResidueCount (∏ p ∈ s, p) n = ∏ p ∈ s, (if p ∣ n then p - 1 else p - 2) by
    exact h _ (fun p hp => (Finset.mem_filter.mp hp).2)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp [coprimePairResidueCount]
  | @insert p s hp_not ih =>
    intro hprimes
    have hp : p.Prime := hprimes p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hprimes q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hs q hq)).mpr (fun heq => hp_not (heq ▸ hq))
    have hs_pos : 0 < ∏ q ∈ s, q := Finset.prod_pos fun q hq => (hs q hq).pos
    rw [Finset.prod_insert hp_not, coprimePairResidueCount_mul hcop hp.pos hs_pos n,
      coprimePairResidueCount_prime hp n, ih hs, Finset.prod_insert hp_not]

/-- Truncated singular factor `∏_{2 < p < w, p ∣ n} (p - 1) / (p - 2)`. -/
noncomputable def singularFactorTrunc (w n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors.filter (fun p => 2 < p ∧ p < w), (((p : ℝ) - 1) / ((p : ℝ) - 2))

/-- Local Euler factor of `F_W(n)` at an odd prime `p`: `p / (p - 1)` if `p ∣ n`, else `1 - 1/(p-1)^2`. -/
noncomputable def primorialLocalFactor (p n : ℕ) : ℝ :=
  if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2

theorem primorialApprox_eq_localProd {w n : ℕ} (hw : 3 ≤ w) (hn : Even n) :
    primorialApprox w n =
      2 * ∏ p ∈ (Finset.range w).filter (fun p => p.Prime ∧ 2 < p), primorialLocalFactor p n := by
  unfold primorialApprox
  change ((primorial w : ℝ) / ((Nat.totient (primorial w) : ℝ) ^ 2)) *
      (coprimePairResidueCount (primorial w) n : ℝ) = _
  rw [totient_primorial, coprimePairResidueCount_primorial]
  unfold primorial
  push_cast
  have h2mem : 2 ∈ (Finset.range w).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have hodd_eq : ((Finset.range w).filter Nat.Prime).erase 2 =
      (Finset.range w).filter (fun p => p.Prime ∧ 2 < p) := by
    ext p
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hne, hlt, hp⟩; exact ⟨hlt, hp, by have := hp.two_le; omega⟩
    · rintro ⟨hlt, hp, h2⟩; exact ⟨by omega, hlt, hp⟩
  rw [← Finset.mul_prod_erase _ _ h2mem, ← Finset.mul_prod_erase _ _ h2mem,
    ← Finset.mul_prod_erase _ _ h2mem, hodd_eq]
  have h2dvd : 2 ∣ n := even_iff_two_dvd.mp hn
  simp only [h2dvd, ↓reduceIte, Nat.cast_ofNat]
  norm_num
  rw [mul_div_assoc, mul_assoc, ← Finset.prod_pow, ← Finset.prod_div_distrib,
    ← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hp2 : 2 < p := (Finset.mem_filter.mp hp).2.2
  have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  unfold primorialLocalFactor
  split_ifs with hdvd
  · rw [Nat.cast_sub (by omega : 1 ≤ p)]; push_cast
    field_simp [hp1_ne]
  · rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 2 ≤ p)]; push_cast
    field_simp [hp1_ne]; ring

theorem primorialApprox_eq_euler {w n : ℕ} (hw : 3 ≤ w) (hn : Even n) (hn0 : n ≠ 0) :
    primorialApprox w n = 2 * twinPrimePartial w * singularFactorTrunc w n := by
  rw [primorialApprox_eq_localProd hw hn, mul_assoc]
  congr 1
  have htrunc : singularFactorTrunc w n =
      ∏ p ∈ (Finset.range w).filter (fun p => p.Prime ∧ 2 < p),
        (if p ∣ n then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) := by
    unfold singularFactorTrunc
    rw [← Finset.prod_filter]
    congr 1
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_range]
    constructor
    · rintro ⟨⟨hp, hdvd, _⟩, h2, hlt⟩; exact ⟨⟨hlt, hp, h2⟩, hdvd⟩
    · rintro ⟨⟨hlt, hp, h2⟩, hdvd⟩; exact ⟨⟨hp, hdvd, hn0⟩, h2, hlt⟩
  rw [htrunc, twinPrimePartial, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp2 : 2 < p := (Finset.mem_filter.mp hp).2.2
  have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  have hp2_ne : (p : ℝ) - 2 ≠ 0 := by linarith
  unfold primorialLocalFactor
  split_ifs with hdvd
  · field_simp [hp1_ne, hp2_ne]; ring
  · ring

theorem primorialApprox_nonneg (w n : ℕ) : 0 ≤ primorialApprox w n := by
  unfold primorialApprox; positivity

theorem primorialApprox_eq_zero_of_odd {w n : ℕ} (hw : 3 ≤ w) (hn : Odd n) :
    primorialApprox w n = 0 := by
  unfold primorialApprox
  change ((primorial w : ℝ) / ((Nat.totient (primorial w) : ℝ) ^ 2)) *
      (coprimePairResidueCount (primorial w) n : ℝ) = 0
  rw [coprimePairResidueCount_primorial]
  have h2mem : 2 ∈ (Finset.range w).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have h2ndvd : ¬ (2 ∣ n) := by
    rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hn
  have hprod0 : ∏ p ∈ (Finset.range w).filter Nat.Prime, (if p ∣ n then p - 1 else p - 2) = 0 := by
    rw [← Finset.mul_prod_erase _ _ h2mem]
    simp [h2ndvd]
  rw [hprod0]; simp

/-- Exact mean square over a full period `[0, W)`:
`(1 / W) * ∑_{n < W, Even n} F_W(n)^2 = goldbachPartial w`. -/
theorem period_meanSq_primorialApprox {w : ℕ} (hw : 3 ≤ w) :
    (1 / (primorial w : ℝ)) *
      ∑ n ∈ (Finset.range (primorial w)).filter Even, (primorialApprox w n) ^ 2 =
    goldbachPartial w := by
  -- First prove the general multiplicative CRT average over `range (∏ p ∈ s, p)` for odd primes `s`
  have hcrt : ∀ (s : Finset ℕ), (∀ p ∈ s, p.Prime ∧ 2 < p) →
      ∑ n ∈ Finset.range (∏ p ∈ s, p), (∏ p ∈ s, primorialLocalFactor p n) ^ 2 =
        ∏ p ∈ s, ((p : ℝ) * (1 + 1 / ((p : ℝ) - 1) ^ 3)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _; simp
    | @insert p s hp_not ih =>
      intro hs
      have hp : p.Prime := (hs p (Finset.mem_insert_self p s)).1
      have hp2 : 2 < p := (hs p (Finset.mem_insert_self p s)).2
      have hs' : ∀ q ∈ s, q.Prime ∧ 2 < q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
        Nat.Coprime.prod_right fun q hq =>
          (Nat.coprime_primes hp (hs' q hq).1).mpr (fun heq => hp_not (heq ▸ hq))
      have hs_pos : 0 < ∏ q ∈ s, q := Finset.prod_pos fun q hq => (hs' q hq).1.pos
      rw [Finset.prod_insert hp_not, Finset.prod_insert hp_not]
      -- Biject `range (p * M)` with `range p × range M` via CRT `n ↦ (n % p, n % M)`
      let M := ∏ q ∈ s, q
      have hbij : ∑ n ∈ Finset.range (p * M),
          (∏ q ∈ insert p s, primorialLocalFactor q n) ^ 2 =
          ∑ x ∈ Finset.range p ×ˢ Finset.range M,
            (primorialLocalFactor p x.1) ^ 2 * (∏ q ∈ s, primorialLocalFactor q x.2) ^ 2 := by
        refine Finset.sum_bij (fun n _ => (n % p, n % M)) ?_ ?_ ?_ ?_
        · intro n _
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hp.pos),
            Finset.mem_range.mpr (Nat.mod_lt n hs_pos)⟩
        · intro n₁ hn₁ n₂ hn₂ heq
          have hm1 : n₁ ≡ n₂ [MOD p] := congrArg Prod.fst heq
          have hm2 : n₁ ≡ n₂ [MOD M] := congrArg Prod.snd heq
          have hm := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm1, hm2⟩
          rwa [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hn₁),
            Nat.mod_eq_of_lt (Finset.mem_range.mp hn₂)] at hm
        · rintro ⟨a, b⟩ hab
          have ⟨ha, hb⟩ := Finset.mem_product.mp hab
          have ha' := Finset.mem_range.mp ha
          have hb' := Finset.mem_range.mp hb
          let c := Nat.chineseRemainder hcop a b
          refine ⟨c.1 % (p * M), Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hp.pos hs_pos)), ?_⟩
          apply Prod.ext
          · have h1 : c.1 % (p * M) ≡ c.1 [MOD p] :=
              (Nat.mod_modEq c.1 (p * M)).of_dvd (dvd_mul_right p M)
            have h2 := h1.trans c.2.1
            rwa [Nat.ModEq, Nat.mod_eq_of_lt ha'] at h2
          · have h1 : c.1 % (p * M) ≡ c.1 [MOD M] :=
              (Nat.mod_modEq c.1 (p * M)).of_dvd (dvd_mul_left M p)
            have h2 := h1.trans c.2.2
            rwa [Nat.ModEq, Nat.mod_eq_of_lt hb'] at h2
        · intro n _
          rw [Finset.prod_insert hp_not, mul_pow]
          congr 1
          · unfold primorialLocalFactor
            have : (p ∣ n) ↔ (p ∣ n % p) := by
              rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod]
            simp [this]
          · congr 1
            apply Finset.prod_congr rfl
            intro q hq
            have hqM : q ∣ M := Finset.dvd_prod_of_mem _ hq
            unfold primorialLocalFactor
            have : (q ∣ n) ↔ (q ∣ n % M) := by
              have hmod : n % q = (n % M) % q := (Nat.mod_mod_of_dvd n hqM).symm
              rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hmod]
            simp [this]
      rw [hbij, Finset.sum_product]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [ih hs']
      congr 1
      -- Compute `∑ a ∈ range p, (primorialLocalFactor p a)^2 = p * (1 + 1 / (p - 1)^3)`
      have h0mem : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.pos
      rw [← Finset.add_sum_erase _ _ h0mem]
      have h0val : (primorialLocalFactor p 0) ^ 2 = ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := by
        simp [primorialLocalFactor]
      have hrest : ∑ a ∈ (Finset.range p).erase 0, (primorialLocalFactor p a) ^ 2 =
          ((p : ℝ) - 1) * (1 - 1 / ((p : ℝ) - 1) ^ 2) ^ 2 := by
        have hconst : ∀ a ∈ (Finset.range p).erase 0,
            (primorialLocalFactor p a) ^ 2 = (1 - 1 / ((p : ℝ) - 1) ^ 2) ^ 2 := by
          intro a ha
          have ha_ne : a ≠ 0 := (Finset.mem_erase.mp ha).1
          have ha_lt : a < p := Finset.mem_range.mp (Finset.mem_erase.mp ha).2
          have hndvd : ¬ (p ∣ a) := fun hd => ha_ne (Nat.eq_zero_of_dvd_of_lt hd ha_lt)
          simp [primorialLocalFactor, hndvd]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem h0mem,
          Finset.card_range, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ p)]
        push_cast; rfl
      rw [h0val, hrest]
      have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hp1]; ring
  -- Now relate `(Finset.range (primorial w)).filter Even` to `Finset.range M` where `primorial w = 2 * M`
  let s := (Finset.range w).filter (fun p => p.Prime ∧ 2 < p)
  have h2mem : 2 ∈ (Finset.range w).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have hs_eq : ((Finset.range w).filter Nat.Prime).erase 2 = s := by
    ext p
    simp only [s, Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hne, hlt, hp⟩; exact ⟨hlt, hp, by have := hp.two_le; omega⟩
    · rintro ⟨hlt, hp, h2⟩; exact ⟨by omega, hlt, hp⟩
  have hW_eq : primorial w = 2 * ∏ p ∈ s, p := by
    unfold primorial
    rw [← Finset.mul_prod_erase _ _ h2mem, hs_eq]
  have hs_primes : ∀ p ∈ s, p.Prime ∧ 2 < p := fun p hp => (Finset.mem_filter.mp hp).2
  have hM_pos : 0 < ∏ p ∈ s, p := Finset.prod_pos fun p hp => (hs_primes p hp).1.pos
  have hsum_even : ∑ n ∈ (Finset.range (primorial w)).filter Even, (primorialApprox w n) ^ 2 =
      4 * ∑ m ∈ Finset.range (∏ p ∈ s, p), (∏ p ∈ s, primorialLocalFactor p m) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun n _ => n / 2) ?_ ?_ ?_ ?_
    · intro n hn
      have ⟨hlt, hev⟩ := Finset.mem_filter.mp hn
      rw [Finset.mem_range] at hlt ⊢
      rw [hW_eq] at hlt
      omega
    · intro n₁ hn₁ n₂ hn₂ heq
      have h1 := even_iff_two_dvd.mp (Finset.mem_filter.mp hn₁).2
      have h2 := even_iff_two_dvd.mp (Finset.mem_filter.mp hn₂).2
      omega
    · intro m hm
      have hlt := Finset.mem_range.mp hm
      refine ⟨2 * m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [hW_eq]; omega), ⟨m, by omega⟩⟩, by omega⟩
    · intro n hn
      have hev := (Finset.mem_filter.mp hn).2
      rw [primorialApprox_eq_localProd hw hev, mul_pow]
      have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
      rw [h4]
      congr 1
      congr 1
      apply Finset.prod_congr rfl
      intro p hp
      have hp_p := (hs_primes p hp).1
      have hp2 := (hs_primes p hp).2
      have h2dvd := even_iff_two_dvd.mp hev
      have hcop2p : Nat.Coprime p 2 := (Nat.coprime_primes hp_p Nat.prime_two).mpr (by omega)
      have hdvd_iff : (p ∣ n) ↔ (p ∣ n / 2) := by
        have hn_eq : n = 2 * (n / 2) := (Nat.mul_div_cancel' h2dvd).symm
        conv_lhs => rw [hn_eq]
        exact hcop2p.dvd_mul_left
      simp [primorialLocalFactor, hdvd_iff]
  rw [hsum_even, hcrt s hs_primes, Finset.prod_mul_distrib, hW_eq]
  unfold goldbachPartial
  rw [← Finset.mul_prod_erase _ _ h2mem, hs_eq]
  push_cast
  have h2fac : (1 : ℝ) + 1 / ((2 : ℝ) - 1) ^ 3 = 2 := by norm_num
  rw [h2fac]
  have hM_ne : (∏ p ∈ s, (p : ℝ)) ≠ 0 := by
    rw [← Nat.cast_prod]
    exact_mod_cast (ne_of_gt hM_pos)
  field_simp [hM_ne]; ring

/-! ## Section 4: Block mean-square convergence for `F_W` (G1-T3a) -/

/-- Upper bound on `F_W(n)` independent of `n`. -/
theorem primorialApprox_le (w n : ℕ) :
    primorialApprox w n ≤ (primorial w : ℝ) ^ 2 / ((Nat.totient (primorial w) : ℝ) ^ 2) := by
  unfold primorialApprox
  have hcard : (((Finset.range (primorial w)).filter
      (fun a => Nat.Coprime a (primorial w) ∧ Nat.Coprime (n + primorial w - a) (primorial w))).card : ℝ) ≤
      (primorial w : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hfac : 0 ≤ (primorial w : ℝ) / ((Nat.totient (primorial w) : ℝ) ^ 2) := by positivity
  have hm := mul_le_mul_of_nonneg_left hcard hfac
  calc _ ≤ (primorial w : ℝ) / ((Nat.totient (primorial w) : ℝ) ^ 2) * (primorial w : ℝ) := hm
    _ = _ := by ring

/-- Any `W`-periodic nonnegative function on `evenBlock X Y` has block sum within `O_W(1)` of
`(Y / W)` times its period sum. -/
theorem sum_evenBlock_periodic {W : ℕ} (hW : 0 < W) (hWev : Even W)
    (g : ℕ → ℝ) (hg_nn : ∀ n, 0 ≤ g n) (hg_per : ∀ n, g (n + W) = g n)
    (X Y : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    let P := ∑ n ∈ (Finset.range W).filter Even, g n
    let M := (Finset.range W).sup' ⟨0, Finset.mem_range.mpr hW⟩ g
    |∑ n ∈ evenBlock X Y, g n - (Y / (W : ℝ)) * P| ≤ ((W : ℝ) + 2) * M := by
  intro P M
  have hM_nn : 0 ≤ M := le_trans (hg_nn 0) (Finset.le_sup' g (Finset.mem_range.mpr hW))
  have hg_le_M : ∀ n, g n ≤ M := by
    intro n
    have hper_mod : g n = g (n % W) := by
      have hdiv : n = n % W + W * (n / W) := by have := Nat.div_add_mod n W; omega
      conv_lhs => rw [hdiv]
      induction (n / W) with
      | zero => simp
      | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hg_per, ih]
    rw [hper_mod]
    exact Finset.le_sup' g (Finset.mem_range.mpr (Nat.mod_lt n hW))
  -- Period invariance on any translated block `[a, a + W)`
  have hblock_per : ∀ a : ℕ, ∑ n ∈ (Finset.Ico a (a + W)).filter Even, g n = P := by
    intro a
    refine Finset.sum_bij (fun n _ => n % W) ?_ ?_ ?_ ?_
    · intro n hn
      have ⟨_, hev⟩ := Finset.mem_filter.mp hn
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hW), ?_⟩
      rw [even_iff_two_dvd] at hev hWev ⊢
      have hq : n = W * (n / W) + n % W := (Nat.div_add_mod n W).symm
      have : 2 ∣ W * (n / W) := dvd_mul_of_dvd_left hWev _
      exact (Nat.dvd_add_right this).mp (hq ▸ hev)
    · intro n₁ hn₁ n₂ hn₂ heq
      have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hn₁).1
      have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hn₂).1
      have hq1 := Nat.div_add_mod n₁ W
      have hq2 := Nat.div_add_mod n₂ W
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdiff : n₂ - n₁ < W := by omega
        have hdvd : W ∣ (n₂ - n₁) := by
          have : n₂ - n₁ = W * (n₂ / W - n₁ / W) := by
            rw [Nat.mul_sub]; omega
          exact ⟨n₂ / W - n₁ / W, this⟩
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      · have hdiff : n₁ - n₂ < W := by omega
        have hdvd : W ∣ (n₁ - n₂) := by
          have : n₁ - n₂ = W * (n₁ / W - n₂ / W) := by
            rw [Nat.mul_sub]; omega
          exact ⟨n₁ / W - n₂ / W, this⟩
        have := Nat.le_of_dvd (by omega) hdvd
        omega
    · intro r hr
      have ⟨hrlt, hrev⟩ := Finset.mem_filter.mp hr
      rw [Finset.mem_range] at hrlt
      let k := (a + W - 1 - r) / W
      -- Simply pick the unique `n ∈ [a, a + W)` with `n % W = r`
      let d := (r + W - a % W) % W
      let n := a + d
      have hd_lt : d < W := Nat.mod_lt _ hW
      have hn_mem : n ∈ Finset.Ico a (a + W) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hn_mod : n % W = r := by
        have ha_eq : a = W * (a / W) + a % W := (Nat.div_add_mod a W).symm
        have ha_lt : a % W < W := Nat.mod_lt a hW
        have hsum : (a % W + d) % W = r := by
          dsimp [d]
          rw [Nat.add_mod_mod, show a % W + (r + W - a % W) = r + W by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hrlt]
        have hn_mod' : n % W = (a % W + d) % W := by
          dsimp [n]; conv_lhs => rw [ha_eq]
          rw [Nat.add_assoc, Nat.mul_add_mod]
        rw [hn_mod', hsum]
      have hn_ev : Even n := by
        rw [even_iff_two_dvd] at hrev hWev ⊢
        have hq : n = W * (n / W) + r := by rw [← hn_mod]; exact (Nat.div_add_mod n W).symm
        rw [hq]
        exact dvd_add (dvd_mul_of_dvd_left hWev _) hrev
      exact ⟨n, Finset.mem_filter.mpr ⟨hn_mem, hn_ev⟩, hn_mod⟩
    · intro n _
      have hdiv : n = n % W + W * (n / W) := by have := Nat.div_add_mod n W; omega
      conv_lhs => rw [hdiv]
      induction (n / W) with
      | zero => simp
      | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hg_per, ih]
  -- Partition `intBlock X Y = Ico (⌊X⌋₊ + 1) (⌊X + Y⌋₊ + 1)` into `q` full periods + remainder `r < W`
  let a := ⌊X⌋₊ + 1
  let L := ⌊X + Y⌋₊ - ⌊X⌋₊
  have hmono : ⌊X⌋₊ ≤ ⌊X + Y⌋₊ := Nat.floor_mono (by linarith)
  have heven_eq : evenBlock X Y = (Finset.Ico a (a + L)).filter Even := by
    unfold evenBlock intBlock
    congr 1; ext n; simp only [Finset.mem_Ioc, Finset.mem_Ico, a, L]; omega
  let q := L / W
  let r := L % W
  have hL_eq : L = q * W + r := by dsimp [q, r]; have := Nat.div_add_mod L W; rw [Nat.mul_comm] at this; exact this.symm
  have hr_lt : r < W := Nat.mod_lt L hW
  have hsplit : ∑ n ∈ (Finset.Ico a (a + L)).filter Even, g n =
      (q : ℝ) * P + ∑ n ∈ (Finset.Ico (a + q * W) (a + L)).filter Even, g n := by
    have hsplit_q : ∀ k : ℕ, ∑ n ∈ (Finset.Ico a (a + k * W)).filter Even, g n = (k : ℝ) * P := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hdisj : Disjoint (Finset.Ico a (a + k * W)) (Finset.Ico (a + k * W) (a + (k + 1) * W)) :=
          Finset.Ico_disjoint_Ico_consecutive a (a + k * W) (a + (k + 1) * W)
        have hunion : Finset.Ico a (a + (k + 1) * W) =
            Finset.Ico a (a + k * W) ∪ Finset.Ico (a + k * W) (a + (k + 1) * W) :=
          (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right a (k * W))
            (Nat.add_le_add_left (Nat.mul_le_mul_right W (Nat.le_succ k)) a)).symm
        rw [hunion, Finset.filter_union,
          Finset.sum_union (Finset.disjoint_filter_filter hdisj), ih]
        have hstep : a + (k + 1) * W = (a + k * W) + W := by rw [Nat.succ_mul]; omega
        rw [hstep, hblock_per (a + k * W)]
        push_cast; ring
    have hdisj : Disjoint (Finset.Ico a (a + q * W)) (Finset.Ico (a + q * W) (a + L)) :=
      Finset.Ico_disjoint_Ico_consecutive a (a + q * W) (a + L)
    have hqW_le_L : q * W ≤ L := Nat.div_mul_le_self L W
    have hunion : Finset.Ico a (a + L) = Finset.Ico a (a + q * W) ∪ Finset.Ico (a + q * W) (a + L) :=
      (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right a (q * W)) (Nat.add_le_add_left hqW_le_L a)).symm
    rw [hunion, Finset.filter_union,
      Finset.sum_union (Finset.disjoint_filter_filter hdisj), hsplit_q q]
  rw [heven_eq, hsplit]
  -- Bound the remainder sum by `r * M ≤ W * M` and `|(q : ℝ) - Y / W| * P ≤ (1 + 1/W) * (W * M)`
  have hP_nn : 0 ≤ P := Finset.sum_nonneg fun n _ => hg_nn n
  have hP_le : P ≤ (W : ℝ) * M := by
    calc P ≤ ∑ _n ∈ (Finset.range W).filter Even, M := Finset.sum_le_sum fun n _ => hg_le_M n
      _ = (((Finset.range W).filter Even).card : ℝ) * M := by simp [nsmul_eq_mul]
      _ ≤ (W : ℝ) * M := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)) hM_nn
  have hrem_nn : 0 ≤ ∑ n ∈ (Finset.Ico (a + q * W) (a + L)).filter Even, g n :=
    Finset.sum_nonneg fun n _ => hg_nn n
  have hrem_le : ∑ n ∈ (Finset.Ico (a + q * W) (a + L)).filter Even, g n ≤ (r : ℝ) * M := by
    calc _ ≤ ∑ _n ∈ (Finset.Ico (a + q * W) (a + L)).filter Even, M :=
          Finset.sum_le_sum fun n _ => hg_le_M n
      _ = (((Finset.Ico (a + q * W) (a + L)).filter Even).card : ℝ) * M := by simp [nsmul_eq_mul]
      _ ≤ (r : ℝ) * M := by
          apply mul_le_mul_of_nonneg_right _ hM_nn
          have hcard : ((Finset.Ico (a + q * W) (a + L)).filter Even).card ≤ r := by
            refine (Finset.card_filter_le _ _).trans ?_
            rw [Nat.card_Ico]; omega
          exact_mod_cast hcard
  have hL_bounds : Y - 1 < (L : ℝ) ∧ (L : ℝ) < Y + 1 := by
    have h1 := Nat.floor_le hX
    have h2 := Nat.floor_le (show 0 ≤ X + Y by linarith)
    have h3 := Nat.lt_floor_add_one X
    have h4 := Nat.lt_floor_add_one (X + Y)
    dsimp [L]; rw [Nat.cast_sub hmono]; constructor <;> linarith
  have hW_posR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  have hL_qr : (L : ℝ) = (q : ℝ) * (W : ℝ) + (r : ℝ) := by exact_mod_cast hL_eq
  have hr_le : (r : ℝ) ≤ (W : ℝ) := by exact_mod_cast le_of_lt hr_lt
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  -- `q * P - (Y / W) * P = ((q * W - Y) / W) * P` and `Y - 1 - r < q * W < Y + 1 - r`
  have hdiff_upper : (q : ℝ) * P + ∑ n ∈ (Finset.Ico (a + q * W) (a + L)).filter Even, g n -
      (Y / (W : ℝ)) * P ≤ ((W : ℝ) + 2) * M := by
    have hq_le : (q : ℝ) - Y / (W : ℝ) ≤ 1 / (W : ℝ) := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hW_posR]; linarith
    have h1 : ((q : ℝ) - Y / (W : ℝ)) * P ≤ (1 / (W : ℝ)) * ((W : ℝ) * M) := by
      calc ((q : ℝ) - Y / (W : ℝ)) * P ≤ (1 / (W : ℝ)) * P :=
            mul_le_mul_of_nonneg_right hq_le hP_nn
        _ ≤ (1 / (W : ℝ)) * ((W : ℝ) * M) := mul_le_mul_of_nonneg_left hP_le (by positivity)
    have h1' : (1 / (W : ℝ)) * ((W : ℝ) * M) = M := by field_simp [ne_of_gt hW_posR]
    have h2 : (r : ℝ) * M ≤ (W : ℝ) * M := mul_le_mul_of_nonneg_right hr_le hM_nn
    linarith
  have hdiff_lower : -(((W : ℝ) + 2) * M) ≤
      (q : ℝ) * P + ∑ n ∈ (Finset.Ico (a + q * W) (a + L)).filter Even, g n -
      (Y / (W : ℝ)) * P := by
    have hq_ge : -((W : ℝ) + 1) / (W : ℝ) ≤ (q : ℝ) - Y / (W : ℝ) := by
      rw [div_le_iff₀ hW_posR]
      have : ((q : ℝ) - Y / (W : ℝ)) * (W : ℝ) = (q : ℝ) * (W : ℝ) - Y := by
        field_simp [ne_of_gt hW_posR]
      linarith
    have h1 : (-((W : ℝ) + 1) / (W : ℝ)) * ((W : ℝ) * M) ≤ ((q : ℝ) - Y / (W : ℝ)) * P := by
      have hneg : -((W : ℝ) + 1) / (W : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hW_posR)
      calc (-((W : ℝ) + 1) / (W : ℝ)) * ((W : ℝ) * M)
          ≤ (-((W : ℝ) + 1) / (W : ℝ)) * P := mul_le_mul_of_nonpos_left hP_le hneg
        _ ≤ ((q : ℝ) - Y / (W : ℝ)) * P := mul_le_mul_of_nonneg_right hq_ge hP_nn
    have h1' : (-((W : ℝ) + 1) / (W : ℝ)) * ((W : ℝ) * M) = -(((W : ℝ) + 1) * M) := by
      field_simp [ne_of_gt hW_posR]
    linarith
  exact abs_le.mpr ⟨hdiff_lower, hdiff_upper⟩

/-- Block `L²` convergence of `primorialApprox w` to `goldbachPartial w` for every fixed `w ≥ 3`
and `θ > 0`. -/
theorem tendsto_blockL2Sq_primorialApprox {θ : ℝ} (hθ : 0 < θ) {w : ℕ} (hw : 3 ≤ w) :
    Filter.Tendsto (fun X : ℝ => blockL2Sq X (X ^ θ) (primorialApprox w))
      Filter.atTop (nhds (goldbachPartial w)) := by
  let W := primorial w
  have hW : 0 < W := primorial_pos w
  have hWev : Even W := primorial_even hw
  let g : ℕ → ℝ := fun n => (primorialApprox w n) ^ 2
  have hg_nn : ∀ n, 0 ≤ g n := fun n => sq_nonneg _
  have hg_per : ∀ n, g (n + W) = g n := fun n => by dsimp [g]; rw [primorialApprox_periodic]
  let M := (Finset.range W).sup' ⟨0, Finset.mem_range.mpr hW⟩ g
  have hY_atTop : Filter.Tendsto (fun X : ℝ => X ^ θ) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop hθ
  have herr_tendsto : Filter.Tendsto (fun X : ℝ => (((W : ℝ) + 2) * M) / X ^ θ)
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hY_atTop
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨X₀, hX₀⟩ := (Metric.tendsto_atTop.mp herr_tendsto) ε hε
  refine ⟨max X₀ 1, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hXX₀ : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hY_pos : 0 < X ^ θ := Real.rpow_pos_of_pos (by linarith) θ
  have hper := sum_evenBlock_periodic hW hWev g hg_nn hg_per X (X ^ θ) (by linarith) (le_of_lt hY_pos)
  have hP_eq : (1 / (W : ℝ)) * ∑ n ∈ (Finset.range W).filter Even, g n = goldbachPartial w :=
    period_meanSq_primorialApprox hw
  have hdiff_eq : blockL2Sq X (X ^ θ) (primorialApprox w) - goldbachPartial w =
      (1 / X ^ θ) * (∑ n ∈ evenBlock X (X ^ θ), g n -
        (X ^ θ / (W : ℝ)) * ∑ n ∈ (Finset.range W).filter Even, g n) := by
    unfold blockL2Sq
    have hY_ne : X ^ θ ≠ 0 := ne_of_gt hY_pos
    have hW_ne : (W : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hW)
    rw [← hP_eq]
    dsimp [g]
    field_simp [hY_ne, hW_ne]
  rw [Real.dist_eq, hdiff_eq, abs_mul, abs_of_pos (one_div_pos.mpr hY_pos)]
  have hbound : (1 / X ^ θ) * |∑ n ∈ evenBlock X (X ^ θ), g n -
      (X ^ θ / (W : ℝ)) * ∑ n ∈ (Finset.range W).filter Even, g n| ≤
      (((W : ℝ) + 2) * M) / X ^ θ := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hper (le_of_lt hY_pos)
  have herr := hX₀ X hXX₀
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg
    (mul_nonneg (by positivity) (le_trans (hg_nn 0) (Finset.le_sup' g (Finset.mem_range.mpr hW))))
    (le_of_lt hY_pos))] at herr
  exact lt_of_le_of_lt hbound herr

/-! ## Section 5: Divisor expansion of `singularFactor n ^ 2` and Euler-product tail (G1-T3b) -/

/-- Prime-local weight for `singularFactor n ^ 2`: `((p - 1)/(p - 2))^2 - 1` for odd primes, else `0`. -/
noncomputable def sfSqWeight (p : ℕ) : ℝ :=
  if 2 < p then (((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2 - 1 else 0

/-- Squarefree divisor coefficient `μ₂(d) = ∏_{p ∣ d} sfSqWeight p`. -/
noncomputable def sfSqCoeff (d : ℕ) : ℝ :=
  if Squarefree d then ∏ p ∈ d.primeFactors, sfSqWeight p else 0

theorem sfSqWeight_nonneg (p : ℕ) : 0 ≤ sfSqWeight p := by
  unfold sfSqWeight
  split_ifs with hp
  · have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have h1 : (1 : ℝ) ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := (one_le_div (by linarith)).mpr (by linarith)
    nlinarith
  · exact le_rfl

theorem sfSqCoeff_nonneg (d : ℕ) : 0 ≤ sfSqCoeff d := by
  unfold sfSqCoeff
  split_ifs
  · exact Finset.prod_nonneg fun p _ => sfSqWeight_nonneg p
  · exact le_rfl

theorem sfSqWeight_le_four_div {p : ℕ} (hp : 5 ≤ p) :
    sfSqWeight p ≤ 4 / (p : ℝ) := by
  unfold sfSqWeight
  rw [if_pos (by omega : 2 < p)]
  have hpR : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hsub : (((p : ℝ) - 1) / ((p : ℝ) - 2)) ^ 2 - 1 = (2 * (p : ℝ) - 3) / ((p : ℝ) - 2) ^ 2 := by
    field_simp [ne_of_gt hp2]; ring
  rw [hsub, div_le_div_iff₀ (sq_pos_of_pos hp2) hp0]
  nlinarith

theorem sfSqWeight_le_nine_div (p : ℕ) (hp : 2 < p) :
    sfSqWeight p ≤ 9 / (p : ℝ) := by
  by_cases h5 : 5 ≤ p
  · have h := sfSqWeight_le_four_div h5
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have h49 : 4 / (p : ℝ) ≤ 9 / (p : ℝ) := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hp0)
    exact le_trans h h49
  · have hp34 : p = 3 ∨ p = 4 := by omega
    rcases hp34 with rfl | rfl <;> unfold sfSqWeight <;> norm_num

theorem sfSqCoeff_le_four_pow {d : ℕ} (hd : 0 < d) :
    sfSqCoeff d ≤ (9 / 4 : ℝ) * (4 : ℝ) ^ d.primeFactors.card / (d : ℝ) := by
  unfold sfSqCoeff
  split_ifs with hsq
  · have hprod_d : (∏ p ∈ d.primeFactors, (p : ℝ)) = (d : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
    have hprod_le : ∏ p ∈ d.primeFactors, sfSqWeight p ≤
        (9 / 4 : ℝ) * ∏ p ∈ d.primeFactors, ((4 : ℝ) / (p : ℝ)) := by
      by_cases h3 : 3 ∈ d.primeFactors
      · rw [← Finset.mul_prod_erase _ _ h3, ← Finset.mul_prod_erase _ _ h3]
        have h3val : sfSqWeight 3 = (9 / 4 : ℝ) * (4 / (3 : ℝ)) := by
          unfold sfSqWeight; norm_num
        rw [h3val, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h43 : (4 : ℝ) / ((3 : ℕ) : ℝ) = 4 / 3 := by norm_num
        rw [h43]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply finset_prod_le_prod (fun p _ => sfSqWeight_nonneg p)
        intro p hp
        have hp_ne3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
        have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
        by_cases hp2 : p = 2
        · subst hp2; unfold sfSqWeight; norm_num
        · have hp5 : 5 ≤ p := by
            have := hp_pr.two_le
            have hne4 : p ≠ 4 := fun h4 => by subst h4; exact absurd hp_pr (by decide)
            omega
          exact sfSqWeight_le_four_div hp5
      · calc ∏ p ∈ d.primeFactors, sfSqWeight p
            ≤ ∏ p ∈ d.primeFactors, ((4 : ℝ) / (p : ℝ)) := by
              apply finset_prod_le_prod (fun p _ => sfSqWeight_nonneg p)
              intro p hp
              have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
              have hp_ne3 : p ≠ 3 := fun h => h3 (h ▸ hp)
              by_cases hp2 : p = 2
              · subst hp2; unfold sfSqWeight; norm_num
              · have hp5 : 5 ≤ p := by
                  have := hp_pr.two_le
                  have hne4 : p ≠ 4 := fun h4 => by subst h4; exact absurd hp_pr (by decide)
                  omega
                exact sfSqWeight_le_four_div hp5
          _ ≤ (9 / 4 : ℝ) * ∏ p ∈ d.primeFactors, ((4 : ℝ) / (p : ℝ)) := by
              have hnn : 0 ≤ ∏ p ∈ d.primeFactors, ((4 : ℝ) / (p : ℝ)) :=
                Finset.prod_nonneg fun p _ => by positivity
              linarith
    rw [Finset.prod_div_distrib, Finset.prod_const, hprod_d] at hprod_le
    linarith [mul_div_assoc (9 / 4 : ℝ) ((4 : ℝ) ^ d.primeFactors.card) (d : ℝ)]
  · positivity

/-- Exact divisor expansion of `singularFactor n ^ 2`. -/
theorem singularFactor_sq_eq_sum_divisors {n : ℕ} (hn : n ≠ 0) :
    singularFactor n ^ 2 = ∑ d ∈ n.divisors, sfSqCoeff d := by
  have hprod : singularFactor n ^ 2 = ∏ p ∈ n.primeFactors, (1 + sfSqWeight p) := by
    unfold singularFactor
    rw [← Finset.prod_pow, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p _
    unfold sfSqWeight
    split_ifs <;> ring
  rw [hprod, Finset.prod_one_add]
  symm
  calc ∑ d ∈ n.divisors, sfSqCoeff d
      = ∑ d ∈ n.divisors.filter Squarefree, ∏ p ∈ d.primeFactors, sfSqWeight p := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro d _; simp [sfSqCoeff]
    _ = ∑ s ∈ n.primeFactors.powerset, ∏ p ∈ (∏ q ∈ s, q).primeFactors, sfSqWeight p := by
        rw [Nat.sum_divisors_filter_squarefree hn, Nat.factors_eq]
        simp_rw [Finset.prod_val, id_eq]
        change (∑ s ∈ n.primeFactorsList.toFinset.powerset,
          ∏ p ∈ (∏ q ∈ s, q).primeFactors, sfSqWeight p) = _
        rw [Nat.toFinset_factors]
    _ = ∑ s ∈ n.primeFactors.powerset, ∏ p ∈ s, sfSqWeight p := by
        apply Finset.sum_congr rfl
        intro s hs
        have hprime : ∀ p ∈ s, p.Prime := fun p hp =>
          Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs hp)
        rw [Nat.primeFactors_prod hprime]

/-- Exact divisor expansion of `singularFactorTrunc w n ^ 2`. -/
theorem singularFactorTrunc_sq_eq_sum_divisors {w n : ℕ} (hn : n ≠ 0) :
    singularFactorTrunc w n ^ 2 =
      ∑ d ∈ n.divisors.filter (fun d => ∀ p ∈ d.primeFactors, p < w), sfSqCoeff d := by
  have hprod : singularFactorTrunc w n ^ 2 =
      ∏ p ∈ n.primeFactors.filter (· < w), (1 + sfSqWeight p) := by
    unfold singularFactorTrunc
    rw [← Finset.prod_pow]
    have hflt : n.primeFactors.filter (fun p => 2 < p ∧ p < w) =
        (n.primeFactors.filter (· < w)).filter (2 < ·) := by
      ext p; simp only [Finset.mem_filter]; tauto
    rw [hflt, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p _
    unfold sfSqWeight
    split_ifs <;> ring
  rw [hprod, Finset.prod_one_add]
  symm
  -- Biject `{d ∈ n.divisors | Squarefree d ∧ ∀ p ∈ d.primeFactors, p < w}` with `(n.primeFactors.filter (· < w)).powerset`
  rw [Finset.sum_filter]
  have hrew : ∑ d ∈ n.divisors, (if ∀ p ∈ d.primeFactors, p < w then sfSqCoeff d else 0) =
      ∑ d ∈ (n.divisors.filter Squarefree).filter (fun d => ∀ p ∈ d.primeFactors, p < w),
        ∏ p ∈ d.primeFactors, sfSqWeight p := by
    rw [Finset.sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    unfold sfSqCoeff
    split_ifs <;> rfl
  rw [hrew]
  refine Finset.sum_bij (fun d _ => d.primeFactors) ?_ ?_ ?_ ?_
  · intro d hd
    have ⟨hd1, hlt⟩ := Finset.mem_filter.mp hd
    have ⟨hddvd, _⟩ := Finset.mem_filter.mp hd1
    rw [Finset.mem_powerset]
    intro p hp
    exact Finset.mem_filter.mpr ⟨Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hddvd) hn hp, hlt p hp⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    have hsq1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hd₁).1).2
    have hsq2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hd₂).1).2
    rw [← Nat.prod_primeFactors_of_squarefree hsq1, ← Nat.prod_primeFactors_of_squarefree hsq2, heq]
  · intro s hs
    have hsub := Finset.mem_powerset.mp hs
    have hprimes : ∀ p ∈ s, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (hsub hp)).1
    let d := ∏ p ∈ s, p
    have hd_pf : d.primeFactors = s := Nat.primeFactors_prod hprimes
    have hd_sq : Squarefree d := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hpp
      have h1 : p ∣ d := dvd_trans (dvd_mul_left p p) hpp
      have hp_mem : p ∈ s := by
        rw [← hd_pf, Nat.mem_primeFactors]
        exact ⟨hp, h1, ne_of_gt (Finset.prod_pos fun q hq => (hprimes q hq).pos)⟩
      dsimp [d] at hpp
      rw [← Finset.mul_prod_erase _ _ hp_mem] at hpp
      have h2 : p ∣ ∏ q ∈ s.erase p, q := (Nat.mul_dvd_mul_iff_left hp.pos).mp hpp
      rw [hp.prime.dvd_finsetProd_iff] at h2
      rcases h2 with ⟨q, hq, hqp⟩
      exact (Finset.mem_erase.mp hq).1 ((Nat.prime_dvd_prime_iff_eq hp (hprimes q (Finset.mem_erase.mp hq).2)).mp hqp).symm
    have hd_dvd : d ∣ n := by
      have : ∏ p ∈ s, p ∣ ∏ p ∈ n.primeFactors, p :=
        Finset.prod_dvd_prod_of_subset _ _ _ (fun p hp => (Finset.mem_filter.mp (hsub hp)).1)
      exact dvd_trans this (Nat.prod_primeFactors_dvd n)
    refine ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd, hn⟩, hd_sq⟩, ?_⟩, hd_pf⟩
    intro p hp; rw [hd_pf] at hp; exact (Finset.mem_filter.mp (hsub hp)).2
  · intro _ _; rfl

/-- Elementary `4^{ω(d)}` harmonic bound: `∑_{d ∈ Icc 1 N, Squarefree d} 4^{ω(d)} / d ≤ (∑_{k=1}^N 1/k)^4`. -/
theorem sum_squarefree_four_pow_div_le (N : ℕ) :
    ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, ((4 : ℝ) ^ d.primeFactors.card) / (d : ℝ) ≤
      (∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ)) ^ 4 := by
  let S := Finset.Icc 1 N
  have hrhs : (∑ k ∈ S, (1 : ℝ) / (k : ℝ)) ^ 4 =
      ∑ t ∈ ((S ×ˢ S) ×ˢ (S ×ˢ S)),
        (1 : ℝ) / (((t.1.1 * t.1.2) * (t.2.1 * t.2.2) : ℕ) : ℝ) := by
    have h2 : (∑ k ∈ S, (1 : ℝ) / (k : ℝ)) ^ 2 =
        ∑ p ∈ S ×ˢ S, (1 : ℝ) / ((p.1 * p.2 : ℕ) : ℝ) := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      apply Finset.sum_congr rfl
      rintro ⟨a, b⟩ _; push_cast; ring
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h2, sq, Finset.sum_mul_sum, ← Finset.sum_product']
    apply Finset.sum_congr rfl
    rintro ⟨⟨a, b⟩, ⟨c, e⟩⟩ _; push_cast; ring
  rw [hrhs]
  -- Group the 4-tuple sum by `d = a * b * c * e`
  have hfib : ∑ d ∈ S.filter Squarefree, ((4 : ℝ) ^ d.primeFactors.card) / (d : ℝ) ≤
      ∑ d ∈ S.filter Squarefree,
        ∑ t ∈ ((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun t => (t.1.1 * t.1.2) * (t.2.1 * t.2.2) = d),
          (1 : ℝ) / (((t.1.1 * t.1.2) * (t.2.1 * t.2.2) : ℕ) : ℝ) := by
    apply Finset.sum_le_sum
    intro d hd
    have ⟨hdS, hdSq⟩ := Finset.mem_filter.mp hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdS).1
    have hdN : d ≤ N := (Finset.mem_Icc.mp hdS).2
    have hconst : ∑ t ∈ ((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun t => (t.1.1 * t.1.2) * (t.2.1 * t.2.2) = d),
        (1 : ℝ) / (((t.1.1 * t.1.2) * (t.2.1 * t.2.2) : ℕ) : ℝ) =
        ((((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun t => (t.1.1 * t.1.2) * (t.2.1 * t.2.2) = d)).card : ℝ) /
          (d : ℝ) := by
      rw [Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2]),
        Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hconst]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
    -- Inject `f : d.primeFactors → Fin 4` into the fiber via `(∏_{f=0} p, ∏_{f=1} p, ∏_{f=2} p, ∏_{f=3} p)`
    let φ : (d.primeFactors → Fin 4) → (ℕ × ℕ) × (ℕ × ℕ) := fun f =>
      ((∏ p ∈ d.primeFactors.attach.filter (fun p => f p = 0), (p : ℕ),
        ∏ p ∈ d.primeFactors.attach.filter (fun p => f p = 1), (p : ℕ)),
       (∏ p ∈ d.primeFactors.attach.filter (fun p => f p = 2), (p : ℕ),
        ∏ p ∈ d.primeFactors.attach.filter (fun p => f p = 3), (p : ℕ)))
    have hprod_eq : ∀ f, (φ f).1.1 * (φ f).1.2 * ((φ f).2.1 * (φ f).2.2) = d := by
      intro f
      have hdisj01 : Disjoint (d.primeFactors.attach.filter (fun p => f p = 0))
          (d.primeFactors.attach.filter (fun p => f p = 1)) := by
        rw [Finset.disjoint_filter]; intro p _ h0 h1; rw [h0] at h1; exact absurd h1 (by decide)
      have hdisj23 : Disjoint (d.primeFactors.attach.filter (fun p => f p = 2))
          (d.primeFactors.attach.filter (fun p => f p = 3)) := by
        rw [Finset.disjoint_filter]; intro p _ h2 h3; rw [h2] at h3; exact absurd h3 (by decide)
      have hdisj0123 : Disjoint
          (d.primeFactors.attach.filter (fun p => f p = 0) ∪ d.primeFactors.attach.filter (fun p => f p = 1))
          (d.primeFactors.attach.filter (fun p => f p = 2) ∪ d.primeFactors.attach.filter (fun p => f p = 3)) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_union, Finset.mem_filter] at hp1 hp2
        rcases hp1 with ⟨_, h⟩ | ⟨_, h⟩ <;> rcases hp2 with ⟨_, h'⟩ | ⟨_, h'⟩ <;>
          (rw [h] at h'; exact absurd h' (by decide))
      have hunion :
          (d.primeFactors.attach.filter (fun p => f p = 0) ∪ d.primeFactors.attach.filter (fun p => f p = 1)) ∪
          (d.primeFactors.attach.filter (fun p => f p = 2) ∪ d.primeFactors.attach.filter (fun p => f p = 3)) =
          d.primeFactors.attach := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_attach, true_and, iff_true]
        match h : f p with
        | ⟨0, _⟩ => simp
        | ⟨1, _⟩ => simp
        | ⟨2, _⟩ => simp
        | ⟨3, _⟩ => simp
      dsimp [φ]
      rw [← Finset.prod_union hdisj01, ← Finset.prod_union hdisj23,
        ← Finset.prod_union hdisj0123, hunion, Finset.prod_attach (f := fun p : ℕ => p)]
      exact Nat.prod_primeFactors_of_squarefree hdSq
    have hmem : ∀ f, φ f ∈ ((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun t => (t.1.1 * t.1.2) * (t.2.1 * t.2.2) = d) := by
      intro f
      have hpeq := hprod_eq f
      have hpos : ∀ k : Fin 4, 0 < ∏ p ∈ d.primeFactors.attach.filter (fun p => f p = k), (p : ℕ) :=
        fun k => Finset.prod_pos fun p _ => (Nat.prime_of_mem_primeFactors p.2).pos
      have hp0 := hpos 0; have hp1 := hpos 1; have hp2 := hpos 2; have hp3 := hpos 3
      have hle0 : (φ f).1.1 ≤ d := Nat.le_of_dvd (by omega) ⟨(φ f).1.2 * ((φ f).2.1 * (φ f).2.2), by linarith⟩
      have hle1 : (φ f).1.2 ≤ d := Nat.le_of_dvd (by omega) ⟨(φ f).1.1 * ((φ f).2.1 * (φ f).2.2), by linarith⟩
      have hle2 : (φ f).2.1 ≤ d := Nat.le_of_dvd (by omega) ⟨(φ f).1.1 * (φ f).1.2 * (φ f).2.2, by linarith⟩
      have hle3 : (φ f).2.2 ≤ d := Nat.le_of_dvd (by omega) ⟨(φ f).1.1 * (φ f).1.2 * (φ f).2.1, by linarith⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp0, le_trans hle0 hdN⟩,
          Finset.mem_Icc.mpr ⟨hp1, le_trans hle1 hdN⟩⟩,
         Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp2, le_trans hle2 hdN⟩,
          Finset.mem_Icc.mpr ⟨hp3, le_trans hle3 hdN⟩⟩⟩, hpeq⟩
    have hinj : Function.Injective φ := by
      intro f₁ f₂ heq
      funext p
      have hp_pr : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
      have hdvd_iff : ∀ (f : d.primeFactors → Fin 4) (k : Fin 4),
          (p : ℕ) ∣ (∏ q ∈ d.primeFactors.attach.filter (fun q => f q = k), (q : ℕ)) ↔ f p = k := by
        intro f k
        rw [hp_pr.prime.dvd_finsetProd_iff]
        constructor
        · rintro ⟨q, hq, hqp⟩
          have hq_pr : (q : ℕ).Prime := Nat.prime_of_mem_primeFactors q.2
          have hEq : (p : ℕ) = (q : ℕ) := (Nat.prime_dvd_prime_iff_eq hp_pr hq_pr).mp hqp
          have hsub : p = q := Subtype.ext hEq
          rw [hsub]; exact (Finset.mem_filter.mp hq).2
        · intro hfp
          exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hfp⟩, dvd_rfl⟩
      have h0 := congrArg (fun t => t.1.1) heq
      have h1 := congrArg (fun t => t.1.2) heq
      have h2 := congrArg (fun t => t.2.1) heq
      have h3 := congrArg (fun t => t.2.2) heq
      match hk : f₁ p with
      | ⟨0, _⟩ =>
        have : (p : ℕ) ∣ (φ f₂).1.1 := h0 ▸ (hdvd_iff f₁ 0).mpr hk
        exact ((hdvd_iff f₂ 0).mp this).symm
      | ⟨1, _⟩ =>
        have : (p : ℕ) ∣ (φ f₂).1.2 := h1 ▸ (hdvd_iff f₁ 1).mpr hk
        exact ((hdvd_iff f₂ 1).mp this).symm
      | ⟨2, _⟩ =>
        have : (p : ℕ) ∣ (φ f₂).2.1 := h2 ▸ (hdvd_iff f₁ 2).mpr hk
        exact ((hdvd_iff f₂ 2).mp this).symm
      | ⟨3, _⟩ =>
        have : (p : ℕ) ∣ (φ f₂).2.2 := h3 ▸ (hdvd_iff f₁ 3).mpr hk
        exact ((hdvd_iff f₂ 3).mp this).symm
    have hcard : 4 ^ d.primeFactors.card ≤
        (((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun t => (t.1.1 * t.1.2) * (t.2.1 * t.2.2) = d)).card := by
      have hc := Fintype.card_le_of_injective
        (fun f : d.primeFactors → Fin 4 =>
          (⟨φ f, hmem f⟩ : {t // t ∈ ((S ×ˢ S) ×ˢ (S ×ˢ S)).filter
            (fun t => (t.1.1 * t.1.2) * (t.2.1 * t.2.2) = d)}))
        (fun f₁ f₂ h => hinj (congrArg Subtype.val h))
      simpa [Fintype.card_fun, Fintype.card_coe] using hc
    exact_mod_cast hcard
  refine le_trans hfib ?_
  rw [← Finset.sum_biUnion]
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro t ht
      rcases Finset.mem_biUnion.mp ht with ⟨d, _, htd⟩
      exact (Finset.mem_filter.mp htd).1
    · intro t _ _; positivity
  · intro d₁ _ d₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_filter]
    intro t _ h1 h2; exact hne (h1.symm.trans h2)

/-- Elementary harmonic bound `∑_{k ∈ Icc 1 N} 1/k ≤ 1 + log N` for `1 ≤ N`. -/
theorem sum_inv_Icc_le_one_add_log {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hih := ih hm1
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div (ne_of_gt hm1_pos) (ne_of_gt hm_pos)]
        have h1 : (1 : ℝ) - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [ne_of_gt hm1_pos]; ring
        have hinv : Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) =
            -Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
          rw [← Real.log_inv, inv_div]
        rw [hinv]
        have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
        linarith
      linarith

/-- Uniform tail bound for `∑_{d ≤ N, ∃ p ∣ d, p ≥ w} sfSqCoeff d / d`. -/
theorem sum_sfSqCoeff_div_tail_le {w N : ℕ} (hw : 3 ≤ w) :
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ∃ p ∈ d.primeFactors, w ≤ p), sfSqCoeff d / (d : ℝ) ≤
      Real.exp 18 * (Real.exp (18 / ((w : ℝ) - 1)) - 1) := by
  let P_all := (Finset.range (N + 1)).filter (fun p => p.Prime ∧ 2 < p)
  let P_lo := P_all.filter (· < w)
  let P_hi := P_all.filter (w ≤ ·)
  -- Every squarefree `d ∈ Icc 1 N` with `∃ p ∈ d.primeFactors, w ≤ p` and `¬ 2 ∣ d` maps to `d.primeFactors ⊆ P_all`
  have hsum_le : ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ∃ p ∈ d.primeFactors, w ≤ p),
      sfSqCoeff d / (d : ℝ) ≤
      (∏ p ∈ P_all, (1 + sfSqWeight p / (p : ℝ))) - (∏ p ∈ P_lo, (1 + sfSqWeight p / (p : ℝ))) := by
    rw [Finset.prod_one_add, Finset.prod_one_add]
    have hsub_pow : P_lo.powerset ⊆ P_all.powerset :=
      Finset.powerset_mono.mpr (Finset.filter_subset _ _)
    rw [← Finset.sum_sdiff hsub_pow, add_sub_cancel_right]
    -- Restrict to odd squarefree `d` (if `2 ∣ d`, `sfSqCoeff d = 0` since `sfSqWeight 2 = 0`)
    have hzero_even : ∀ d ∈ (Finset.Icc 1 N).filter (fun d => ∃ p ∈ d.primeFactors, w ≤ p),
        ¬ (Squarefree d ∧ ¬ 2 ∣ d) → sfSqCoeff d / (d : ℝ) = 0 := by
      intro d _ hnot
      by_cases hsq : Squarefree d
      · have h2d : 2 ∣ d := by tauto
        by_cases hd0 : d = 0
        · simp [hd0]
        · have h2mem : 2 ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hd0⟩
          unfold sfSqCoeff
          rw [if_pos hsq, Finset.prod_eq_zero h2mem (by simp [sfSqWeight]), zero_div]
      · simp [sfSqCoeff, hsq]
    rw [← Finset.sum_filter_of_ne (p := fun d => Squarefree d ∧ ¬ 2 ∣ d)
      (fun d hd hne => by by_contra hnot; exact hne (hzero_even d hd hnot))]
    let D := ((Finset.Icc 1 N).filter (fun d => ∃ p ∈ d.primeFactors, w ≤ p)).filter
      (fun d => Squarefree d ∧ ¬ 2 ∣ d)
    have hD_eq : ∑ d ∈ D, sfSqCoeff d / (d : ℝ) =
        ∑ s ∈ D.image Nat.primeFactors, ∏ p ∈ s, (sfSqWeight p / (p : ℝ)) := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro d hd
        have hsq : Squarefree d := (Finset.mem_filter.mp hd).2.1
        unfold sfSqCoeff
        rw [if_pos hsq, Finset.prod_div_distrib]
        have hprod_d : (∏ p ∈ d.primeFactors, (p : ℝ)) = (d : ℝ) := by
          rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
        rw [hprod_d]
      · intro d₁ hd₁ d₂ hd₂ heq
        have hsq1 := (Finset.mem_filter.mp hd₁).2.1
        have hsq2 := (Finset.mem_filter.mp hd₂).2.1
        rw [← Nat.prod_primeFactors_of_squarefree hsq1, ← Nat.prod_primeFactors_of_squarefree hsq2, heq]
    rw [hD_eq]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨d, hd, rfl⟩
      have ⟨hd1, _, hndvd2⟩ := Finset.mem_filter.mp hd
      have ⟨hdIcc, hex⟩ := Finset.mem_filter.mp hd1
      have hd1_le : 1 ≤ d := (Finset.mem_Icc.mp hdIcc).1
      have hdN_le : d ≤ N := (Finset.mem_Icc.mp hdIcc).2
      rw [Finset.mem_sdiff, Finset.mem_powerset, Finset.mem_powerset]
      refine ⟨fun p hp => ?_, fun hsub_lo => ?_⟩
      · have hp_pr := Nat.prime_of_mem_primeFactors hp
        have hp_dvd := Nat.dvd_of_mem_primeFactors hp
        have hp_le : p ≤ N := le_trans (Nat.le_of_dvd (by omega) hp_dvd) hdN_le
        have hp_ne2 : p ≠ 2 := fun h2 => hndvd2 (h2 ▸ hp_dvd)
        have hp2 : 2 < p := by have := hp_pr.two_le; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_pr, hp2⟩
      · rcases hex with ⟨p, hp, hpw⟩
        have hlt := (Finset.mem_filter.mp (hsub_lo hp)).2
        omega
    · intro s _ _
      exact Finset.prod_nonneg fun p _ => div_nonneg (sfSqWeight_nonneg p) (Nat.cast_nonneg p)
  refine le_trans hsum_le ?_
  -- Factor `∏ P_all = (∏ P_lo) * (∏ P_hi)`
  have hpart : P_all = P_lo ∪ P_hi := by
    ext p; simp only [P_lo, P_hi, Finset.mem_union, Finset.mem_filter]; constructor
    · intro hp; by_cases h : p < w; exact Or.inl ⟨hp, h⟩; exact Or.inr ⟨hp, by omega⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint P_lo P_hi := by
    rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
  have hprod_split : ∏ p ∈ P_all, (1 + sfSqWeight p / (p : ℝ)) =
      (∏ p ∈ P_lo, (1 + sfSqWeight p / (p : ℝ))) * (∏ p ∈ P_hi, (1 + sfSqWeight p / (p : ℝ))) := by
    rw [hpart, Finset.prod_union hdisj]
  rw [hprod_split]
  have hfactor : (∏ p ∈ P_lo, (1 + sfSqWeight p / (p : ℝ))) * (∏ p ∈ P_hi, (1 + sfSqWeight p / (p : ℝ))) -
      ∏ p ∈ P_lo, (1 + sfSqWeight p / (p : ℝ)) =
      (∏ p ∈ P_lo, (1 + sfSqWeight p / (p : ℝ))) * ((∏ p ∈ P_hi, (1 + sfSqWeight p / (p : ℝ))) - 1) := by
    ring
  rw [hfactor]
  -- Bound `∏ P_lo ≤ exp(∑_{p ∈ P_lo} sfSqWeight p / p) ≤ exp(18)` and `∏ P_hi ≤ exp(18 / (w - 1))`
  have hprod_le_exp : ∀ s : Finset ℕ,
      ∏ p ∈ s, (1 + sfSqWeight p / (p : ℝ)) ≤ Real.exp (∑ p ∈ s, sfSqWeight p / (p : ℝ)) := by
    intro s
    rw [Real.exp_sum]
    apply finset_prod_le_prod
    · intro p _; have := sfSqWeight_nonneg p; positivity
    · intro p _; linarith [Real.add_one_le_exp (sfSqWeight p / (p : ℝ))]
  have hsum_lo : ∑ p ∈ P_lo, sfSqWeight p / (p : ℝ) ≤ 18 := by
    calc ∑ p ∈ P_lo, sfSqWeight p / (p : ℝ)
        ≤ ∑ p ∈ P_lo, 9 / ((p : ℝ) ^ 2) := by
          apply Finset.sum_le_sum
          intro p hp
          have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
          have h9 := sfSqWeight_le_nine_div p hp2
          have hd := div_le_div_of_nonneg_right h9 (le_of_lt hp_pos)
          simpa [div_div, sq] using hd
      _ ≤ ∑ p ∈ Finset.Ioo 1 (N + 1), 9 / ((p : ℝ) ^ 2) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            have hp1 := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
            have hlt := Finset.mem_range.mp hp1.1
            have hp2 := hp1.2.2
            exact Finset.mem_Ioo.mpr ⟨by omega, hlt⟩
          · intro _ _ _; positivity
      _ = 9 * ∑ p ∈ Finset.Ioo 1 (N + 1), ((p : ℝ) ^ 2)⁻¹ := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
      _ ≤ 9 * (2 / (1 + 1 : ℝ)) := by
          have hh := sum_Ioo_inv_sq_le (α := ℝ) 1 (N + 1)
          norm_num at hh ⊢
          linarith
      _ ≤ 18 := by norm_num
  have hsum_hi : ∑ p ∈ P_hi, sfSqWeight p / (p : ℝ) ≤ 18 / ((w : ℝ) - 1) := by
    calc ∑ p ∈ P_hi, sfSqWeight p / (p : ℝ)
        ≤ ∑ p ∈ P_hi, 9 / ((p : ℝ) ^ 2) := by
          apply Finset.sum_le_sum
          intro p hp
          have hp2 : 2 < p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
          have h9 := sfSqWeight_le_nine_div p hp2
          have hd := div_le_div_of_nonneg_right h9 (le_of_lt hp_pos)
          simpa [div_div, sq] using hd
      _ ≤ ∑ p ∈ Finset.Ioo (w - 1) (N + 1), 9 / ((p : ℝ) ^ 2) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            have hpw : w ≤ p := (Finset.mem_filter.mp hp).2
            have hlt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
            exact Finset.mem_Ioo.mpr ⟨by omega, hlt⟩
          · intro _ _ _; positivity
      _ = 9 * ∑ p ∈ Finset.Ioo (w - 1) (N + 1), ((p : ℝ) ^ 2)⁻¹ := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
      _ ≤ 9 * (2 / ((w - 1 : ℕ) : ℝ)) := by
          have hh := sum_Ioo_inv_sq_le (α := ℝ) (w - 1) (N + 1)
          have hge : 1 ≤ w - 1 := by omega
          have hpos : (0 : ℝ) < ((w - 1 : ℕ) : ℝ) := by exact_mod_cast hge
          have hle2 : (1 : ℝ) / ((w - 1 : ℕ) : ℝ) + 1 / ((w - 1 : ℕ) : ℝ) = 2 / ((w - 1 : ℕ) : ℝ) := by ring
          have hcomp : (2 : ℝ) / (((w - 1 : ℕ) : ℝ) + 1) ≤ 2 / ((w - 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) hpos (by linarith)
          linarith
      _ = 18 / ((w : ℝ) - 1) := by
          rw [Nat.cast_sub (by omega : 1 ≤ w)]; push_cast; ring
  have hlo_le : ∏ p ∈ P_lo, (1 + sfSqWeight p / (p : ℝ)) ≤ Real.exp 18 :=
    le_trans (hprod_le_exp P_lo) (Real.exp_le_exp.mpr hsum_lo)
  have hhi_le : ∏ p ∈ P_hi, (1 + sfSqWeight p / (p : ℝ)) ≤ Real.exp (18 / ((w : ℝ) - 1)) :=
    le_trans (hprod_le_exp P_hi) (Real.exp_le_exp.mpr hsum_hi)
  have hhi_ge1 : 1 ≤ ∏ p ∈ P_hi, (1 + sfSqWeight p / (p : ℝ)) :=
    one_le_finset_prod fun p _ => by have := sfSqWeight_nonneg p; linarith [div_nonneg this (Nat.cast_nonneg p)]
  have hlo_nn : 0 ≤ ∏ p ∈ P_lo, (1 + sfSqWeight p / (p : ℝ)) :=
    Finset.prod_nonneg fun p _ => by have := sfSqWeight_nonneg p; positivity
  exact mul_le_mul hlo_le (by linarith) (by linarith) (le_of_lt (Real.exp_pos 18))

/-- Count of multiples of `d ≥ 1` in `intBlock X Y` is at most `Y / d + 2`. -/
theorem card_multiples_intBlock_le {d : ℕ} (hd : 0 < d) {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    (((intBlock X Y).filter (d ∣ ·)).card : ℝ) ≤ Y / (d : ℝ) + 2 := by
  have hmono : ⌊X⌋₊ ≤ ⌊X + Y⌋₊ := Nat.floor_mono (by linarith)
  have hcard : ((intBlock X Y).filter (d ∣ ·)).card = ⌊X + Y⌋₊ / d - ⌊X⌋₊ / d := by
    unfold intBlock
    have hbij : ((Finset.Ioc ⌊X⌋₊ ⌊X + Y⌋₊).filter (d ∣ ·)).card =
        (Finset.Ioc (⌊X⌋₊ / d) (⌊X + Y⌋₊ / d)).card := by
      refine Finset.card_bij (fun n _ => n / d) ?_ ?_ ?_
      · intro n hn
        have ⟨hIoc, hdvd⟩ := Finset.mem_filter.mp hn
        have ⟨h1, h2⟩ := Finset.mem_Ioc.mp hIoc
        rw [Finset.mem_Ioc]
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
        constructor
        · by_contra hle; push Not at hle
          have : d * (n / d) ≤ d * (⌊X⌋₊ / d) := Nat.mul_le_mul_left d hle
          have := Nat.mul_div_le ⌊X⌋₊ d
          omega
        · exact Nat.div_le_div_right h2
      · intro n₁ hn₁ n₂ hn₂ heq
        have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hn₁).2
        have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hn₂).2
        rw [← h1, ← h2, heq]
      · intro k hk
        have ⟨h1, h2⟩ := Finset.mem_Ioc.mp hk
        refine ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_right d k⟩,
          Nat.mul_div_cancel_left k hd⟩
        · have hlt := Nat.lt_div_mul_add hd (a := ⌊X⌋₊)
          have hge : d * (⌊X⌋₊ / d + 1) ≤ d * k := Nat.mul_le_mul_left d h1
          nlinarith
        · exact le_trans (Nat.mul_le_mul_left d h2) (Nat.mul_div_le ⌊X + Y⌋₊ d)
    rw [hbij, Nat.card_Ioc]
  rw [hcard]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdiv_mono : ⌊X⌋₊ / d ≤ ⌊X + Y⌋₊ / d := Nat.div_le_div_right hmono
  rw [Nat.cast_sub hdiv_mono]
  have h1 : ((⌊X + Y⌋₊ / d : ℕ) : ℝ) * (d : ℝ) ≤ X + Y := by
    have hm : ((⌊X + Y⌋₊ / d * d : ℕ) : ℝ) ≤ (⌊X + Y⌋₊ : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self ⌊X + Y⌋₊ d
    push_cast at hm
    linarith [Nat.floor_le (show 0 ≤ X + Y by linarith)]
  have h2 : X < ((⌊X⌋₊ / d : ℕ) : ℝ) * (d : ℝ) + (d : ℝ) + 1 := by
    have hlt := Nat.lt_div_mul_add hd (a := ⌊X⌋₊)
    have hltR : (⌊X⌋₊ : ℝ) < ((⌊X⌋₊ / d : ℕ) : ℝ) * (d : ℝ) + (d : ℝ) := by exact_mod_cast hlt
    linarith [Nat.lt_floor_add_one X]
  have h3 : (((⌊X + Y⌋₊ / d : ℕ) : ℝ) - ((⌊X⌋₊ / d : ℕ) : ℝ)) * (d : ℝ) ≤ Y + 2 * (d : ℝ) := by
    nlinarith
  have h4 := (le_div_iff₀ hd_pos).mpr h3
  have hrhs : (Y + 2 * (d : ℝ)) / (d : ℝ) = Y / (d : ℝ) + 2 := by
    field_simp [ne_of_gt hd_pos]
  linarith

/-- Uniform Euler-product upper bound `∑_{d ∈ Icc 1 N} sfSqCoeff d / d ≤ exp 18`. -/
theorem sum_sfSqCoeff_div_le_exp18 (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, sfSqCoeff d / (d : ℝ) ≤ Real.exp 18 := by
  let P_all := (Finset.range (N + 1)).filter (fun p => p.Prime ∧ 2 < p)
  have hzero_even : ∀ d ∈ Finset.Icc 1 N, ¬ (Squarefree d ∧ ¬ 2 ∣ d) → sfSqCoeff d / (d : ℝ) = 0 := by
    intro d _ hnot
    by_cases hsq : Squarefree d
    · have h2d : 2 ∣ d := by tauto
      by_cases hd0 : d = 0
      · simp [hd0]
      · have h2mem : 2 ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, hd0⟩
        unfold sfSqCoeff
        rw [if_pos hsq, Finset.prod_eq_zero h2mem (by simp [sfSqWeight]), zero_div]
    · simp [sfSqCoeff, hsq]
  rw [← Finset.sum_filter_of_ne (p := fun d => Squarefree d ∧ ¬ 2 ∣ d)
    (fun d hd hne => by by_contra hnot; exact hne (hzero_even d hd hnot))]
  let D := (Finset.Icc 1 N).filter (fun d => Squarefree d ∧ ¬ 2 ∣ d)
  have hD_eq : ∑ d ∈ D, sfSqCoeff d / (d : ℝ) =
      ∑ s ∈ D.image Nat.primeFactors, ∏ p ∈ s, (sfSqWeight p / (p : ℝ)) := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro d hd
      have hsq : Squarefree d := (Finset.mem_filter.mp hd).2.1
      unfold sfSqCoeff
      rw [if_pos hsq, Finset.prod_div_distrib]
      have hprod_d : (∏ p ∈ d.primeFactors, (p : ℝ)) = (d : ℝ) := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
      rw [hprod_d]
    · intro d₁ hd₁ d₂ hd₂ heq
      have hsq1 := (Finset.mem_filter.mp hd₁).2.1
      have hsq2 := (Finset.mem_filter.mp hd₂).2.1
      rw [← Nat.prod_primeFactors_of_squarefree hsq1, ← Nat.prod_primeFactors_of_squarefree hsq2, heq]
  rw [hD_eq]
  have hle_prod : ∑ s ∈ D.image Nat.primeFactors, ∏ p ∈ s, (sfSqWeight p / (p : ℝ)) ≤
      ∏ p ∈ P_all, (1 + sfSqWeight p / (p : ℝ)) := by
    rw [Finset.prod_one_add]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨d, hd, rfl⟩
      have ⟨hdIcc, _, hndvd2⟩ := Finset.mem_filter.mp hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdIcc).1
      have hdN : d ≤ N := (Finset.mem_Icc.mp hdIcc).2
      rw [Finset.mem_powerset]
      intro p hp
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hp_dvd := Nat.dvd_of_mem_primeFactors hp
      have hp_le : p ≤ N := le_trans (Nat.le_of_dvd (by omega) hp_dvd) hdN
      have hp_ne2 : p ≠ 2 := fun h2 => hndvd2 (h2 ▸ hp_dvd)
      have hp2 : 2 < p := by have := hp_pr.two_le; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_pr, hp2⟩
    · intro s _ _
      exact Finset.prod_nonneg fun p _ => div_nonneg (sfSqWeight_nonneg p) (Nat.cast_nonneg p)
  refine le_trans hle_prod ?_
  have hprod_exp : ∏ p ∈ P_all, (1 + sfSqWeight p / (p : ℝ)) ≤
      Real.exp (∑ p ∈ P_all, sfSqWeight p / (p : ℝ)) := by
    rw [Real.exp_sum]
    apply finset_prod_le_prod
    · intro p _; have := sfSqWeight_nonneg p; positivity
    · intro p _; linarith [Real.add_one_le_exp (sfSqWeight p / (p : ℝ))]
  refine le_trans hprod_exp (Real.exp_le_exp.mpr ?_)
  calc ∑ p ∈ P_all, sfSqWeight p / (p : ℝ)
      ≤ ∑ p ∈ P_all, 9 / ((p : ℝ) ^ 2) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp2 : 2 < p := (Finset.mem_filter.mp hp).2.2
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
        have h9 := sfSqWeight_le_nine_div p hp2
        have hd := div_le_div_of_nonneg_right h9 (le_of_lt hp_pos)
        simpa [div_div, sq] using hd
    _ ≤ ∑ p ∈ Finset.Ioo 1 (N + 1), 9 / ((p : ℝ) ^ 2) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          have hp1 := Finset.mem_filter.mp hp
          exact Finset.mem_Ioo.mpr ⟨by omega, Finset.mem_range.mp hp1.1⟩
        · intro _ _ _; positivity
    _ = 9 * ∑ p ∈ Finset.Ioo 1 (N + 1), ((p : ℝ) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
    _ ≤ 18 := by
        have hh := sum_Ioo_inv_sq_le (α := ℝ) 1 (N + 1)
        norm_num at hh ⊢; linarith

/-- Uniform block-mean-square bound on `singularFactor n ^ 2`. -/
theorem sum_singularFactor_sq_intBlock_le {X Y : ℝ} (hX : 1 ≤ X) (hY : 0 ≤ Y) :
    ∑ n ∈ intBlock X Y, singularFactor n ^ 2 ≤
      Y * Real.exp 18 + (9 / 2 : ℝ) * (1 + Real.log (X + Y)) ^ 4 := by
  let N := ⌊X + Y⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ X + Y by push_cast; linarith)
  have hsum : ∑ n ∈ intBlock X Y, singularFactor n ^ 2 =
      ∑ d ∈ Finset.Icc 1 N, sfSqCoeff d * (((intBlock X Y).filter (d ∣ ·)).card : ℝ) := by
    have hrew : ∀ n ∈ intBlock X Y, singularFactor n ^ 2 =
        ∑ d ∈ Finset.Icc 1 N, if d ∣ n then sfSqCoeff d else 0 := by
      intro n hn
      have hn1 : 1 ≤ n := by
        have := (Finset.mem_Ioc.mp hn).1
        have : 1 ≤ ⌊X⌋₊ := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ X by push_cast; exact hX)
        omega
      have hnN : n ≤ N := (Finset.mem_Ioc.mp hn).2
      rw [singularFactor_sq_eq_sum_divisors (by omega), ← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hdvd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega), le_trans (Nat.le_of_dvd (by omega) hdvd) hnN⟩, hdvd⟩
      · rintro ⟨_, hdvd⟩; exact ⟨hdvd, by omega⟩
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsum]
  calc ∑ d ∈ Finset.Icc 1 N, sfSqCoeff d * (((intBlock X Y).filter (d ∣ ·)).card : ℝ)
      ≤ ∑ d ∈ Finset.Icc 1 N, sfSqCoeff d * (Y / (d : ℝ) + 2) := by
        apply Finset.sum_le_sum
        intro d hd
        exact mul_le_mul_of_nonneg_left
          (card_multiples_intBlock_le (Finset.mem_Icc.mp hd).1 (by linarith) hY) (sfSqCoeff_nonneg d)
    _ = Y * (∑ d ∈ Finset.Icc 1 N, sfSqCoeff d / (d : ℝ)) + 2 * ∑ d ∈ Finset.Icc 1 N, sfSqCoeff d := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro d _; ring
    _ ≤ Y * Real.exp 18 + (9 / 2 : ℝ) * (1 + Real.log (X + Y)) ^ 4 := by
        have h1 := sum_sfSqCoeff_div_le_exp18 N
        have h2 : ∑ d ∈ Finset.Icc 1 N, sfSqCoeff d ≤ (9 / 4 : ℝ) * (1 + Real.log (X + Y)) ^ 4 := by
          have hle1 : ∑ d ∈ Finset.Icc 1 N, sfSqCoeff d ≤
              (9 / 4 : ℝ) * ∑ d ∈ (Finset.Icc 1 N).filter Squarefree,
                ((4 : ℝ) ^ d.primeFactors.card) / (d : ℝ) := by
            rw [Finset.mul_sum, Finset.sum_filter]
            apply Finset.sum_le_sum
            intro d hd
            by_cases hsq : Squarefree d
            · rw [if_pos hsq]
              have := sfSqCoeff_le_four_pow (Finset.mem_Icc.mp hd).1
              linarith [mul_div_assoc (9 / 4 : ℝ) ((4 : ℝ) ^ d.primeFactors.card) (d : ℝ)]
            · rw [if_neg hsq]; simp [sfSqCoeff, hsq]
          have hle2 := sum_squarefree_four_pow_div_le N
          have hle3 := sum_inv_Icc_le_one_add_log hN1
          have hlog_le : Real.log (N : ℝ) ≤ Real.log (X + Y) :=
            Real.log_le_log (by exact_mod_cast hN1) (Nat.floor_le (by linarith))
          have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) :=
            Finset.sum_nonneg fun k _ => by positivity
          have hsum_le_log : ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (X + Y) := by
            linarith
          have hpow := pow_le_pow_left₀ hsum_nn hsum_le_log 4
          have := mul_le_mul_of_nonneg_left (le_trans hle2 hpow) (by norm_num : (0 : ℝ) ≤ 9 / 4)
          linarith
        have hmul := mul_le_mul_of_nonneg_left h1 hY
        linarith

/-- Uniform block-mean-square bound on the Euler-product tail `singularFactor n ^ 2 - singularFactorTrunc w n ^ 2`. -/
theorem sum_singularFactor_tail_intBlock_le {w : ℕ} (hw : 3 ≤ w) {X Y : ℝ} (hX : 1 ≤ X) (hY : 0 ≤ Y) :
    ∑ n ∈ intBlock X Y, (singularFactor n ^ 2 - singularFactorTrunc w n ^ 2) ≤
      Y * (Real.exp 18 * (Real.exp (18 / ((w : ℝ) - 1)) - 1)) +
        (9 / 2 : ℝ) * (1 + Real.log (X + Y)) ^ 4 := by
  let N := ⌊X + Y⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ X + Y by push_cast; linarith)
  have hsum : ∑ n ∈ intBlock X Y, (singularFactor n ^ 2 - singularFactorTrunc w n ^ 2) =
      ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ∃ p ∈ d.primeFactors, w ≤ p),
        sfSqCoeff d * (((intBlock X Y).filter (d ∣ ·)).card : ℝ) := by
    have hrew : ∀ n ∈ intBlock X Y,
        singularFactor n ^ 2 - singularFactorTrunc w n ^ 2 =
        ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ∃ p ∈ d.primeFactors, w ≤ p),
          if d ∣ n then sfSqCoeff d else 0 := by
      intro n hn
      have hn1 : 1 ≤ n := by
        have := (Finset.mem_Ioc.mp hn).1
        have : 1 ≤ ⌊X⌋₊ := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ X by push_cast; exact hX)
        omega
      have hnN : n ≤ N := (Finset.mem_Ioc.mp hn).2
      rw [singularFactor_sq_eq_sum_divisors (by omega),
        singularFactorTrunc_sq_eq_sum_divisors (by omega)]
      have hsub : n.divisors.filter (fun d => ∀ p ∈ d.primeFactors, p < w) ⊆ n.divisors :=
        Finset.filter_subset _ _
      rw [← Finset.sum_sdiff hsub, add_sub_cancel_right, ← Finset.sum_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext d
      simp only [Finset.mem_sdiff, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hdvd, _⟩, hnot⟩
        have hex : ∃ p ∈ d.primeFactors, w ≤ p := by
          by_contra hall; push Not at hall
          exact hnot ⟨⟨hdvd, by omega⟩, hall⟩
        exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega),
          le_trans (Nat.le_of_dvd (by omega) hdvd) hnN⟩, hex⟩, hdvd⟩
      · rintro ⟨⟨_, hex⟩, hdvd⟩
        refine ⟨⟨hdvd, by omega⟩, fun h => ?_⟩
        rcases hex with ⟨p, hp, hpw⟩
        have := h.2 p hp; omega
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsum]
  calc ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ∃ p ∈ d.primeFactors, w ≤ p),
        sfSqCoeff d * (((intBlock X Y).filter (d ∣ ·)).card : ℝ)
      ≤ ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ∃ p ∈ d.primeFactors, w ≤ p),
          sfSqCoeff d * (Y / (d : ℝ) + 2) := by
        apply Finset.sum_le_sum
        intro d hd
        exact mul_le_mul_of_nonneg_left
          (card_multiples_intBlock_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1 (by linarith) hY)
          (sfSqCoeff_nonneg d)
    _ = Y * (∑ d ∈ (Finset.Icc 1 N).filter (fun d => ∃ p ∈ d.primeFactors, w ≤ p),
          sfSqCoeff d / (d : ℝ)) +
        2 * ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ∃ p ∈ d.primeFactors, w ≤ p), sfSqCoeff d := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro d _; ring
    _ ≤ Y * (Real.exp 18 * (Real.exp (18 / ((w : ℝ) - 1)) - 1)) +
          (9 / 2 : ℝ) * (1 + Real.log (X + Y)) ^ 4 := by
        have h1 := sum_sfSqCoeff_div_tail_le (N := N) hw
        have h2 : ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ∃ p ∈ d.primeFactors, w ≤ p), sfSqCoeff d ≤
            (9 / 4 : ℝ) * (1 + Real.log (X + Y)) ^ 4 := by
          have hsub : ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ∃ p ∈ d.primeFactors, w ≤ p), sfSqCoeff d ≤
              ∑ d ∈ Finset.Icc 1 N, sfSqCoeff d :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun d _ _ => sfSqCoeff_nonneg d)
          have hle1 : ∑ d ∈ Finset.Icc 1 N, sfSqCoeff d ≤
              (9 / 4 : ℝ) * ∑ d ∈ (Finset.Icc 1 N).filter Squarefree,
                ((4 : ℝ) ^ d.primeFactors.card) / (d : ℝ) := by
            rw [Finset.mul_sum, Finset.sum_filter]
            apply Finset.sum_le_sum
            intro d hd
            by_cases hsq : Squarefree d
            · rw [if_pos hsq]
              have := sfSqCoeff_le_four_pow (Finset.mem_Icc.mp hd).1
              linarith [mul_div_assoc (9 / 4 : ℝ) ((4 : ℝ) ^ d.primeFactors.card) (d : ℝ)]
            · rw [if_neg hsq]; simp [sfSqCoeff, hsq]
          have hle2 := sum_squarefree_four_pow_div_le N
          have hle3 := sum_inv_Icc_le_one_add_log hN1
          have hlog_le : Real.log (N : ℝ) ≤ Real.log (X + Y) :=
            Real.log_le_log (by exact_mod_cast hN1) (Nat.floor_le (by linarith))
          have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) :=
            Finset.sum_nonneg fun k _ => by positivity
          have hsum_le_log : ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (X + Y) := by
            linarith
          have hpow := pow_le_pow_left₀ hsum_nn hsum_le_log 4
          have := mul_le_mul_of_nonneg_left (le_trans hle2 hpow) (by norm_num : (0 : ℝ) ≤ 9 / 4)
          linarith
        have hmul := mul_le_mul_of_nonneg_left h1 hY
        linarith

/-- Pointwise bound on `(F_W(n) - 𝔖(n))^2` for positive even `n`. -/
theorem primorialApprox_sub_singularSeries_sq_le {w n : ℕ} (hw : 3 ≤ w) (hn : Even n) (hn0 : n ≠ 0) :
    (primorialApprox w n - singularSeries n) ^ 2 ≤
      8 * (twinPrimePartial w - twinPrimeConst) ^ 2 * singularFactor n ^ 2 +
      8 * (singularFactor n ^ 2 - singularFactorTrunc w n ^ 2) := by
  rw [primorialApprox_eq_euler hw hn hn0, singularSeries_eq_two_twinPrimeConst_mul]
  have hfactor : singularFactor n = singularFactorTrunc w n *
      ∏ p ∈ n.primeFactors.filter (fun p => 2 < p ∧ w ≤ p), (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
    unfold singularFactor singularFactorTrunc
    have hunion : n.primeFactors.filter (2 < ·) =
        n.primeFactors.filter (fun p => 2 < p ∧ p < w) ∪
        n.primeFactors.filter (fun p => 2 < p ∧ w ≤ p) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hp, h2⟩; by_cases hlt : p < w; exact Or.inl ⟨hp, h2, hlt⟩; exact Or.inr ⟨hp, h2, by omega⟩
      · rintro (⟨hp, h2, _⟩ | ⟨hp, h2, _⟩) <;> exact ⟨hp, h2⟩
    have hdisj : Disjoint (n.primeFactors.filter (fun p => 2 < p ∧ p < w))
        (n.primeFactors.filter (fun p => 2 < p ∧ w ≤ p)) := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
    rw [hunion, Finset.prod_union hdisj]
  set T := ∏ p ∈ n.primeFactors.filter (fun p => 2 < p ∧ w ≤ p), (((p : ℝ) - 1) / ((p : ℝ) - 2))
  have hT_ge1 : 1 ≤ T := by
    apply one_le_finset_prod
    intro p hp
    have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
    rw [one_le_div (by linarith)]; linarith
  have hAw_ge1 : 1 ≤ singularFactorTrunc w n := by
    unfold singularFactorTrunc
    apply one_le_finset_prod
    intro p hp
    have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
    rw [one_le_div (by linarith)]; linarith
  have hAw_le_A : singularFactorTrunc w n ≤ singularFactor n := by
    rw [hfactor]; nlinarith
  have hsplit : 2 * twinPrimePartial w * singularFactorTrunc w n - 2 * twinPrimeConst * singularFactor n =
      2 * (twinPrimePartial w - twinPrimeConst) * singularFactorTrunc w n -
      2 * twinPrimeConst * singularFactorTrunc w n * (T - 1) := by
    rw [hfactor]; ring
  rw [hsplit]
  have hsq2 : ∀ a b : ℝ, (a - b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by nlinarith [sq_nonneg (a + b)]
  have h1 := hsq2 (2 * (twinPrimePartial w - twinPrimeConst) * singularFactorTrunc w n)
    (2 * twinPrimeConst * singularFactorTrunc w n * (T - 1))
  have hc2_sq : twinPrimeConst ^ 2 ≤ 1 := by
    have h0 := le_of_lt twinPrimeConst_pos
    have h1' := twinPrimeConst_le_one
    nlinarith
  have hT_sq : (T - 1) ^ 2 ≤ T ^ 2 - 1 := by nlinarith
  have hterm1 : 2 * (2 * (twinPrimePartial w - twinPrimeConst) * singularFactorTrunc w n) ^ 2 ≤
      8 * (twinPrimePartial w - twinPrimeConst) ^ 2 * singularFactor n ^ 2 := by
    have hAw_sq : singularFactorTrunc w n ^ 2 ≤ singularFactor n ^ 2 := by nlinarith
    have hnn : 0 ≤ 8 * (twinPrimePartial w - twinPrimeConst) ^ 2 := by positivity
    nlinarith
  have hterm2 : 2 * (2 * twinPrimeConst * singularFactorTrunc w n * (T - 1)) ^ 2 ≤
      8 * (singularFactor n ^ 2 - singularFactorTrunc w n ^ 2) := by
    have hdiff_eq : singularFactor n ^ 2 - singularFactorTrunc w n ^ 2 =
        singularFactorTrunc w n ^ 2 * (T ^ 2 - 1) := by rw [hfactor]; ring
    rw [hdiff_eq]
    have hmul : 2 * (2 * twinPrimeConst * singularFactorTrunc w n * (T - 1)) ^ 2 =
        8 * twinPrimeConst ^ 2 * singularFactorTrunc w n ^ 2 * (T - 1) ^ 2 := by ring
    rw [hmul]
    have hnn1 : 0 ≤ singularFactorTrunc w n ^ 2 * (T - 1) ^ 2 := by positivity
    have hnn2 : 0 ≤ singularFactorTrunc w n ^ 2 := by positivity
    nlinarith
  linarith

/-- Explicit block `L²` tail bound for `F_W - 𝔖`. -/
theorem blockL2Sq_primorialApprox_sub_singularSeries_le {w : ℕ} (hw : 3 ≤ w)
    {X Y : ℝ} (hX : 1 ≤ X) (hY : 0 < Y) :
    blockL2Sq X Y (fun n => primorialApprox w n - singularSeries n) ≤
      8 * (twinPrimePartial w - twinPrimeConst) ^ 2 *
        (Real.exp 18 + (9 / 2 : ℝ) * (1 + Real.log (X + Y)) ^ 4 / Y) +
      8 * (Real.exp 18 * (Real.exp (18 / ((w : ℝ) - 1)) - 1) +
        (9 / 2 : ℝ) * (1 + Real.log (X + Y)) ^ 4 / Y) := by
  unfold blockL2Sq
  have hsum_le : ∑ n ∈ evenBlock X Y, (primorialApprox w n - singularSeries n) ^ 2 ≤
      8 * (twinPrimePartial w - twinPrimeConst) ^ 2 * (∑ n ∈ intBlock X Y, singularFactor n ^ 2) +
      8 * ∑ n ∈ intBlock X Y, (singularFactor n ^ 2 - singularFactorTrunc w n ^ 2) := by
    calc ∑ n ∈ evenBlock X Y, (primorialApprox w n - singularSeries n) ^ 2
        ≤ ∑ n ∈ evenBlock X Y,
            (8 * (twinPrimePartial w - twinPrimeConst) ^ 2 * singularFactor n ^ 2 +
             8 * (singularFactor n ^ 2 - singularFactorTrunc w n ^ 2)) := by
          apply Finset.sum_le_sum
          intro n hn
          have ⟨hIoc, hev⟩ := Finset.mem_filter.mp hn
          have hn1 : 1 ≤ n := by
            have := (Finset.mem_Ioc.mp hIoc).1
            have : 1 ≤ ⌊X⌋₊ := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ X by push_cast; exact hX)
            omega
          exact primorialApprox_sub_singularSeries_sq_le hw hev (by omega)
      _ = 8 * (twinPrimePartial w - twinPrimeConst) ^ 2 * (∑ n ∈ evenBlock X Y, singularFactor n ^ 2) +
          8 * ∑ n ∈ evenBlock X Y, (singularFactor n ^ 2 - singularFactorTrunc w n ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 8 * (twinPrimePartial w - twinPrimeConst) ^ 2 * (∑ n ∈ intBlock X Y, singularFactor n ^ 2) +
          8 * ∑ n ∈ intBlock X Y, (singularFactor n ^ 2 - singularFactorTrunc w n ^ 2) := by
          have hsub : evenBlock X Y ⊆ intBlock X Y := Finset.filter_subset _ _
          have h1 : ∑ n ∈ evenBlock X Y, singularFactor n ^ 2 ≤
              ∑ n ∈ intBlock X Y, singularFactor n ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => sq_nonneg _
          have h2 : ∑ n ∈ evenBlock X Y, (singularFactor n ^ 2 - singularFactorTrunc w n ^ 2) ≤
              ∑ n ∈ intBlock X Y, (singularFactor n ^ 2 - singularFactorTrunc w n ^ 2) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro n hn _
            have hn1 : 1 ≤ n := by
              have := (Finset.mem_Ioc.mp hn).1
              have : 1 ≤ ⌊X⌋₊ := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ X by push_cast; exact hX)
              omega
            have hle : singularFactorTrunc w n ≤ singularFactor n := by
              unfold singularFactor singularFactorTrunc
              have hsub' : n.primeFactors.filter (fun p => 2 < p ∧ p < w) ⊆
                  n.primeFactors.filter (2 < ·) := by
                intro p hp; simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
              rw [← Finset.prod_sdiff hsub']
              have hge1 : 1 ≤ ∏ p ∈ n.primeFactors.filter (2 < ·) \
                  n.primeFactors.filter (fun p => 2 < p ∧ p < w), (((p : ℝ) - 1) / ((p : ℝ) - 2)) := by
                apply one_le_finset_prod
                intro p hp
                have hp2 : (2 : ℝ) < (p : ℝ) := by
                  exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
                rw [one_le_div (by linarith)]; linarith
              have hAw_nn : 0 ≤ ∏ p ∈ n.primeFactors.filter (fun p => 2 < p ∧ p < w),
                  (((p : ℝ) - 1) / ((p : ℝ) - 2)) :=
                Finset.prod_nonneg fun p hp => by
                  have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
                  exact div_nonneg (by linarith) (by linarith)
              nlinarith
            have hAw_nn : 0 ≤ singularFactorTrunc w n := by
              unfold singularFactorTrunc
              exact Finset.prod_nonneg fun p hp => by
                have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1
                exact div_nonneg (by linarith) (by linarith)
            nlinarith
          have hnn : 0 ≤ 8 * (twinPrimePartial w - twinPrimeConst) ^ 2 := by positivity
          nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsum_le (le_of_lt (one_div_pos.mpr hY))
  have hb1 := sum_singularFactor_sq_intBlock_le hX (le_of_lt hY)
  have hb2 := sum_singularFactor_tail_intBlock_le hw hX (le_of_lt hY)
  have hYne : Y ≠ 0 := ne_of_gt hY
  have hnn : 0 ≤ 8 * (twinPrimePartial w - twinPrimeConst) ^ 2 := by positivity
  have hstep : (1 / Y) * (8 * (twinPrimePartial w - twinPrimeConst) ^ 2 *
        (∑ n ∈ intBlock X Y, singularFactor n ^ 2) +
      8 * ∑ n ∈ intBlock X Y, (singularFactor n ^ 2 - singularFactorTrunc w n ^ 2)) ≤
      (1 / Y) * (8 * (twinPrimePartial w - twinPrimeConst) ^ 2 *
        (Y * Real.exp 18 + (9 / 2 : ℝ) * (1 + Real.log (X + Y)) ^ 4) +
      8 * (Y * (Real.exp 18 * (Real.exp (18 / ((w : ℝ) - 1)) - 1)) +
        (9 / 2 : ℝ) * (1 + Real.log (X + Y)) ^ 4)) := by
    apply mul_le_mul_of_nonneg_left _ (le_of_lt (one_div_pos.mpr hY))
    nlinarith
  refine le_trans hmul (le_trans hstep ?_)
  have heq : (1 / Y) * (8 * (twinPrimePartial w - twinPrimeConst) ^ 2 *
        (Y * Real.exp 18 + (9 / 2 : ℝ) * (1 + Real.log (X + Y)) ^ 4) +
      8 * (Y * (Real.exp 18 * (Real.exp (18 / ((w : ℝ) - 1)) - 1)) +
        (9 / 2 : ℝ) * (1 + Real.log (X + Y)) ^ 4)) =
      8 * (twinPrimePartial w - twinPrimeConst) ^ 2 *
        (Real.exp 18 + (9 / 2 : ℝ) * (1 + Real.log (X + Y)) ^ 4 / Y) +
      8 * (Real.exp 18 * (Real.exp (18 / ((w : ℝ) - 1)) - 1) +
        (9 / 2 : ℝ) * (1 + Real.log (X + Y)) ^ 4 / Y) := by
    field_simp [hYne]
  exact le_of_eq heq

/-- `(1 + log(X + X^θ))^4 / X^θ → 0` as `X → ∞` for any `0 < θ ≤ 1`. -/
theorem tendsto_log_pow4_div_rpow {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    Filter.Tendsto (fun X : ℝ => (1 + Real.log (X + X ^ θ)) ^ 4 / X ^ θ)
      Filter.atTop (nhds 0) := by
  have hlo := (isLittleO_log_rpow_atTop (show (0 : ℝ) < θ / 4 by linarith)).tendsto_div_nhds_zero
  -- For `X ≥ 2`, `X + X^θ ≤ 2 * X`, so `1 + log(X + X^θ) ≤ 1 + log 2 + log X ≤ 3 * log X` for `X ≥ e^2`
  have hX_log : Filter.Tendsto (fun X : ℝ => (Real.log X) ^ 4 / X ^ θ) Filter.atTop (nhds 0) := by
    have hpow := hlo.pow 4
    simp only [zero_pow (by norm_num : 4 ≠ 0)] at hpow
    refine hpow.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    rw [div_pow, ← Real.rpow_natCast (X ^ (θ / 4)) 4, ← Real.rpow_mul (le_of_lt hX)]
    congr 2; push_cast; ring
  have h81 : Filter.Tendsto (fun X : ℝ => 81 * ((Real.log X) ^ 4 / X ^ θ)) Filter.atTop (nhds 0) := by
    simpa using hX_log.const_mul 81
  refine squeeze_zero' ?_ ?_ h81
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
    have hY_pos : 0 < X ^ θ := Real.rpow_pos_of_pos (by linarith) θ
    positivity
  · filter_upwards [eventually_ge_atTop (Real.exp 2)] with X hX
    have hX1 : 1 ≤ X := le_trans (by have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2); linarith) hX
    have hY_pos : 0 < X ^ θ := Real.rpow_pos_of_pos (by linarith) θ
    have hY_le_X : X ^ θ ≤ X := by
      simpa using Real.rpow_le_rpow_of_exponent_le hX1 hθ1
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hlogX_ge2 : 2 ≤ Real.log X := by
      have := Real.log_le_log (Real.exp_pos 2) hX
      simpa using this
    have hlog_add : 1 + Real.log (X + X ^ θ) ≤ 3 * Real.log X := by
      have h1 : Real.log (X + X ^ θ) ≤ Real.log (2 * X) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) (by linarith)] at h1
      linarith
    have hnn : 0 ≤ 1 + Real.log (X + X ^ θ) := by
      have : 0 ≤ Real.log (X + X ^ θ) := Real.log_nonneg (by linarith)
      linarith
    have hpow := pow_le_pow_left₀ hnn hlog_add 4
    have hdiv := div_le_div_of_nonneg_right hpow (le_of_lt hY_pos)
    calc (1 + Real.log (X + X ^ θ)) ^ 4 / X ^ θ
        ≤ (3 * Real.log X) ^ 4 / X ^ θ := hdiv
      _ = 81 * ((Real.log X) ^ 4 / X ^ θ) := by ring

/-- For every `0 < θ ≤ 1` and `ε > 0`, there exists `w₀ ≥ 3` such that for every `w ≥ w₀`,
eventually `blockL2Sq X (X^θ) (F_W - 𝔖) < ε`. -/
theorem blockL2Sq_primorialApprox_sub_singularSeries_small
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ w₀ : ℕ, 3 ≤ w₀ ∧ ∀ w : ℕ, w₀ ≤ w →
      ∀ᶠ X : ℝ in Filter.atTop,
        blockL2Sq X (X ^ θ) (fun n => primorialApprox w n - singularSeries n) < ε := by
  -- Choose `w₀ ≥ 3` so that `8 * (C_{2,w} - C_2)^2 * exp 18 < ε / 3` and `8 * exp 18 * (exp(18/(w-1)) - 1) < ε / 3`
  have ht1 : Filter.Tendsto (fun w : ℕ => 8 * (twinPrimePartial w - twinPrimeConst) ^ 2 * Real.exp 18)
      Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun w : ℕ => twinPrimePartial w - twinPrimeConst) Filter.atTop (nhds 0) := by
      simpa using tendsto_twinPrimePartial.sub (tendsto_const_nhds (x := twinPrimeConst))
    have hsq := (hsub.pow 2).const_mul 8 |>.mul_const (Real.exp 18)
    simpa using hsq
  have ht2 : Filter.Tendsto (fun w : ℕ => 8 * (Real.exp 18 * (Real.exp (18 / ((w : ℝ) - 1)) - 1)))
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun w : ℕ => 18 / ((w : ℝ) - 1)) Filter.atTop (nhds 0) := by
      have hsub : Filter.Tendsto (fun w : ℕ => (w : ℝ) - 1) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hsub
    have hexp : Filter.Tendsto (fun w : ℕ => Real.exp (18 / ((w : ℝ) - 1)) - 1) Filter.atTop (nhds 0) := by
      simpa using (Real.continuous_exp.tendsto 0 |>.comp hinv).sub (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using (hexp.const_mul (Real.exp 18)).const_mul 8
  obtain ⟨w₁, hw₁⟩ := (Filter.eventually_atTop.mp (ht1.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 3))))
  obtain ⟨w₂, hw₂⟩ := (Filter.eventually_atTop.mp (ht2.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 3))))
  refine ⟨max (max w₁ w₂) 3, le_max_right _ _, fun w hw => ?_⟩
  have hw3 : 3 ≤ w := le_trans (le_max_right _ _) hw
  have h1 : 8 * (twinPrimePartial w - twinPrimeConst) ^ 2 * Real.exp 18 < ε / 3 :=
    hw₁ w (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hw)
  have h2 : 8 * (Real.exp 18 * (Real.exp (18 / ((w : ℝ) - 1)) - 1)) < ε / 3 :=
    hw₂ w (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hw)
  let K : ℝ := (8 * (twinPrimePartial w - twinPrimeConst) ^ 2 + 8) * (9 / 2 : ℝ)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hlog_ev := (tendsto_log_pow4_div_rpow hθ0 hθ1).eventually
    (gt_mem_nhds (div_pos (by linarith : (0 : ℝ) < ε / 3) hK_pos))
  filter_upwards [hlog_ev, eventually_ge_atTop (1 : ℝ)] with X hlog hX1
  have hY_pos : 0 < X ^ θ := Real.rpow_pos_of_pos (by linarith) θ
  have hbound := blockL2Sq_primorialApprox_sub_singularSeries_le hw3 hX1 hY_pos
  have hKmul : K * ((1 + Real.log (X + X ^ θ)) ^ 4 / X ^ θ) < ε / 3 := by
    have := (lt_div_iff₀ hK_pos).mp hlog
    linarith
  have hrhs_eq : 8 * (twinPrimePartial w - twinPrimeConst) ^ 2 *
        (Real.exp 18 + (9 / 2 : ℝ) * (1 + Real.log (X + X ^ θ)) ^ 4 / X ^ θ) +
      8 * (Real.exp 18 * (Real.exp (18 / ((w : ℝ) - 1)) - 1) +
        (9 / 2 : ℝ) * (1 + Real.log (X + X ^ θ)) ^ 4 / X ^ θ) =
      8 * (twinPrimePartial w - twinPrimeConst) ^ 2 * Real.exp 18 +
      8 * (Real.exp 18 * (Real.exp (18 / ((w : ℝ) - 1)) - 1)) +
      K * ((1 + Real.log (X + X ^ θ)) ^ 4 / X ^ θ) := by
    dsimp [K]; ring
  linarith

end Goldbach



