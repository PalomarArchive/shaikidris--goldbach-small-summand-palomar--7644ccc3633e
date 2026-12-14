module
public import SmallRadiusRoundedFourthEndpoint
public import SmallRadiusUniformMarkedMoment
public import MomentWeightedMarker
@[expose] public section
namespace PrimeShifts
open Finset Filter MeasureTheory Set
open scoped ContDiff SchwartzMap Topology

/-- Uniform marked-moment asymptotics on the paper's rounded selected
classes, under all-power unweighted prime-progression savings. -/
theorem rounded_selected_marked_moment_of_bigO_savings_le_one
    (M : ℕ) (w χ G : ℝ → ℝ) (ρ r σ σ' θ C₀ : ℝ)
    (hρ : 0 < ρ) (hr : 0 < r) (hgap : (ρ+ρ)+(ρ+ρ) < σ) (hσσ : σ < σ')
    (hσθ : σ' < θ) (hθ : θ ≤ 1) (hC₀ : 0 < C₀)
    (hw : ContDiff ℝ ∞ w) (hwcompact : HasCompactSupport w)
    (hχ : ContDiff ℝ ∞ χ) (hcut : ∀ x, ρ ≤ |x| → χ x = 0)
    (hvanish : ∀ x, x < r → w x = 0)
    (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G) (hGs : ∀ x, ρ ≤ x → G x = 0)
    (H : ℝ → Finset ℤ) (D : ℝ → ℤ)
    (hstruct : ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ ∀ a ∈ H L, a ≠ 0 ∧ |a| ≤ D L)
    (hweights : ∀ᶠ L : ℝ in atTop,
      (∑ h ∈ H L, truncatedShiftWeight (smallRadiusCutoff L) h) ≤ C₀*L/4)
    (hBV : ∀ T : ℕ, ∃ A : ℝ, ∀ᶠ L : ℝ in atTop,
      (∑ q ∈ squarefreeCorrelationModuli (⌈Real.exp (σ'*L)⌉₊),
        maxReducedProgressionError (roundedFullPrimes θ L) (roundedFullY θ L) q) ≤
        A * ((roundedFullY θ L:ℝ) / L^T)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
      ∀ b ∈ selectedShiftClasses (H L) L C₀,
      let J := (H L).filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) b)
      let N := ⌈Real.exp (ρ*L)⌉₊
      |(∑ a ∈ J, (∑ n ∈ (roundedFullPrimes θ L).filter (fun n => n % primorial (smallRadiusCutoff L) = b),
        Real.log n * ((fullPrimeMarker (((n:ℤ)+a).toNat) L G)^2 *
          (simplexDeletedWeight N n M w χ L J a)^2)) /
          ((roundedFullY θ L:ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))) -
      ∑ j ∈ Finset.range (M+1),
        (j+1:ℝ)*((J.card.choose (j+1):ℕ):ℝ)*
          (((primorial (smallRadiusCutoff L):ℝ)/(Nat.totient (primorial (smallRadiusCutoff L)):ℝ))/L)^(j+1)*
          markedSquareCoefficient M j w χ G| < ε := by
  classical
  let J : ℝ → ℕ → Finset ℤ := fun L b => (H L).filter (shiftGoodInClass (primorial (smallRadiusCutoff L)) b)
  let C : ℝ → Finset ℕ := fun L => selectedShiftClasses (H L) L C₀
  let N : ℝ → ℕ := fun L => ⌈Real.exp (ρ*L)⌉₊
  let X : ℝ → ℕ := roundedFullX
  let Y : ℝ → ℕ := roundedFullY θ
  let P : ℝ → Finset ℕ := roundedFullPrimes θ
  let K : ℝ → ℕ := fun L => ⌈Real.exp (σ'*L)⌉₊
  have hσ' : 0 < σ' := by linarith
  have hσ'2 : σ' < 2 := by linarith
  have hθpos : 0 < θ := by linarith
  have hselected : ∀ᶠ L : ℝ in atTop, (C L).Nonempty := by
    filter_upwards [hstruct,hweights,smallRadiusCutoff_tendsto.eventually_ge_atTop 2] with L hs hw' hK
    have hhalf := selected_half_of_truncated_weight_sum (H L) L C₀ hs.1 hC₀ hK hw'
    have hpos : (0:ℝ) < (reducedShiftClasses (primorial (smallRadiusCutoff L))).card := by
      rw [reducedShiftClasses_card]
      exact_mod_cast Nat.totient_pos.mpr (primorial_pos _)
    apply Finset.card_pos.mp
    have hspos : (0:ℝ) < (selectedShiftClasses (H L) L C₀).card := by linarith
    exact_mod_cast hspos
  have hdata := rounded_selected_fourth_geometry ρ σ θ C₀ hρ hgap (by linarith) hθpos hθ H D hstruct
  have hNupper : ∀ᶠ L : ℝ in atTop, (((N L)^4:ℕ):ℝ) ≤ Real.exp (σ*L) := by
    filter_upwards [rounded_four_divisor_level_bounds ρ σ hρ hgap] with L h
    exact h.2.2
  have hgeom : ∀ᶠ L : ℝ in atTop,
      2 ≤ K L ∧ 1 ≤ Real.log (K L) ∧ 1 ≤ 2*L ∧
      Real.log (K L) ≤ 2*L ∧ Real.log (X L+Y L) ≤ 2*L ∧ K L ≤ Y L ∧
      (∀ p ∈ P L, p.Prime ∧ X L ≤ p ∧ p ≤ X L+Y L) := by
    filter_upwards [rounded_four_interval_geometry ρ σ' θ hρ (by linarith) hσθ hθ,
      exponential_cutoff_log_conditions σ' hσ' hσ'2,
      exponential_cutoff_below_interval σ' θ hσ' hσθ,
      rounded_exponential_source_conditions θ hθpos hθ] with L hfour hg hc hr
    obtain ⟨_,_,_,_,_,htop,_⟩ := hfour
    obtain ⟨hK,hKlog,hL,hKbound⟩ := hg
    have hKY := hc (Y L) hr.2.2.2
    refine ⟨hK,hKlog,hL,hKbound,htop,hKY,?_⟩
    intro p hp
    have hp' := hp
    simp only [P,roundedFullPrimes,primesInBlock,Finset.mem_filter,Finset.mem_Ioc] at hp'
    have hfloor : ⌊(roundedFullX L:ℝ)⌋₊ = roundedFullX L := by simp
    rw [hfloor] at hp'
    have hfloor2 : ⌊(roundedFullX L:ℝ) + (roundedFullY θ L:ℝ)⌋₊ = roundedFullX L + roundedFullY θ L := by
      rw [← Nat.cast_add, Nat.floor_natCast]
    rw [hfloor2] at hp'
    exact ⟨hp'.2,hp'.1.1.le,hp'.1.2⟩
  have hstruct' : ∀ᶠ L : ℝ in atTop, ∀ b ∈ C L,
      1 ≤ D L ∧ (D L:ℝ) ≤ L^2 ∧ ∀ a ∈ J L b, |a| ≤ D L := by
    filter_upwards [hstruct] with L h b hb
    exact ⟨h.2.1,h.2.2.1,fun a ha => (h.2.2.2 a (Finset.mem_filter.mp ha).1).2⟩
  have hsave := selected_fourth_savings_of_bigO σ σ' hσσ J C D X Y N P hstruct' hNupper hgeom hBV
  have hNsource : ∀ᶠ L : ℝ in atTop, (((N L)^2*(N L)^2:ℕ):ℝ) ≤ Real.exp (σ*L) := by
    filter_upwards [hNupper] with L hn
    convert hn using 1 <;> push_cast <;> ring
  have hDsource : ∀ᶠ L : ℝ in atTop, (D L:ℝ) ≤ L^2 ∧ ∀ a ∈ H L, |a| ≤ D L := by
    filter_upwards [hstruct] with L h
    exact ⟨h.2.2.1,fun a ha => (h.2.2.2 a ha).2⟩
  have hsource := rounded_full_block_source_properties θ σ hθpos hθ (by linarith) H D (fun L => (N L)^2) hNsource hDsource
  have hbase : ∀ᶠ L : ℝ in atTop, ∀ b ∈ C L, 0 < L ∧ Real.exp (ρ*L) ≤ N L ∧
      (∀ d : ℕ, N L < d → G (Real.log d / L) = 0) ∧
      (∀ a ∈ J L b, shiftGoodInClass (primorial (smallRadiusCutoff L)) b a ∧
        (∀ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b),
          (n:ℤ)+a = ((((n:ℤ)+a).toNat:ℕ):ℤ)) ∧
        (∀ n ∈ (P L).filter (fun n => n % primorial (smallRadiusCutoff L) = b),
          ((n:ℤ)+a).toNat ≠ 0)) := by
    filter_upwards [hdata,hsource] with L hd hp b hb
    obtain ⟨hL,_,_,_,hN,_,_,_,_,_,hgood,hnz,_⟩ := hd b hb
    refine ⟨hL,hN,marker_support_from_simplex (N L) L ρ G hL hN hGs,?_⟩
    intro a ha
    have haH : a ∈ H L := (Finset.mem_filter.mp ha).1
    refine ⟨hgood a ha,?_,?_⟩
    · intro n hn
      have hpos := hp.2.2 n (Finset.mem_filter.mp hn).1 a haH
      exact (Int.toNat_of_nonneg hpos.le).symm
    · intro n hn
      have hpos := hp.2.2 n (Finset.mem_filter.mp hn).1 a haH
      have hcast := Int.toNat_of_nonneg hpos.le
      intro heq
      rw [heq] at hcast
      norm_num at hcast
      omega
  apply conditioned_marked_uniform_moment_of_unweighted_savings M w χ G ρ r C₀ hρ hr hC₀.le
    hw hwcompact hχ hcut hvanish hG hGc hGs J C D N P Y
    (fun _ a n => ((n:ℤ)+a).toNat) X K (fun L => 2*L) (fun s => 3*s+3)
    (by exact tendsto_id.const_mul_atTop (by norm_num)) hselected hbase ?_ ?_
  · filter_upwards [hdata] with L hd b hb
    obtain ⟨hL,hD,hDle,hshift,hN,hN4,hY,hP,hb,hbc,hgood,hnz,hsize⟩ := hd b hb
    exact ⟨hL,hD,hDle,hshift,hN4,hY,hP,hb,hbc,hsize⟩
  · intro s hs
    exact hsave s

#print axioms rounded_selected_marked_moment_of_bigO_savings_le_one
end PrimeShifts
