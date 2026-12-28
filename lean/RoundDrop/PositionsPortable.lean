-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsPattern

@[expose] public section
noncomputable section
namespace RoundDrop.Positions.Expanding

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardRegion.Mixture HubbardRegion.Readout
variable {d : Dim} {s : Sample} {j k : ℕ} {ρ : Operators d s} {l : Period}

open HubbardRegion.Discrete HubbardRegion.Large HubbardRegion.Orbital
open HubbardSurface.Sec1 HubbardSurface.Sec5
variable {W R M E ε C ζ η : ℝ} {t : Sample}

open Window Trial
variable {N : ℕ} {D : Fin N → Set (Space d)} {y : Space d}

/-- A family usable for testing all ambient tori at the same accuracy. -/
structure Tests (d : Dim) (η : ℝ) (D : Fin N → Set (Space d)) : Prop where
  bounds : ∀ i, MeasurableSet (D i) ∧ D i ⊆ domain d ∧ volume (frontier (D i)) = 0
  compare : ∀ (s : Sample) (w : ℝ), 0 < w → w*(2*radius d) ≤ s.L/2 →
    ∀ (c z : Space d) (r : ℝ),
      let A := mapPoint s c w ⁻¹' torusBall s z r
      ∃ i k, D i ⊆ A ∩ domain d ∧ A ∩ domain d ⊆ D k ∧
        weight d (D k) - weight d (D i) ≤ η / rhoStarConst d

lemma test_exists (d : Dim) (he : 0 < η) : ∃ (N : ℕ) (D : Fin N → Set (Space d)), Tests d η D := by
  obtain ⟨N,D,hD,hc⟩ := family d (div_pos he (rhoStarConst_pos d))
  exact ⟨N,D,hD,hc⟩

def totalMass (d : Dim) (j : ℕ) (A : Set (Space d)) := rhoStarConst d * (j:ℝ) * weight d A

lemma finish_counts (h : Tests d η D) (hj : 1 ≤ j) (he : η ≤ 1/2) (hz : 5*η ≤ ζ)
    (hη : 0 < η) (hl : mesh d j s * (2*radius d) ≤ s.L/2)
    (X : Finset (Sites d s)) (hx : X.card = j)
    (hi : ∀ x ∈ X, sitePoint d s x ∈ torusBall s (rate l s • y)
      ((1+η)*(stretch d j * radius d * s.R d)))
    (hc : ∀ i, |count (sampleSet l s j y (D i)) X - totalMass d j (D i)| ≤ 4*η*j) :
    Good d s j ζ X := by
  have hρ := rhoStarConst_pos d
  let c := rate l s • y
  refine ⟨hx,c,fun x hm => ?_,fun z t ht => ?_⟩
  · have hpos := mul_pos (mul_pos (stretch_pos d hj) (radius_pos hρ)) (s.R_pos d)
    exact Set.image_mono (Metric.ball_subset_ball (mul_le_mul_of_nonneg_right
      (by linarith : 1+η ≤ 1+ζ) hpos.le)) (hi x hm)
  let A := mapPoint s c (mesh d j s) ⁻¹' torusBall s z t
  obtain ⟨a,b,ha,hb,hg⟩ := h.compare s _ (mesh_pos _ hj) hl c z t
  obtain ⟨hlo,hhi⟩ := finite_counts hj he ha hb X hi
  have h1 : totalMass d j (D a) ≤ totalMass d j A :=
    mul_le_mul_of_nonneg_left ((weight_mono ha).trans_eq (weight_cut _)) (by positivity)
  have h2 : totalMass d j A ≤ totalMass d j (D b) :=
    mul_le_mul_of_nonneg_left ((weight_cut _).symm.trans_le (weight_mono hb)) (by positivity)
  have h3 : totalMass d j (D b) - totalMass d j (D a) ≤ η*j := by
    rw [totalMass,totalMass,← mul_sub]
    exact (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ rhoStarConst d * (j:ℝ))).trans_eq
      (by field_simp)
  change |numberIn d s X (torusBall s z t) - aim d s j c z t| ≤ ζ*j
  rw [show aim d s j c z t = totalMass d j A from aim_eq s hj c z t hl]
  have hz' := mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg j)
  exact abs_le.mpr ⟨by linarith only [hlo,h2,h3,hz',(abs_le.mp (hc a)).1],
    by linarith only [hhi,h1,h3,hz',(abs_le.mp (hc b)).2]⟩

lemma detect {u : Space d} {x : Sites d s} {A : Set (Space d)}
    (hj : 1 ≤ j) (hl : mesh d j s * (2*radius d) ≤ s.L/2)
    (hu : u ∈ domain d) (he : mapPoint s (rate l s • y) (mesh d j s) u = sitePoint d s x)
    (ha : A ⊆ domain d) : x ∈ sampleSet l s j y A ↔ u ∈ A := by
  rw [mem_sample,← he]
  exact ⟨fun ⟨_,hv,hv'⟩ =>
    (injective_on _ (mesh_pos _ hj) hl (ha hv) hu hv') ▸ hv,fun hx => ⟨_,hx,rfl⟩⟩

lemma witness {x : Sites d s} (hj : 1 ≤ j) (he : η ≤ 1/2)
    (hi : sitePoint d s x ∈ torusBall s (rate l s • y)
      ((1+η)*(stretch d j * radius d * s.R d))) :
    ∃ u ∈ domain d, mapPoint s (rate l s • y) (mesh d j s) u = sitePoint d s x ∧
      u ∈ Metric.ball (0 : Space d) ((1+η)*radius d) := by
  obtain ⟨v,hv,hv'⟩ := hi
  have hw := mesh_pos (d := d) s hj
  have hR := radius_pos (rhoStarConst_pos d)
  let u := (mesh d j s)⁻¹ • (v-rate l s • y)
  have hu : u ∈ Metric.ball (0 : Space d) ((1+η)*radius d) := by
    apply (affine_pull hw).mpr
    rw [show mesh d j s * ((1+η)*radius d) = (1+η)*(stretch d j * radius d * s.R d) by
      unfold mesh; ring]
    exact hv
  refine ⟨u,Metric.ball_subset_ball (by linarith [mul_le_mul_of_nonneg_right he hR.le]) hu,?_,hu⟩
  rw [mapPoint,show mesh d j s • u + rate l s • y = v by
    unfold u; rw [smul_inv_smul₀ hw.ne',sub_add_cancel]]
  exact hv'

theorem transport_counts (h : Tests d η D) (hj : 1 ≤ j) (he : η ≤ 1/2) (hz : 5*η ≤ ζ)
    (hη : 0 < η) (hW : 8 * (stretch d j * radius d) ≤ W) (hL : 4*W*s.R d ≤ s.L)
    (X : Finset (Sites d s)) (hx : X.card = j)
    (hi : ∀ x ∈ X, sitePoint d s x ∈ torusBall s (rate l s • y)
      ((1+η)*(stretch d j * radius d * s.R d)))
    (hc : ∀ i, |count (sampleSet l s j y (D i)) X - totalMass d j (D i)| ≤ 4*η*j) :
    Portable d j ζ W s X := by
  classical
  refine ⟨hx,fun x hm => ?_⟩
  obtain ⟨u,hu,hx',_⟩ := witness hj he (hi x hm)
  have small (v) (hv : v ∈ X) := witness hj he (hi v hv)
  constructor
  · intro t hr ht z
    rw [code,Finset.image_image]
    let m := send s t x z
    let c := vec (unwrap t z) - mesh d j s • u
    have he' : rate (side t) t = 1 := div_self (side t).property.ne'
    have hl := room_of_width hW hL
    have ht' := room_of_width hW (show 4*W*t.R d ≤ t.L by rwa [hr])
    have hm' (v) (hv : v ∈ X) :
        ∃ a ∈ domain d, mapPoint s (rate l s • y) (mesh d j s) a = sitePoint d s v ∧
          mapPoint t (rate (side t) t • c) (mesh d j t) a = sitePoint d t (m v) ∧
          a ∈ Metric.ball (0 : Space d) ((1+η)*radius d) := by
      obtain ⟨a,ha,hv',hball⟩ := small v hv
      refine ⟨a,ha,hv',?_,hball⟩
      rw [he',one_smul]
      exact send_site z (small_coord hW hL hj hu ha hx' hv').1 hr
    have hinj : Set.InjOn m (X : Set (Sites d s)) := by
      intro v hv w hw hmw
      obtain ⟨a,ha,hva,hma,_⟩ := hm' v hv
      obtain ⟨b,hb,hwb,hmb,_⟩ := hm' w hw
      have hab := injective_on _ (mesh_pos _ hj) ht' ha hb
        (hma.trans ((congrArg (sitePoint d t) hmw).trans hmb.symm))
      exact site_inj d s (hva.symm.trans (hab.symm ▸ hwb))
    refine finish_counts (l := side t) (y := c) h hj he hz hη ht' (X.image m)
      ((Finset.card_image_of_injOn hinj).trans hx) ?_ ?_
    · intro v hv
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨b,_,_,hmv,hball⟩ := hm' a ha
      refine ⟨_,?_,hmv⟩
      rw [show (1+η)*(stretch d j * radius d * t.R d) = mesh d j t * ((1+η)*radius d) by
        unfold mesh; ring]
      exact (mem_affine (mesh_pos _ hj)).mpr hball
    intro i
    have hset : X.image m ∩ sampleSet (side t) t j c (D i) =
        (X ∩ sampleSet l s j y (D i)).image m := by
      ext w
      rw [Finset.mem_inter,Finset.mem_image,Finset.mem_image]
      constructor
      · rintro ⟨⟨a,ha,rfl⟩,hh⟩
        obtain ⟨b,hb,h1,h2,_⟩ := hm' a ha
        exact ⟨a,Finset.mem_inter.mpr ⟨ha,(detect hj hl hb h1 (h.bounds i).2.1).mpr
          ((detect hj ht' hb h2 (h.bounds i).2.1).mp hh)⟩,rfl⟩
      rintro ⟨a,ha,rfl⟩
      obtain ⟨hx₁,hx₂⟩ := Finset.mem_inter.mp ha
      obtain ⟨b,hb,h1,h2,_⟩ := hm' a hx₁
      exact ⟨⟨a,hx₁,rfl⟩,(detect hj ht' hb h2 (h.bounds i).2.1).mpr
        ((detect hj hl hb h1 (h.bounds i).2.1).mp hx₂)⟩
    rw [count,hset,Finset.card_image_of_injOn (hinj.mono (by
      intro _ h'; exact (Finset.mem_inter.mp h').1))]
    exact hc i
  intro y hy
  obtain ⟨v,hv,hy',_⟩ := small y hy
  exact (small_coord hW hL hj hu hv hx' hy').2

end RoundDrop.Positions.Expanding
