-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsResult
public import HubbardRegion.Large.Result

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

/-- A relative lattice pattern can be put back in any sufficiently long
torus with the same physical mesh, at an arbitrary anchor. -/
def Pattern (d : Dim) (j : ℕ) (ζ W R : ℝ) (D : Finset (Lattice d)) : Prop :=
  ∀ t : Sample, t.R d = R → 4*W*R ≤ t.L → ∀ z : Sites d t,
    Good d t j ζ (D.image (fun u => wrap d t.L u + z))

def code (s : Sample) (X : Finset (Sites d s)) (x : Sites d s) :=
  X.image fun y => unwrap s (y-x)

def Portable (d : Dim) (j : ℕ) (ζ W : ℝ) (s : Sample) (X : Finset (Sites d s)) : Prop :=
  X.card = j ∧ ∀ x ∈ X, Pattern d j ζ W (s.R d) (code (d := d) s X x) ∧
    ∀ y ∈ X, ∀ i, |(windowCoord (y i - x i):ℝ)| < W * s.R d / 2

lemma site_inj (d : Dim) (s : Sample) : Function.Injective (sitePoint d s) := by
  intro x y he
  funext i
  have hm (z : ZMod s.L) : (z.val:ℝ) ∈ Set.Ico 0 (0 + (side s).val) := by
    rw [zero_add]
    exact ⟨Nat.cast_nonneg _,Nat.cast_lt.mpr z.val_lt⟩
  have hh := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hm (x i)) (hm (y i))).mp (congrFun he i)
  exact ZMod.val_injective _ (Nat.cast_injective hh)

lemma coord_range {L : ℕ} [NeZero L] (x : ZMod L) :
    (windowCoord x : ℝ) ∈ Set.Ico (-((L:ℝ)/2)) (-((L:ℝ)/2)+L) := by
  have ha : -(L:ℤ) ≤ 2 * windowCoord x ∧ 2 * windowCoord x < (L:ℤ) := by
    have := x.val_lt
    unfold windowCoord
    split <;> constructor <;> omega
  have h1 : -(L:ℝ) ≤ 2 * (windowCoord x:ℝ) := by exact_mod_cast ha.1
  have h2 : 2 * (windowCoord x:ℝ) < (L:ℝ) := by exact_mod_cast ha.2
  constructor <;> linarith

lemma site_lift (x : Sites d s) :
    (periodic d (side s)).cover (vec (unwrap s x)) = sitePoint d s x := by
  rw [← site_wrap,rewrap]

lemma site_add (x y : Sites d s) :
    sitePoint d s (x+y) = sitePoint d s x + sitePoint d s y := by
  rw [← site_lift x,← site_lift y]
  conv_lhs => rw [← rewrap x,← rewrap y,← map_add,site_wrap,vec_add]
  ext a
  simp [periodic,PiLp.add_apply]

lemma small_coord {c : Space d} {x y : Sites d s} {u v : Space d}
    (hW : 8 * (stretch d j * radius d) ≤ W) (hL : 4*W*s.R d ≤ s.L)
    (hj : 1 ≤ j) (hu : u ∈ domain d) (hv : v ∈ domain d)
    (hx : mapPoint s c (mesh d j s) u = sitePoint d s x)
    (hy : mapPoint s c (mesh d j s) v = sitePoint d s y) :
    vec (unwrap s (y-x)) = mesh d j s • (v-u) ∧
      ∀ i, |(windowCoord (y i - x i):ℝ)| < W*s.R d / 2 := by
  let a := mesh d j s • (v-u)
  have hsize : ‖a‖ < W*s.R d / 2 := by
    have ha := mem_ball_zero_iff.mp hu
    have hb := mem_ball_zero_iff.mp hv
    rw [show a = mesh d j s • (v-u) from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (mesh_pos _ hj)]
    refine (mul_lt_mul_of_pos_left (lt_of_le_of_lt (norm_sub_le v u)
      (show ‖v‖ + ‖u‖ < 4*radius d by linarith)) (mesh_pos s hj)).trans_le ?_
    unfold mesh
    linarith only [mul_le_mul_of_nonneg_right hW (s.R_pos d).le]
  have hc (i) : |a i| < W*s.R d / 2 := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le a i).trans_lt hsize
  have hz : (periodic d (side s)).cover (vec (unwrap s (y-x))) =
      (periodic d (side s)).cover a := by
    rw [site_lift,sub_eq_add_neg,site_add]
    have hn : sitePoint d s (-x) = -sitePoint d s x := by
      apply eq_neg_of_add_eq_zero_left
      rw [← site_add,neg_add_cancel]
      ext i
      simp [sitePoint]
    rw [hn,← hy,← hx]
    funext i
    change ((↑((mesh d j s • v + c) i) : AddCircle (side s).val) +
      -↑((mesh d j s • u + c) i)) = ↑(a i)
    rw [← sub_eq_add_neg,← AddCircle.coe_sub,← PiLp.sub_apply,add_sub_add_right_eq_sub,
      ← smul_sub]
  have he : vec (unwrap s (y-x)) = a := by
    ext i
    have hb : a i ∈ Set.Ico (-((s.L:ℝ)/2)) (-((s.L:ℝ)/2)+(side s).val) := by
      change _ ∈ Set.Ico _ (-((s.L:ℝ)/2)+s.L)
      constructor <;> linarith [abs_lt.mp (hc i)]
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (side s).val)
      (coord_range (y i-x i)) hb).mp (congrFun hz i)
  refine ⟨he,fun i => ?_⟩
  change |vec (unwrap s (y-x)) i| < _
  rw [he]
  exact hc i

def send (s t : Sample) (x : Sites d s) (z : Sites d t) (y : Sites d s) :=
  wrap d t.L (unwrap s (y-x)) + z

lemma send_site {x y : Sites d s} {u v : Space d} (z : Sites d t)
    (he : vec (unwrap s (y-x)) = mesh d j s • (v-u)) (hr : t.R d = s.R d) :
    mapPoint t (vec (unwrap t z) - mesh d j s • u) (mesh d j t) v =
      sitePoint d t (send s t x z y) := by
  have hm : mesh d j t = mesh d j s := by rw [mesh,mesh,hr]
  rw [send,site_add,site_wrap,← site_lift z,he,mapPoint,hm,smul_sub,
    show mesh d j s • v + (vec (unwrap t z) - mesh d j s • u) =
      mesh d j s • v - mesh d j s • u + vec (unwrap t z) by abel]
  ext i
  simp [periodic,PiLp.add_apply]

lemma room_of_width (hW : 8 * (stretch d j * radius d) ≤ W) (hL : 4*W*s.R d ≤ s.L) :
    mesh d j s * (2*radius d) ≤ s.L/2 := by
  have h0 := Nat.cast_nonneg (α := ℝ) s.L
  unfold mesh
  linarith only [h0,hL,mul_le_mul_of_nonneg_right hW (s.R_pos d).le]

end RoundDrop.Positions.Expanding
