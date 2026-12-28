-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsBoxEvent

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

open Trial

def decode (d : Dim) (R : ℝ) (ξ : PointConfig d.toNat W) : Finset (Lattice d) :=
  insert 0 (Quotient.liftOn ξ.2 (fun v : Fin ξ.1 → Cube d.toNat W =>
    Finset.univ.image fun i a => ⌊(v i).val a * R⌋) (by
      rintro x y ⟨σ,rfl⟩
      ext z
      simp only [Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply]
      exact ⟨fun ⟨i,hi⟩ => ⟨σ.symm i,by rwa [Equiv.apply_symm_apply]⟩,
        fun ⟨i,hi⟩ => ⟨σ i,hi⟩⟩))

def approved (d : Dim) (j : ℕ) (ζ W R : ℝ) (ξ : PointConfig d.toNat W) :=
  ξ.1 + 1 = j ∧ Pattern d j ζ W R (decode d R ξ)

lemma read_coordinates {V : Type} [DecidableEq V] (H X : Finset V) (x : V) (hx : x ∈ X)
    (he : H = X.erase x) (z : V → Lattice d) (hz : z x = 0) (hr : 0 < R)
    (v : Fin H.card → Cube d.toNat W)
    (hv : ∀ i a, (v i).val a = (z (H.equivFin.symm i).val a : ℝ) / R) :
    decode d R (W := W) ⟨H.card,Quotient.mk _ v⟩ = X.image z := by
  have hf : (fun i a => ⌊(v i).val a * R⌋) =
      (fun i => z (H.equivFin.symm i).val) := by
    funext i a
    rw [hv,div_mul_cancel₀ _ hr.ne',Int.floor_intCast]
  change insert 0 (Finset.univ.image (fun i a => ⌊(v i).val a * R⌋)) = _
  rw [hf]
  have hi : (Finset.univ.image fun i => z (H.equivFin.symm i).val) = H.image z := by
    ext w
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,(H.equivFin.symm i).property,rfl⟩
    rintro ⟨y,hy,rfl⟩
    exact ⟨H.equivFin ⟨y,hy⟩,by rw [Equiv.symm_apply_apply]⟩
  rw [hi,← hz,← Finset.image_insert,he,Finset.insert_erase hx]

lemma torus_read (hl : 4*W*s.R d ≤ s.L)
    (S : Occupation d s) (hS : (emptySites S).card = j) (x : Sites d s) (hx : x ∈ emptySites S)
    (h : approved d j ζ W (s.R d) (otherWindowHoleConfig d s.L (s.R d) W (s.R_pos d) x S)) :
    Good d s j ζ (emptySites S) := by
  let R := s.R d
  let U := typicalWindowBox d s.L R W x
  let H := U.filter fun y => y ≠ x ∧ (y,(0:Fin 2)) ∉ S ∧ (y,(1:Fin 2)) ∉ S
  have hh : H.card + 1 = j := h.1
  have hsub := sees_all hS hx U hh
  have he : H = (emptySites S).erase x := by
    ext y
    rw [Finset.mem_filter,Finset.mem_erase]
    exact ⟨fun hy => ⟨hy.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy.2.2⟩⟩,
      fun hy => ⟨hsub (Finset.mem_erase.mpr hy),hy.1,(Finset.mem_filter.mp hy.2).2⟩⟩
  have hcode : decode d R (otherWindowHoleConfig d s.L R W (s.R_pos d) x S) =
      code (d := d) s (emptySites S) x := by
    refine read_coordinates H _ x hx he (fun y => unwrap s (y-x)) ?_ (s.R_pos d)
      (fun i => ⟨fun a => (windowCoord ((H.equivFin.symm i).val a - x a):ℝ)/R,?_⟩)
      (fun _ _ => rfl)
    · ext a
      simp [unwrap,windowCoord,NeZero.pos s.L]
    intro a
    have hi := (Finset.mem_filter.mp (Finset.mem_filter.mp (H.equivFin.symm i).property).1).2 a
    have hr : 0 < R := s.R_pos d
    rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,abs_le]
    constructor <;> linarith [hi.1,hi.2]
  have hp := h.2 s rfl hl x
  rw [hcode,code,Finset.image_image] at hp
  simpa only [Function.comp_def,rewrap,sub_add_cancel,Finset.image_id'] using hp

lemma box_read {Q : Box d.toNat} {S : Finset (↥Q.sites × Fin 2)}
    (hS : (emptySites S).card = j) (h : BoxOK d j ζ W R Q (emptySites S)) (hr : 0 < R)
    {x : ↥Q.sites} (hx : x ∈ emptySites S) :
    approved d j ζ W R (boxOtherWindowHoleConfig Q R W hr x S) := by
  let H := (boxWindowBox Q R W x).filter
    fun y => y ≠ x ∧ (y,(0:Fin 2)) ∉ S ∧ (y,(1:Fin 2)) ∉ S
  have he : H = (emptySites S).erase x := by
    ext y
    rw [Finset.mem_filter,Finset.mem_erase]
    exact ⟨fun hy => ⟨hy.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy.2.2⟩⟩,
      fun hy => ⟨h.1 _ hx _ hy.2,hy.1,(Finset.mem_filter.mp hy.2).2⟩⟩
  have hcode : decode d R (boxOtherWindowHoleConfig Q R W hr x S) =
      (emptySites S).image (fun y => y.val - x.val) := by
    refine read_coordinates H _ x hx he (fun y => y.val-x.val) (sub_self _) hr
      (fun i => ⟨fun a => (((H.equivFin.symm i).val.val a - x.val a:ℤ):ℝ)/R,?_⟩)
      (fun _ _ => rfl)
    intro a
    have hi := (Finset.mem_filter.mp (Finset.mem_filter.mp (H.equivFin.symm i).property).1).2 a
    rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,abs_le]
    constructor <;> linarith [hi.1,hi.2]
  refine ⟨?_,hcode.symm ▸ h.2 x hx⟩
  change H.card + 1 = j
  rw [he,Finset.card_erase_add_one hx,hS]

end RoundDrop.Positions.Expanding
