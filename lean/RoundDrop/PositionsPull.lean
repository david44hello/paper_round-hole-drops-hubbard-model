-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.PositionsReady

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

open HubbardDoping.Body Relocate
open scoped ComplexConjugate
variable (c : Relocate.Chart (Sites d s) (Sites d t))
  (u : Label d j t)

def Carried : Prop :=
  ∀ X, u.f X ≠ 0 → ∀ x ∈ X, c.place (c.back x) = x

lemma image_sum {α : Type} [AddCommMonoid α] (f : Finset (Sites d t) → α)
    (hf : ∀ X, f X ≠ 0 → ∀ x ∈ X, c.place (c.back x) = x) :
    (∑ X : Finset (Sites d s), f (X.image c.place)) = ∑ X, f X := by
  let E := fun X : Finset (Sites d s) => X.image c.place
  have hi : Function.Injective E := Finset.image_injective c.inverse.injective
  rw [← Finset.sum_image hi.injOn]
  refine Finset.sum_subset (Finset.subset_univ _) fun X _ hn => ?_
  by_contra hx
  refine hn (Finset.mem_image.mpr ⟨X.image c.back,Finset.mem_univ _,?_⟩)
  rw [show E (X.image c.back) = _ from Finset.image_image]
  exact (Finset.image_congr (hf X hx)).trans Finset.image_id

lemma pull_normal (hu : Carried c u) :
    Normal (fun x y => u.sg (c.place x) (c.place y)) j (fun X => u.f (X.image c.place)) := by
  refine ⟨fun _ _ => u.norm.sign _ _,fun _ _ h => u.norm.anti _ _
    (fun he => h (c.inverse.injective he)),?_,?_⟩
  · intro X hx
    exact u.norm.holes _ (by rwa [Finset.card_image_of_injective _ c.inverse.injective])
  exact (image_sum c (fun X => ‖u.f X‖^2) (fun X h =>
    hu X (by intro he; simp [he] at h))).trans u.norm.unit

def pull (hu : Carried c u) : Label d j s :=
  ⟨_,_,u.χ ∘ c.place,pull_normal c u hu,fun _ => u.unit _⟩

lemma amplitude (hu : Carried c u) (X : Finset (Sites d s)) (x : Sites d s) :
    amp (pull c u hu).sg (pull c u hu).f X x = amp u.sg u.f (X.image c.place) (c.place x) := by
  simp only [amp,pull,c.inverse.injective.mem_finset_image,Finset.image_insert,
    Finset.prod_image c.inverse.injective.injOn]

lemma correlation (hu : Carried c u) (x y : Sites d s) :
    corr (pull c u hu).sg (pull c u hu).f x y = corr u.sg u.f (c.place x) (c.place y) := by
  rw [corr_entry,corr_entry]
  simp only [amplitude]
  refine image_sum c (fun Y => amp u.sg u.f Y (c.place x) *
    conj (amp u.sg u.f Y (c.place y))) ?_
  intro X h z hz
  have hn : u.f (insert (c.place x) X) ≠ 0 := by
    intro he
    simp [amp,he] at h
  exact hu _ hn z (Finset.mem_insert_of_mem hz)

lemma kernel_move (hu : Carried c u) (Ω : Finset (Sites d s)) :
    move c ((pull c u hu).kernel Ω) = u.kernel (Ω.image c.place) := by
  let K := (pull c u hu).kernel Ω
  have hk : AdmissibleKernel K := (pull c u hu).norm.kernel (pull c u hu).unit _
  have hm := admissible_move c hk
  have hv := u.norm.kernel u.unit (Ω.image c.place)
  have hP (x) : (move c K).P x = (u.kernel (Ω.image c.place)).P x := by
    by_cases hx : x ∈ Ω.image c.place
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      rw [move_P]
      simp only [K,pull,Label.kernel,truncate,compressed,hz,hx,ite_true,Function.comp_apply]
    rw [(hm.2.1 _ hx).1,Label.kernel,(hv.2.1 _ hx).1]
  have hG (x y) : (move c K).Γ x y = (u.kernel (Ω.image c.place)).Γ x y := by
    by_cases hx : x ∈ Ω.image c.place
    · by_cases hy : y ∈ Ω.image c.place
      · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
        rw [move_Γ]
        simp only [K,Label.kernel,truncate,compressed,c.inverse.injective.mem_finset_image,
          hz,hw,and_self,ite_true,correlation]
        rfl
      rw [((hm.2.1 _ hy).2 x).2,Label.kernel,((hv.2.1 _ hy).2 x).2]
    rw [((hm.2.1 _ hx).2 y).1,Label.kernel,((hv.2.1 _ hx).2 y).1]
  exact congrArg₂ (Kernel.mk (Ω.image c.place)) (funext hP) (funext fun x => funext (hG x))

lemma chance_pull (hu : Carried c u) (P : Finset (Sites d t) → Prop) :
    chance (pull c u hu) (fun X => P (X.image c.place)) = chance u P := by
  classical
  unfold chance mean
  exact image_sum c (fun X => weightsOf u X * if P X then 1 else 0)
    (fun X h => hu X (by intro he; simp [weightsOf,he] at h))

end RoundDrop.Positions.Expanding
