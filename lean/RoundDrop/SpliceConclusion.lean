-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import RoundDrop.SpliceMatch
public import RoundDrop.SpliceBill
public import RoundDrop.SpliceAccount
public import RoundDrop.SpliceInputs

@[expose] public section
noncomputable section
namespace RoundDrop.Splice

open HubbardCoexistence HubbardFerro HubbardRegion HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim}

open scoped Classical

/-- Synthesis of the three spatial profiles, the spinor sea and the
spectral state. The constants C and T are independent of w. All factors
depending on w are absorbed into the coefficient of the defect. -/
theorem joining_of_pieces (hsmooth : Smoothing d) (hfund : Funding d)
    (hmask : Mask d) (hturn : Turn d) (hamp : Amplitudes d) : Joining d := by
  intro θ C₀ h₀
  obtain ⟨K,hK⟩ := Blowup.cutoff_lip θ
  obtain ⟨D,hD,hsm⟩ := hsmooth
  obtain ⟨C,hC,ht⟩ := hturn D hD
  obtain ⟨T,hT,ha⟩ := hamp θ D hD
  choose! B hB hM using hmask θ D hD
  choose! R hR hr using ht
  choose! V hV hv using ha
  let L := fun w => loadFactor w D (B w) (R w) (V w)
  have hL (w : ℝ) (hw : 1 ≤ w) : 0 < L w :=
    load_pos w hD (hB w hw) (hR w hw) (hV w hw)
  obtain ⟨A,hA,hf⟩ := hfund L hL θ C₀ h₀
  have hh := cap_pos hC hT
  have hc := total_pos (d := d) (K := K) h₀ hh
  refine ⟨totalFactor d C₀ K (capFactor C T)*A,mul_pos hc hA,fun w hw => ?_⟩
  obtain ⟨B₀,r₀,s₀,hb,hr₀,hs,h⟩ := hf w hw
  refine ⟨B₀,r₀,s₀,hb,hr₀,hs,fun Q e u hQ hu => ?_⟩
  obtain ⟨m,hl,hm,hd⟩ := hsm u hu.1
  have hsm' : Smoothed u m D := ⟨hl,hm,hd⟩
  obtain ⟨hs',hf'⟩ := h Q e u hQ hu
  obtain ⟨p,hp,J,hj,hi⟩ := hf' m hl.choose_spec.continuous.measurable
  obtain ⟨M,hM'⟩ := hM w hw Q u m hu.1 hsm'
  obtain ⟨r,hr'⟩ := hr w hw Q u m p hu.1 hsm' hp
  obtain ⟨a,ψ,ha'⟩ := hv w hw Q e u m hs' hu.1 hsm'
  obtain ⟨P,h₁,h₂,h₃,_⟩ := match_plan d θ Q e u w p m M r a ψ _ _ _ _ _
    hw hu.1 hp hM' hr' ha'
  have hbill := bills P hw hu.1 hD (hB w hw) (hR w hw) (hV w hw) hC hT hp
    hsm' hM' hr' ha' hj h₁ h₂ h₃
  obtain ⟨c,hw',hret,hprice⟩ := P.attain hw hs' hK h₀ hu.1 hu.2.1 hh hj.integrable hbill
  refine ⟨c,hw',hret,hprice.trans (add_le_add le_rfl ?_)⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hi hc.le

end RoundDrop.Splice
