module

public import QuantumInformationStructures.StrongEntropyDecomposition.GeneralState.EntropyTaylor
public import QuantumInformationStructures.StrongEntropyDecomposition.GeneralState.QuantumPinsker
public import QuantumInformationStructures.StrongEntropyDecomposition.GeneralState.SymmetricRemainder
public import QuantumInformationStructures.StrongEntropyDecomposition.Concentration

@[expose] public section

/-! The state-level square-root entropy bound and the normalized concentration consequences. -/

set_option autoImplicit false
set_option warningAsError true

open HermitianMat
open scoped InnerProductSpace RealInnerProductSpace Matrix.Norms.L2Operator ComplexOrder

namespace StrongEntropyStateBridge

noncomputable section

variable {A B C D I : Type}
variable [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype I]
variable [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq I]

/-- The four signed contributions to the tripartite relative-entropy gap. -/
def signedDivergence (S P : MState (A × D × C)) : ℝ :=
  divergence S P + divergence S.traceLeft.traceRight P.traceLeft.traceRight -
    divergence S.assoc'.traceRight P.assoc'.traceRight - divergence S.traceLeft P.traceLeft

/-- A positive affine perturbation in a traceless direction is a state. -/
private def stateOnRay (P : MState I) (W : HermitianMat I ℂ) (hW : W.trace = 0) (v : ℝ)
    (hv : 0 ≤ P.M + v • W) : MState I where
  M := P.M + v • W
  nonneg := hv
  tr := by rw [HermitianMat.trace_add, HermitianMat.trace_smul, P.tr, hW, mul_zero, add_zero]

/-- A tripartite spectral floor bounds the signed gap for all input states, including
singular inputs. The coefficient matches the symmetric endpoint expansion. -/
theorem tripartite_estimate (S P : MState (A × D × C)) {m : ℝ}
    (hm : 0 < m) (hfloor : m • (1 : HermitianMat (A × D × C) ℂ) ≤ P.M)
    (hsmall : ‖(defect P).mat‖ ≤ 1) :
    -((8/m^2 + 8/(3*m)) * Real.sqrt ‖(defect P).mat‖) * divergence S P ≤
      signedDivergence S P := by
  let h := ‖(defect P).mat‖
  have h0 : 0 ≤ h := norm_nonneg _
  have hlo (X : MState (A × D × C)) : -h ≤ signedDivergence X P :=
    marginal_unscaled_bound X P
  by_cases hz : h = 0
  · rw [show ‖(defect P).mat‖ = 0 from hz, Real.sqrt_zero, mul_zero, neg_zero, zero_mul]
    simpa only [hz, neg_zero] using hlo S
  have hh := lt_of_le_of_ne h0 (Ne.symm hz)
  let t := (S.m - P.m).traceNorm
  have ht0 : 0 ≤ t := Matrix.traceNorm_nonneg _
  by_cases htz : t = 0
  · have he : S = P := by
      have h := (Matrix.traceNorm_zero_iff _).mp htz
      apply MState.ext_m
      exact sub_eq_zero.mp h
    subst S
    simp [signedDivergence, divergence]
  have ht := lt_of_le_of_ne ht0 (Ne.symm htz)
  let W : HermitianMat (A × D × C) ℂ := t⁻¹ • (S.M - P.M)
  have hW : W.mat.traceNorm ≤ 1 := by
    change (((t⁻¹ : ℝ) : ℂ) • (S.m - P.m)).traceNorm ≤ 1
    rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr ht0)]
    change t⁻¹ * t ≤ 1
    rw [inv_mul_cancel₀ ht.ne']
  have htrW : W.trace = 0 := by
    simp [W, HermitianMat.trace_smul, HermitianMat.trace_sub]
  have hSt : P.M + t • W = S.M := by
    dsimp only [W]
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    abel
  let b := m/2
  have hb : 0 < b := half_pos hm
  let s := b * Real.sqrt (Real.sqrt h)
  have hs : 0 < s := mul_pos hb (Real.sqrt_pos_of_pos (Real.sqrt_pos_of_pos hh))
  have hroot : Real.sqrt (Real.sqrt h) ≤ 1 := by
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    simpa only [Real.sqrt_one] using (Real.sqrt_le_sqrt (show h ≤ 1 from hsmall))
  have hsb : s ≤ b := mul_le_of_le_one_right hb.le hroot
  let : Nonempty A := (nonempty_prod.mp P.nonempty).1
  let : Nonempty C := (nonempty_prod.mp P.traceLeft.nonempty).2
  let e := (Equiv.prodAssoc A D C).symm
  let U := W.traceLeft
  let V := U.traceRight
  let Z := (W.reindex e).traceRight
  have hU : U.mat.traceNorm ≤ 1 := (traceNorm_traceLeft_le W).trans hW
  have hV : V.mat.traceNorm ≤ 1 := (traceNorm_traceRight_le U).trans hU
  have hZ : Z.mat.traceNorm ≤ 1 := by
    refine (traceNorm_traceRight_le (W.reindex e)).trans ?_
    exact (traceNorm_reindex_eq W e).le.trans hW
  have htrU : U.trace = 0 := (traceLeft_trace W).trans htrW
  have htrV : V.trace = 0 := (traceRight_trace U).trans htrU
  have htrZ : Z.trace = 0 := by rw [show Z = (W.reindex e).traceRight from rfl,
    traceRight_trace, trace_reindex, htrW]
  have hQ (v : ℝ) (hv : |v| ≤ s) : b • (1 : HermitianMat (A × D × C) ℂ) ≤ P.M + v • W := by
    apply affine_floor _ _ _ hW (hv.trans hsb)
    rw [show 2*b = m by dsimp only [b]; ring]
    exact hfloor
  have hp (v : ℝ) (hv : |v| ≤ s) : 0 ≤ P.M + v • W :=
    zero_le_iff.mpr (posDef_of_floor _ hb (hQ v hv)).posSemidef
  let ray (v : ℝ) (hv : |v| ≤ s) : MState (A × D × C) :=
    stateOnRay P W htrW v (hp v hv)
  let r (v : ℝ) := if hv : |v| ≤ s then signedDivergence (ray v hv) P else signedDivergence S P
  have hrt : r t = signedDivergence S P := by
    dsimp only [r]
    split_ifs with ht'
    · have hsame : ray t ht' = S := MState.ext hSt
      rw [hsame]
    · rfl
  have hSfloor : b • (1 : HermitianMat (A × D × C) ℂ) ≤ P.M :=
    (smul_le_smul_of_nonneg_right (by dsimp [b]; linarith only [hm]) zero_le_one).trans hfloor
  obtain ⟨a, c, hACD⟩ := trace_log_cubic_remainder P.M W hb hSfloor hW htrW
  obtain ⟨aU, cU, hCD⟩ := trace_log_cubic_remainder P.traceLeft.M U hb
    (floor_traceLeft P.M hb.le hSfloor) hU htrU
  obtain ⟨aV, cV, hD⟩ := trace_log_cubic_remainder P.traceLeft.traceRight.M V hb
    (floor_traceRight P.traceLeft.M hb.le (floor_traceLeft P.M hb.le hSfloor)) hV htrV
  obtain ⟨aZ, cZ, hAD⟩ := trace_log_cubic_remainder P.assoc'.traceRight.M Z hb
    (floor_traceRight (P.M.reindex e) hb.le (floor_reindex P.M e hSfloor)) hZ htrZ
  have hUfloor (v : ℝ) (hv : |v| ≤ s) :
      b • (1 : HermitianMat (D × C) ℂ) ≤ P.traceLeft.M + v • U := by
    have he := floor_traceLeft _ hb.le (hQ v hv)
    rw [traceLeft_add, traceLeft_smul] at he
    exact he
  have hVfloor (v : ℝ) (hv : |v| ≤ s) :
      b • (1 : HermitianMat D ℂ) ≤ P.traceLeft.traceRight.M + v • V := by
    have he := floor_traceRight _ hb.le (hUfloor v hv)
    rw [traceRight_add, traceRight_smul] at he
    exact he
  have hZfloor (v : ℝ) (hv : |v| ≤ s) :
      b • (1 : HermitianMat (A × D) ℂ) ≤ P.assoc'.traceRight.M + v • Z := by
    have he := floor_traceRight _ hb.le (floor_reindex (P.M + v • W) e (hQ v hv))
    rw [← reindex_add, reindex_smul, traceRight_add, traceRight_smul] at he
    exact he
  have hexpand : ∃ a' c' : ℝ, -h ≤ r (-s) ∧ -h ≤ r s ∧
      ∀ v : ℝ, |v| ≤ s → |r v - (a'*v^2 + c'*v^3)| ≤ (8/(3*m^3))*v^4 := by
    refine ⟨a+aV-aZ-aU, c+cV-cZ-cU, ?_, ?_, ?_⟩
    · have hsNeg : |-s| ≤ s := by rw [abs_neg, abs_of_pos hs]
      change -h ≤ (if hv : |-s| ≤ s then signedDivergence (ray (-s) hv) P
        else signedDivergence S P)
      rw [dite_eq_left hsNeg]
      exact hlo (ray (-s) hsNeg)
    · have hsPos : |s| ≤ s := by rw [abs_of_pos hs]
      change -h ≤ (if hv : |s| ≤ s then signedDivergence (ray s hv) P
        else signedDivergence S P)
      rw [dite_eq_left hsPos]
      exact hlo (ray s hsPos)
    · intro v hv
      rw [show r v = signedDivergence (ray v hv) P from dite_eq_left hv]
      have hacd' : |divergence (ray v hv) P - (a*v^2+c*v^3)| ≤ v^4/(12*b^3) :=
        hACD v (hQ v hv)
      have hacd := abs_le.mp hacd'
      have hu' : |divergence (ray v hv).traceLeft P.traceLeft - (aU*v^2+cU*v^3)| ≤
          v^4/(12*b^3) := by
        simpa only [ray, stateOnRay, divergence, MState.traceLeft, traceLeft_add, traceLeft_smul]
          using hCD v (hUfloor v hv)
      have hw' : |divergence (ray v hv).traceLeft.traceRight P.traceLeft.traceRight -
          (aV*v^2+cV*v^3)| ≤ v^4/(12*b^3) := by
        simpa only [ray, stateOnRay, divergence, MState.traceLeft, MState.traceRight,
          traceLeft_add, traceLeft_smul, traceRight_add, traceRight_smul]
          using hD v (hVfloor v hv)
      have hz' : |divergence (ray v hv).assoc'.traceRight P.assoc'.traceRight -
          (aZ*v^2+cZ*v^3)| ≤ v^4/(12*b^3) := by
        change |⟪((P.M + v • W).reindex e).traceRight,
          ((P.M + v • W).reindex e).traceRight.log - P.assoc'.traceRight.M.log⟫_ℝ -
            (aZ*v^2+cZ*v^3)| ≤ v^4/(12*b^3)
        rw [← reindex_add, reindex_smul, traceRight_add, traceRight_smul]
        exact hAD v (hZfloor v hv)
      have K : 4 * (v^4/(12*b^3)) = (8/(3*m^3))*v^4 := by
        dsimp only [b]
        field_simp
        ring
      rw [← K]
      unfold signedDivergence
      exact abs_le.mpr ⟨by nlinarith only [hacd.1, (abs_le.mp hw').1, (abs_le.mp hz').2,
        (abs_le.mp hu').2], by nlinarith only [hacd.2, (abs_le.mp hw').2, (abs_le.mp hz').1,
          (abs_le.mp hu').1]⟩
  have hray := signed_ray_bound r hm hh ht (hrt.symm ▸ hlo S) hexpand
  have hpin : t^2 ≤ 2 * divergence S P := quantum_pinsker S P (posDef_of_floor _ hm hfloor)
  have hC : 0 ≤ (4/m^2 + 4/(3*m)) * Real.sqrt h := by positivity
  have hmul := mul_le_mul_of_nonpos_left hpin (neg_nonpos.mpr hC)
  rw [hrt] at hray
  change -((8/m^2 + 8/(3*m)) * Real.sqrt h) * divergence S P ≤ signedDivergence S P
  calc
    _ = -((4/m^2 + 4/(3*m)) * Real.sqrt h) * (2 * divergence S P) := by ring
    _ ≤ signedDivergence S P := hmul.trans hray

/-- The square-root estimate from actual four-party quantum states and a floor on the
ACD reference marginal. -/
theorem four_party_sqrt_estimate (R P : MState (B × (A × D × C))) {m : ℝ}
    (hm : 0 < m) (hfloor : m • (1 : HermitianMat (A × D × C) ℂ) ≤ P.traceLeft.M)
    (hsmall : ‖(defect P.traceLeft).mat‖ ≤ 1) :
    let S := R.traceLeft
    let Q := P.traceLeft
    let F := divergence R P
    let Facd := divergence S Q
    let Fd := divergence S.traceLeft.traceRight Q.traceLeft.traceRight
    let Fad := divergence S.assoc'.traceRight Q.assoc'.traceRight
    let Fcd := divergence S.traceLeft Q.traceLeft
    let h := ‖(defect Q).mat‖
    (F - Facd) - (8/m^2 + 8/(3*m)) * Real.sqrt h * Facd ≤
      (2*F - Fad - Fcd) - (F - Fd) := by
  dsimp only
  have hh := tripartite_estimate R.traceLeft P.traceLeft hm hfloor hsmall
  unfold signedDivergence at hh
  linarith only [hh]

/-- Both normalized concentration bounds follow from the states, their true
marginals, the spectral floor and the decomposition deficit. -/
theorem four_party_concentration (R P : MState (B × (A × D × C))) {m δ : ℝ}
    (hP : P.M.mat.PosDef) (hm : 0 < m)
    (hfloor : m • (1 : HermitianMat (A × D × C) ℂ) ≤ P.traceLeft.M)
    (hsmall : ‖(defect P.traceLeft).mat‖ ≤ 1) :
    let S := R.traceLeft
    let Q := P.traceLeft
    let F := divergence R P
    let Facd := divergence S Q
    let Fd := divergence S.traceLeft.traceRight Q.traceLeft.traceRight
    let Fad := divergence S.assoc'.traceRight Q.assoc'.traceRight
    let Fcd := divergence S.traceLeft Q.traceLeft
    let N := 2*F - Fad - Fcd
    let G := F - Fd
    let h := ‖(defect Q).mat‖
    let k := (8/m^2 + 8/(3*m)) * Real.sqrt h
    0 < G → 0 < δ → N/G ≤ 1-δ →
      0 ≤ G/F ∧ G/F ≤ k/δ ∧ 0 ≤ (Facd-Fd)/Facd ∧ (Facd-Fd)/Facd ≤ k/δ := by
  dsimp only
  intro hg hδ hd
  obtain ⟨hfd, hD, hB⟩ := four_party_data_processing R P hP
  have hC : 0 ≤ (8/m^2 + 8/(3*m) : ℝ) := by positivity
  exact (QuantumInformationStructures.StrongEntropyDecomposition.concentration_bounds
    hfd hD hB hg hδ hC hd (four_party_sqrt_estimate R P hm hfloor hsmall)).2

end
end StrongEntropyStateBridge
