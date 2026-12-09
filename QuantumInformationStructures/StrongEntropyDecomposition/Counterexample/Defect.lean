module

public import QuantumInformationStructures.StrongEntropyDecomposition.Counterexample.Entropy

@[expose] public section

set_option autoImplicit false

open Filter Set Matrix
open scoped Topology BigOperators Matrix.Norms.L2Operator

namespace QuantumInformationStructures.StrongEntropyDecomposition.Counterexample

noncomputable section

def liftAD (P : Mat AD) : Mat ACD :=
  fun i j => if i.2.2 = j.2.2 then P (i.1,i.2.1) (j.1,j.2.1) else 0

def liftCD (P : Mat CD) : Mat ACD :=
  fun i j => if i.2.1 = j.2.1 then P (i.1,i.2.2) (j.1,j.2.2) else 0

def liftD (P : Mat Bit) : Mat ACD :=
  fun i j => if i.2 = j.2 then P i.1 j.1 else 0

/-- The matrix-valued CMI expression on ACD, with the other factors embedded by identity. -/
def cmiMatrix (t : ℝ) : Mat ACD :=
  let S := partialB (sigma t)
  let SA := partialC S
  let SC := partialA S
  let SD := partialAD_A SA
  CFC.log S + liftD (CFC.log SD) - liftAD (CFC.log SA) - liftCD (CFC.log SC)

/-- The ordinary Hilbert-space operator norm of the matrix-valued CMI. -/
def defect (t : ℝ) : ℝ := ‖cmiMatrix t‖

def blockLog (p : Block) (t : ℝ) : Mat Bit := logSym p.a p.b (t*p.x)

def closedCMI (t : ℝ) : Mat ACD := Matrix.blockDiagonal fun (k : AC) =>
  blockLog (jointAC k) t - blockLog (marginal k.1) t - blockLog (marginal k.2) t

/-- The actual matrix-valued CMI has the indicated finite, noncommuting block formula. -/
theorem cmiMatrix_eq {t : ℝ} (ht : |t| ≤ 1/256) : cmiMatrix t = closedCMI t := by
  rw [cmiMatrix, partialB_sigma, partialC_refs, partialA_refs, partialAD_A_refs,
    log_refs jointAC (by norm_num) (fun k => joint_good ht k.1 k.2),
    log_refs marginal (by norm_num) (marginal_good ht), refD, cfcLog_diagonal]
  ext ⟨d,a,c⟩ ⟨d',a',c'⟩
  by_cases ha : a = a' <;> by_cases hc : c = c' <;> by_cases hd : d = d' <;>
    simp [closedCMI, Matrix.blockDiagonal_apply, liftD, liftAD, liftCD, ha, hc, hd,
      Complex.real_smul, blockLog]
  all_goals ring

/-- At zero coupling the block logarithm is diagonal. -/
theorem logSym_zero (a b : ℝ) :
    logSym a b 0 = Matrix.diagonal fun d : Bit => Complex.ofReal (![Real.log a, Real.log b] d) := by
  have he : Real.log a - logSlope a b * a + logSlope a b * b = Real.log b := by
    by_cases hab : a = b
    · subst b
      ring
    · have h := div_mul_cancel₀ (Real.log b - Real.log a) (sub_ne_zero.mpr (Ne.symm hab))
      change logSlope a b * (b-a) = Real.log b - Real.log a at h
      linarith only [h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [logSym, sym, Complex.real_smul]
  exact_mod_cast he

/-- Both diagonal slices of the reference at zero coupling factor as A and C. -/
theorem joint_factors (a c : Bit) :
    (joint a c).a = (marginal a).a * (marginal c).a ∧
    (joint a c).b = (marginal a).b * (marginal c).b := by
  fin_cases a <;> fin_cases c <;> norm_num [joint, marginal]

/-- The CMI matrix at zero coupling vanishes by the product structure in each D slice. -/
theorem closedCMI_zero : closedCMI 0 = 0 := by
  ext ⟨d,a,c⟩ ⟨e,a',c'⟩
  have h := joint_factors a c
  have ha0 (i : Bit) : (marginal i).a ≠ 0 := (marginal_good (t := 0) (by norm_num) i).1.ne'
  have hb0 (i : Bit) : (marginal i).b ≠ 0 := (marginal_good (t := 0) (by norm_num) i).2.1.ne'
  by_cases hac : (a,c) = (a',c')
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hac
    have hA := congrArg Real.log h.1
    have hB := congrArg Real.log h.2
    rw [Real.log_mul (ha0 _) (ha0 _)] at hA
    rw [Real.log_mul (hb0 _) (hb0 _)] at hB
    fin_cases d <;> fin_cases e <;>
      simp [closedCMI, Matrix.blockDiagonal_apply, blockLog, logSym_zero, jointAC, hA, hB]
  · simp [closedCMI, Matrix.blockDiagonal_apply, hac]

/-- The off-diagonal multiplier is continuous along the chosen block path. -/
theorem multiplier_cont {p : Block}
    (ha : 0 < p.a) (hb : 0 < p.b) (hab : p.a ≠ p.b) :
    ContinuousAt (fun t : ℝ => dividedLog p.a p.b ((t*p.x)^2)) 0 := by
  have hy : ContinuousAt (fun t : ℝ => (t*p.x)^2) 0 := by fun_prop
  exact (differentiableAt_dividedLog ha hb hab).continuousAt.comp_of_eq hy (by simp)

/-- The block logarithm is continuous through the uncoupled positive diagonal matrix. -/
theorem blockLog_cont {p : Block} (ha : 0 < p.a) (hb : 0 < p.b) (hab : p.a ≠ p.b) :
    ContinuousAt (blockLog p) 0 := by
  have hy : ContinuousAt (fun t : ℝ => (t*p.x)^2) 0 := by fun_prop
  have hA := (hasDerivAt_eigA hab).continuousAt.comp_of_eq hy (by simp)
  have hL := multiplier_cont ha hb hab
  have hlog : ContinuousAt (fun t : ℝ => Real.log (eigA p.a p.b ((t*p.x)^2))) 0 :=
    hA.log (by simpa using ha.ne')
  have hsym : Continuous (fun t : ℝ => sym p.a p.b (t*p.x)) := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [sym, Matrix.of_apply, Matrix.cons_val'] <;> fun_prop
  unfold blockLog logSym
  dsimp only
  exact ((hlog.sub (hL.mul hA)).smul continuousAt_const).add (hL.smul hsym.continuousAt)

/-- The explicit block formula is continuous at zero in the matrix topology. -/
theorem closedCMI_cont : ContinuousAt closedCMI 0 := by
  have hj (a c : Bit) : ContinuousAt (blockLog (joint a c)) 0 := by
    rcases joint_good (t := 0) (by norm_num) a c with ⟨ha,hb,hab,_⟩
    exact blockLog_cont ha hb hab
  have hm (a : Bit) : ContinuousAt (blockLog (marginal a)) 0 := by
    rcases marginal_good (t := 0) (by norm_num) a with ⟨ha,hb,hab,_⟩
    exact blockLog_cont ha hb hab
  apply continuousAt_pi.mpr
  rintro ⟨d,a,c⟩
  apply continuousAt_pi.mpr
  rintro ⟨e,a',c'⟩
  by_cases hac : (a,c) = (a',c')
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hac
    have hh := ((hj a c).sub (hm a)).sub (hm c)
    simp only [closedCMI, Matrix.blockDiagonal_apply, ite_true, jointAC]
    exact ((continuous_apply e).comp (continuous_apply d)).continuousAt.comp hh
  · simpa [closedCMI, Matrix.blockDiagonal_apply, hac] using
      (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℂ)) 0)

/-- A punctured right neighbourhood is contained in the positivity interval. -/
theorem eventually_small : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ |t| ≤ 1/256 := by
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/256)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))] with t ht hu
  have hp : 0 < t := ht
  exact ⟨hp, by simpa [abs_of_pos hp] using hu.le⟩

/-- The operator norm of the true CMI matrix tends to zero. -/
theorem defect_tendsto : Tendsto defect (𝓝[>] 0) (𝓝 0) := by
  have hh := closedCMI_cont.tendsto.norm.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rw [closedCMI_zero, norm_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_small] with t ht
  simp [defect, cmiMatrix_eq ht.2]

def firstBlock := joint (0 : Bit) (0 : Bit)
def firstMarginal := marginal (0 : Bit)

def cmiEntryFactor (t : ℝ) : ℝ :=
  dividedLog firstBlock.a firstBlock.b ((t*firstBlock.x)^2) * firstBlock.x -
    2 * (dividedLog firstMarginal.a firstMarginal.b ((t*firstMarginal.x)^2) * firstMarginal.x)

/-- The (0,1) entry of the AC=00 CMI block is t times its continuous factor. -/
theorem cmiEntry_eq (t : ℝ) :
    (closedCMI t (0,0,0) (1,0,0)).re = t * cmiEntryFactor t := by
  simp [closedCMI, Matrix.blockDiagonal_apply, jointAC, blockLog, cmiEntryFactor,
    firstBlock, firstMarginal]
  ring

/-- The entry factor is positive at zero by a strict scalar log comparison. -/
theorem cmiEntryFactor_pos : 0 < cmiEntryFactor 0 := by
  have hm₁ : Real.log (64/1024) = 2 * Real.log (1/4) := by
    rw [show (64/1024 : ℝ) = (1/4)^2 by norm_num, Real.log_pow]
    norm_num
  have hm₂ : Real.log (961/1024) = 2 * Real.log (31/32) := by
    rw [show (961/1024 : ℝ) = (31/32)^2 by norm_num, Real.log_pow]
    norm_num
  have hl : Real.log (64/1024) < Real.log (961/1024) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  simp only [cmiEntryFactor, firstBlock, firstMarginal, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0),
    dividedLog_zero, logSlope]
  change 0 < ((Real.log (64/1024) - Real.log (961/1024))/(64/1024 - 961/1024)) * (-705/1024)
    - 2 * (((Real.log (1/4) - Real.log (31/32))/(1/4 - 31/32)) * (-23/32))
  calc
    0 < (192/897 : ℝ) * (Real.log (961/1024) - Real.log (64/1024)) :=
      mul_pos (by norm_num) (sub_pos.mpr hl)
    _ = _ := by rw [hm₁, hm₂]; ring

/-- The CMI matrix is nonzero for all sufficiently small positive parameters. -/
theorem eventually_defect_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < defect t := by
  obtain ⟨hja,hjb,hjne,_⟩ := joint_good (t := 0) (by norm_num) 0 0
  obtain ⟨hma,hmb,hmne,_⟩ := marginal_good (t := 0) (by norm_num) 0
  have hc : ContinuousAt cmiEntryFactor 0 :=
    ((multiplier_cont hja hjb hjne).mul continuousAt_const).sub
      (continuousAt_const.mul ((multiplier_cont hma hmb hmne).mul continuousAt_const))
  filter_upwards [eventually_small,
    (hc.tendsto.eventually (eventually_gt_nhds cmiEntryFactor_pos)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))] with t ht hpos
  rw [defect, cmiMatrix_eq ht.2, norm_pos_iff]
  intro hz
  have hentry := cmiEntry_eq t
  rw [hz] at hentry
  exact (mul_pos ht.1 hpos).ne' (by simpa using hentry.symm)

/-- The defects approach zero through strictly positive values. -/
theorem defect_tendsto_right : Tendsto defect (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨defect_tendsto, eventually_defect_pos⟩

end

end QuantumInformationStructures.StrongEntropyDecomposition.Counterexample
