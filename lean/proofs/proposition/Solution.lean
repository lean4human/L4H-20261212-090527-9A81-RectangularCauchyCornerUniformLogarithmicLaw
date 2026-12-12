-- trureturing-ref: de60c52cff3a5c335e98709b13742b40b8e2c26f
import Target
import CornerTrace
import CornerKernel
import D5.S3.Analytic.Fourier.CauchyCornerRectangle

open MeasureTheory Set NullConeGravity
open D5.S3.Analytic.Fourier.CauchyCornerTrace
open D5.S3.Analytic.Fourier.CauchyCornerTail
open D5.S3.Analytic.Fourier.CauchyCornerRectangle
open scoped InnerProductSpace

private theorem CornerKernel.direct (a m : ℝ) (long : Option ℝ) :
    cauchyCornerKernel a m long true = fun x y => tailKernel a m (cauchyLongInterval long) (x, y) := by
  funext x y
  by_cases hx : x ∈ Ioo (0 : ℝ) m <;> by_cases hy : y ∈ cauchyLongInterval long <;>
    simp [cauchyCornerKernel, cauchyRectangleKernel, cauchyOnRectangle, tailKernel, denom, hx, hy]

private theorem CornerKernel.reverse (a m : ℝ) (long : Option ℝ) :
    cauchyCornerKernel a m long false =
      fun x y => (tailKernel a m (cauchyLongInterval long) ∘ Prod.swap) (x, y) := by
  funext x y
  by_cases hx : x ∈ cauchyLongInterval long <;> by_cases hy : y ∈ Ioo (0 : ℝ) m <;>
    simp [cauchyCornerKernel, cauchyRectangleKernel, cauchyOnRectangle, tailKernel, denom,
      hx, hy, add_comm]

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨Real.sqrt 2 + Real.sqrt Real.pi, by positivity, ?_⟩
  intro a m long shortOutput ha hm hlong
  have hsets : MeasurableSet (cauchyLongInterval long) ∧
      Ioo 0 m ⊆ cauchyLongInterval long ∧ cauchyLongInterval long ⊆ Ioi 0 := by
    cases long with
    | none => exact ⟨measurableSet_Ioi, fun _ h => h.1, Subset.rfl⟩
    | some b =>
      change m ≤ b at hlong
      exact ⟨measurableSet_Ioo, fun _ h => ⟨h.1, h.2.trans_le hlong⟩, fun _ h => h.1⟩
  obtain ⟨hJ, hs, hp⟩ := hsets
  obtain ⟨hK, hT, hlo, hhi⟩ :=
    cauchy_corner_rectangle_comparison a m _ ha hm hJ hs hp
  let K := tailKernel a m (cauchyLongInterval long)
  let T := integralKernelOp (volume : Measure ℝ) K hK
  obtain ⟨hTC, hnorm⟩ := CornerTrace.norm_formula T hT
  have hfrac : Real.sqrt (m / (a + m)) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((div_le_one (by positivity)).mpr (by linarith))
  have hbound : |cauchyFullTraceNorm T - 1 / 2 * Real.log (1 + 2 * m / a)| ≤
      Real.sqrt 2 + Real.sqrt Real.pi := by
    rw [hnorm, abs_le]
    constructor
    · have hπ := Real.sqrt_nonneg Real.pi
      linarith
    · exact hhi.trans (add_le_add_right (mul_le_of_le_one_right (Real.sqrt_nonneg Real.pi) hfrac) _)
  cases shortOutput with
  | true =>
    refine ⟨T, ?_, hTC, hbound⟩
    rw [CornerKernel.direct]
    exact CornerKernel.represents K hK
  | false =>
    obtain ⟨hK', hsums⟩ := CornerKernel.trace_sums_swap hK
    refine ⟨integralKernelOp (volume : Measure ℝ) (K ∘ Prod.swap) hK', ?_, ?_, ?_⟩
    · rw [CornerKernel.reverse]
      exact CornerKernel.represents _ hK'
    · unfold cauchyIsTraceClass at hTC ⊢
      rwa [hsums]
    · unfold cauchyFullTraceNorm at hbound ⊢
      rwa [hsums]
