import Degree
import TableOne
import PanelPerturb
import AppliedPanel
import Article
import SeparationTheorem
import OnsetTransform
import TwoCoordinate

/- Audit the full dependency set of the named declarations through their
   compiled proof terms. The certificates in these modules are checked in Lean. -/

-- Article
#print axioms Gap.Article.zero_solves
#print axioms Gap.Article.directed
#print axioms Gap.Article.pivot
#print axioms Gap.Article.opposite_eight
#print axioms Gap.Article.onset_and_branch

-- Gap
#print axioms Gap.directed_edge
#print axioms Gap.row_remainder
#print axioms Gap.signed_inequality
#print axioms Gap.signed_exclusion
#print axioms Gap.positive_part
#print axioms Gap.Solution.signed
#print axioms Gap.Solution.positive
#print axioms Gap.Solution.signed_from_rows

-- SeparationData
#print axioms Gap.Separation.mixed

-- SeparationBridge
#print axioms Gap.Separation.q_endpoint
#print axioms Gap.Separation.mixed_real

-- Pivot
#print axioms Gap.Pivot.maximum
#print axioms Gap.Pivot.component
#print axioms Gap.Pivot.left_bound
#print axioms Gap.Pivot.deficit_bound
#print axioms Gap.Pivot.pairing
#print axioms Gap.Pivot.estimate
#print axioms Gap.pivot_exclusion

-- WindowData
#print axioms Gap.Window.checked
#print axioms Gap.Window.vector_checks
#print axioms Gap.Window.endpoint

-- Window
#print axioms Gap.Window.combine
#print axioms Gap.Window.closed_window

-- Cofactor
#print axioms Gap.Cofactor.nonsingular
#print axioms Gap.Cofactor.positive
#print axioms Gap.Cofactor.certificate
#print axioms Gap.single_coordinate

-- PivotBox
#print axioms Gap.Pivot.magnitude_row
#print axioms Gap.Pivot.box_transfer
#print axioms Gap.pivot_box

-- Below
#print axioms Gap.Window.exclude

-- PivotBranch
#print axioms Gap.Pivot.common_phase
#print axioms Gap.Pivot.rotate_real
#print axioms Gap.Pivot.tail_error
#print axioms Gap.Pivot.sqrt_remainder
#print axioms Gap.Pivot.amplitude_bounds

-- LocalState
#print axioms Gap.Local.real_lift
#print axioms Gap.Local.base_only
#print axioms Gap.Local.normalize

-- OnsetChord
#print axioms Onset.Branch.G_zero_iff
#print axioms Onset.Branch.J_action
#print axioms Onset.Branch.chord_action
#print axioms Onset.Branch.continuous_J

-- LocalLimit
#print axioms Gap.Local.inv_act
#print axioms Gap.Local.cont_secant
#print axioms Gap.Local.localize
#print axioms Gap.Local.secant_eq

-- OnsetElim
#print axioms Onset.checkDet_ok

-- OnsetInterp
#print axioms Onset.checked_poly

-- OnsetData
#print axioms Onset.ordinary_identity

-- OnsetSigns
#print axioms Onset.one_change
#print axioms Onset.one_change_root

-- OnsetMatrix
#print axioms Onset.determinant_formula

-- BranchRemainderCore
#print axioms Onset.Branch.continuous_K
#print axioms Onset.Branch.row_expansion
#print axioms Onset.Branch.left_null

-- OnsetIntervals
#print axioms Onset.Branch.Holds.mul
#print axioms Onset.Branch.total_ok

-- OnsetBranchData
#print axioms Onset.Branch.right_faces
#print axioms Onset.Branch.left_faces
#print axioms Onset.Branch.signs
#print axioms Onset.Branch.slope_bounds
#print axioms Onset.Branch.cubic_bounds

-- OnsetSolver
#print axioms Onset.Branch.weighted_error
#print axioms Onset.Branch.normalized

-- OnsetBounds
#print axioms Onset.Branch.M_ok
#print axioms Onset.Branch.slope_ok
#print axioms Onset.Branch.cubic_ok

-- BranchRemainder
#print axioms Onset.Branch.remainder

-- OnsetBranch
#print axioms Onset.Branch.null_vectors
#print axioms Onset.Branch.coefficient_bounds
#print axioms Onset.Branch.branch_data

-- OnsetLocal
#print axioms Onset.Branch.base_zero
#print axioms Onset.Branch.kernel_unique
#print axioms Onset.Branch.normalized_unique
#print axioms Onset.Branch.base_det
#print axioms Onset.Branch.local_unique

-- LocalEstimate
#print axioms Gap.Local.uniform_error
#print axioms Gap.Local.amplitude
#print axioms Gap.Local.branch_estimate

-- SpinData
#print axioms Gap.SpinBounds.checks
#print axioms Gap.SpinBounds.all_valid
#print axioms Gap.SpinBounds.lower

-- TailRoot
#print axioms Gap.Tail.line_control
#print axioms Gap.Tail.upper_bound
#print axioms Gap.Tail.root

-- Onset
#print axioms Onset.bracket
#print axioms Onset.eight_onset
#print axioms Onset.eight_unique

-- Eight
#print axioms Gap.below
#print axioms Gap.above_path
#print axioms Gap.unique_bracket

-- PivotSpinBase
#print axioms Gap.Spin.fixed_family
#print axioms Gap.Spin.normalize_dist
#print axioms Gap.Spin.entry_dist

-- PivotSpin
#print axioms Gap.Spin.Problem.contract
#print axioms Gap.Spin.Problem.recover
#print axioms Gap.continuous_tail

-- FiniteOnset
#print axioms Gap.tail_solution
#print axioms Gap.finite_onset

-- LocalBranch
#print axioms Gap.Local.orbit
#print axioms Gap.Local.local_branch

-- Enclosure
#print axioms Gap.Bounds.tighten
#print axioms Gap.Bounds.ordinary_valid
#print axioms Gap.Bounds.two_step
#print axioms Gap.Bounds.refined_valid
#print axioms Gap.Bounds.after_steps
#print axioms Gap.Bounds.exclude

-- Dominance
#print axioms Gap.Dominance.lower
#print axioms Gap.Dominance.positive
#print axioms Gap.Dominance.transfer
#print axioms Gap.Dominance.energy_lower
#print axioms Gap.Dominance.energy_positive
#print axioms Gap.Dominance.exclude

-- Separation
#print axioms Gap.Separation.signed_obstruction
#print axioms Gap.Separation.clipped_obstruction
#print axioms Gap.Separation.two_step_obstruction

-- SeparationSupport
#print axioms Gap.Separation.tangent_lower
#print axioms Gap.Separation.tangent_endpoints

-- SeparationExample
#print axioms Gap.Separation.q_bound
#print axioms Gap.Separation.v_bound
#print axioms Gap.Separation.three_obstructions

-- SeparationForm
#print axioms Gap.Separation.gram_pos
#print axioms Gap.Separation.endpoint_pos

-- SeparationEnclosure
#print axioms Gap.Separation.advance
#print axioms Gap.Separation.enclosure

-- SeparationTables
#print axioms Gap.Separation.Piece1.checked
#print axioms Gap.Separation.Piece1.rowsL
#print axioms Gap.Separation.Piece1.rowsR
#print axioms Gap.Separation.Piece2.checked
#print axioms Gap.Separation.Piece2.rowsL
#print axioms Gap.Separation.Piece2.rowsR
#print axioms Gap.Separation.Piece3.checked
#print axioms Gap.Separation.Piece3.rowsL
#print axioms Gap.Separation.Piece3.rowsR
#print axioms Gap.Separation.Piece4.checked
#print axioms Gap.Separation.Piece4.rowsL
#print axioms Gap.Separation.Piece4.rowsR
#print axioms Gap.Separation.Piece5.checked
#print axioms Gap.Separation.Piece5.rowsL
#print axioms Gap.Separation.Piece5.rowsR

-- Strict
#print axioms Gap.strong_potential
#print axioms Gap.strong_row
#print axioms Gap.pair_row
#print axioms Gap.strict_residual
#print axioms Gap.semidefinite_exclusion

-- SeparationTheorem
#print axioms Gap.Separation.interval_success
#print axioms Gap.Separation.residual_success
#print axioms Gap.Separation.separation
#print axioms Gap.Separation.complex_exclusion

-- OnsetTransformData
#print axioms Onset.transformed_identity

-- OnsetTransform
#print axioms Onset.transformed_formula
#print axioms Onset.transformed_signs
#print axioms Onset.transformed_decreasing

-- TwoCoordinate
#print axioms Gap.Example.misses_columns
#print axioms Gap.Example.misses_basic
#print axioms Gap.Example.residual_margin
#print axioms Gap.Example.excludes

-- DegreeIntegral
#print axioms Gap.Degree.det_eq_divergence
#print axioms Gap.Degree.integral_eq
#print axioms Gap.Degree.outward_zero

-- Degree
#print axioms Gap.Degree.system_jac
#print axioms Gap.Degree.outward_system
#print axioms Gap.Degree.opposite_sign

-- CutoffModel
#print axioms Gap.Cutoff.determinant_formula

-- CutoffSchur
#print axioms Gap.Cutoff.control
#print axioms Gap.Cutoff.close_kernel
#print axioms Gap.Cutoff.crossing
#print axioms Gap.Cutoff.from_endpoints

-- CutoffTable
#print axioms Gap.Cutoff.global_ok
#print axioms Gap.Cutoff.box_ok
#print axioms Gap.Cutoff.certified
#print axioms Gap.Cutoff.bracket4C2
#print axioms Gap.Cutoff.bracket8C6
#print axioms Gap.Cutoff.bracket16C2
#print axioms Gap.Cutoff.bracket16C6
#print axioms Gap.Cutoff.bracket32C2
#print axioms Gap.Cutoff.bracket32C6

-- GridData
#print axioms Gap.Grid.box_real
#print axioms Gap.Grid.shared_cast

-- GridChecks
#print axioms Gap.Grid.early
#print axioms Gap.Grid.late
#print axioms Gap.Grid.mixEarly
#print axioms Gap.Grid.mixLate
#print axioms Gap.Grid.zero
#print axioms Gap.Grid.pair
#print axioms Gap.Grid.low_zero
#print axioms Gap.Grid.upper_columns
#print axioms Gap.Grid.high_pair

-- GridNumbers
#print axioms Gap.Grid.Row16C2.row
#print axioms Gap.Grid.Row16C6.row
#print axioms Gap.Grid.Row32C2.row
#print axioms Gap.Grid.Row32C6.row
#print axioms Gap.Grid.Row4C2.row
#print axioms Gap.Grid.Row8C6.row

-- TableOne
#print axioms Gap.Grid.onset4C2
#print axioms Gap.Grid.onset8C6
#print axioms Gap.Grid.onset16C2
#print axioms Gap.Grid.onset16C6
#print axioms Gap.Grid.onset32C2
#print axioms Gap.Grid.onset32C6

-- AppliedBall
#print axioms Gap.Applied.fixed
#print axioms Gap.Applied.on_ball
#print axioms Gap.Applied.onto
#print axioms Gap.Applied.local_root

-- AppliedSigned
#print axioms Gap.Applied.form_congruence
#print axioms Gap.Applied.signed_panel

-- PanelMeaning
#print axioms Gap.Panel.normal_margin
#print axioms Gap.Panel.signed_rows
#print axioms Gap.Panel.Root.bracket
#print axioms Gap.Panel.Root.budget
#print axioms Gap.Panel.Root.root_rows

-- PanelSetA
#print axioms Gap.Panel.group0_checked
#print axioms Gap.Panel.group1_checked
#print axioms Gap.Panel.group2_checked
#print axioms Gap.Panel.group3_checked
#print axioms Gap.Panel.group4_checked

-- PanelSetB
#print axioms Gap.Panel.group5_checked
#print axioms Gap.Panel.group6_checked
#print axioms Gap.Panel.group7_checked

-- PanelSetC
#print axioms Gap.Panel.group8_checked
#print axioms Gap.Panel.group9_checked
#print axioms Gap.Panel.group10_checked

-- PanelSetD
#print axioms Gap.Panel.group11_checked

-- PanelSetE
#print axioms Gap.Panel.group12_checked

-- PanelSetF
#print axioms Gap.Panel.group13_checked

-- PanelSetG
#print axioms Gap.Panel.group14_checked

-- PanelData
#print axioms Gap.Panel.checked
#print axioms Gap.Panel.coverage
#print axioms Gap.Panel.complete
#print axioms Gap.Panel.archive
#print axioms Gap.Panel.figure
#print axioms Gap.Panel.sensitivity
#print axioms Gap.Panel.by_cutoff
#print axioms Gap.Panel.changed

-- PanelCorollary
#print axioms Gap.Panel.perturbed_normal
#print axioms Gap.Panel.zero_of_products
#print axioms Gap.Panel.clipped_of_products
#print axioms Gap.Panel.equation_iff
#print axioms Gap.Panel.nonzero_of_bounds

-- PanelPerturb
#print axioms Gap.Panel.margin_stable
#print axioms Gap.Panel.impact_eq_loss
#print axioms Gap.Panel.impact_bound
#print axioms Gap.Panel.robust_of_products
#print axioms Gap.Panel.packed_error

-- AppliedVariation
#print axioms Gap.Applied.scalar
#print axioms Gap.Applied.variation
#print axioms Gap.Applied.step_lip

-- AppliedPanel
#print axioms Gap.Panel.by_case
#print axioms Gap.Panel.classified
#print axioms Gap.Panel.full_ball
#print axioms Gap.Panel.nonzero_of_center
