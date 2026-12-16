module

import Strauss.Ten
import Mathlib.Tactic.NormNum

open Strauss.Ten

#check s_eq_sCrit
#print axioms Strauss.Ten.s_eq_sCrit
#check one_div_rho0
#print axioms Strauss.Ten.one_div_rho0
#check spatialIndices
#print axioms Strauss.Ten.spatialIndices
#check s_bounds
#print axioms Strauss.Ten.s_bounds
#check s_margin
#print axioms Strauss.Ten.s_margin
#check waveIndices
#print axioms Strauss.Ten.waveIndices
#check tenIndices
#print axioms Strauss.Ten.tenIndices

example :
    s 2 (by norm_num) (by norm_num) = 13 / 6 ∧
    rho0 2 (by norm_num) (by norm_num) = 20 / 7 ∧
    rho1 2 (by norm_num) (by norm_num) = 20 / 3 := by
  norm_num [s, rho0, rho1]

example :
    s 3 (by norm_num) (by norm_num) = 19 / 6 ∧
    rho0 3 (by norm_num) (by norm_num) = 30 / 11 ∧
    rho1 3 (by norm_num) (by norm_num) = 15 := by
  norm_num [s, rho0, rho1]

example : s (19 / 7) (by norm_num) (by norm_num) = 3 := by
  norm_num [s]

-- Strauss.Free.Wave
#check Strauss.Free.xi
#print axioms Strauss.Free.xi
#check Strauss.Free.norm_xi
#print axioms Strauss.Free.norm_xi
#check Strauss.Free.fourier_normalization
#print axioms Strauss.Free.fourier_normalization
#check Strauss.Free.cosine
#print axioms Strauss.Free.cosine
#check Strauss.Free.sine
#print axioms Strauss.Free.sine
#check Strauss.Free.sine_zero_frequency
#print axioms Strauss.Free.sine_zero_frequency
#check Strauss.Free.sine_eq_div
#print axioms Strauss.Free.sine_eq_div
#check Strauss.Free.abs_sine_le
#print axioms Strauss.Free.abs_sine_le
#check Strauss.Free.L2
#print axioms Strauss.Free.L2
#check Strauss.Free.symbol_memLp
#print axioms Strauss.Free.symbol_memLp
#check Strauss.Free.applySymbol
#print axioms Strauss.Free.applySymbol
#check Strauss.Free.norm_applySymbol_sub_le
#print axioms Strauss.Free.norm_applySymbol_sub_le
#check Strauss.Free.continuous_cosine
#print axioms Strauss.Free.continuous_cosine
#check Strauss.Free.continuous_sine
#print axioms Strauss.Free.continuous_sine
#check Strauss.Free.wave
#print axioms Strauss.Free.wave
#check Strauss.Free.fourier_wave
#print axioms Strauss.Free.fourier_wave
#check Strauss.Free.fourier_wave_schwartz
#print axioms Strauss.Free.fourier_wave_schwartz
#check Strauss.Free.norm_wave_sub_le
#print axioms Strauss.Free.norm_wave_sub_le
#check Strauss.Free.tendsto_wave
#print axioms Strauss.Free.tendsto_wave
#check Strauss.Free.zero_outside_of_tendsto
#print axioms Strauss.Free.zero_outside_of_tendsto
#check Strauss.Free.zero_outside_limit
#print axioms Strauss.Free.zero_outside_limit

-- Strauss.Free.Symbols
#check Strauss.Free.hasSum_cosine
#print axioms Strauss.Free.hasSum_cosine
#check Strauss.Free.hasSum_sine
#print axioms Strauss.Free.hasSum_sine
#check Strauss.Free.sinc_eq_deriv_cosSqrt
#print axioms Strauss.Free.sinc_eq_deriv_cosSqrt
#check Strauss.Free.contDiff_phase_sq
#print axioms Strauss.Free.contDiff_phase_sq
#check Strauss.Free.contDiff_cosine
#print axioms Strauss.Free.contDiff_cosine
#check Strauss.Free.contDiff_sine
#print axioms Strauss.Free.contDiff_sine
#check Strauss.Free.hasDerivAt_sine
#print axioms Strauss.Free.hasDerivAt_sine
#check Strauss.Free.hasDerivAt_cosine
#print axioms Strauss.Free.hasDerivAt_cosine
#check Strauss.Free.hasDerivAt_cosine_velocity
#print axioms Strauss.Free.hasDerivAt_cosine_velocity
#check Strauss.Free.initial_multipliers
#print axioms Strauss.Free.initial_multipliers

-- Strauss.Free.Growth
#check Strauss.Free.growth_xi
#print axioms Strauss.Free.growth_xi
#check Strauss.Free.growth_multipliers
#print axioms Strauss.Free.growth_multipliers
#check Strauss.Free.growth_on_time_interval
#print axioms Strauss.Free.growth_on_time_interval
#check Strauss.Free.growth_at_time
#print axioms Strauss.Free.growth_at_time

-- Strauss.Free.Schwartz
#check Strauss.Free.profile
#print axioms Strauss.Free.profile
#check Strauss.Free.profile_apply
#print axioms Strauss.Free.profile_apply
#check Strauss.Free.smoothWave
#print axioms Strauss.Free.smoothWave
#check Strauss.Free.fourier_smoothWave
#print axioms Strauss.Free.fourier_smoothWave
#check Strauss.Free.smoothWave_toLp
#print axioms Strauss.Free.smoothWave_toLp
#check Strauss.Free.smoothWave_zero
#print axioms Strauss.Free.smoothWave_zero
#check Strauss.Free.fourier_conjugate
#print axioms Strauss.Free.fourier_conjugate
#check Strauss.Free.complexify
#print axioms Strauss.Free.complexify
#check Strauss.Free.complexify_apply
#print axioms Strauss.Free.complexify_apply
#check Strauss.Free.conjugate_fourier_complexify
#print axioms Strauss.Free.conjugate_fourier_complexify
#check Strauss.Free.smoothWave_real
#print axioms Strauss.Free.smoothWave_real
#check Strauss.Free.realWave
#print axioms Strauss.Free.realWave
#check Strauss.Free.complexify_realWave
#print axioms Strauss.Free.complexify_realWave
#check Strauss.Free.fourier_realWave
#print axioms Strauss.Free.fourier_realWave
#check Strauss.Free.realWave_toLp
#print axioms Strauss.Free.realWave_toLp
#check Strauss.Free.realWave_zero
#print axioms Strauss.Free.realWave_zero

-- Strauss.Free.Profile
#check Strauss.Free.fourier_laplacian
#print axioms Strauss.Free.fourier_laplacian
#check Strauss.Free.hasDerivAt_profile
#print axioms Strauss.Free.hasDerivAt_profile
#check Strauss.Free.profile_bound
#print axioms Strauss.Free.profile_bound
#check Strauss.Free.smoothWave_hasFDerivAt
#print axioms Strauss.Free.smoothWave_hasFDerivAt

-- Strauss.Free.Joint
#check Strauss.Free.fourier_line
#print axioms Strauss.Free.fourier_line
#check Strauss.Free.profile_direction
#print axioms Strauss.Free.profile_direction
#check Strauss.Free.fderiv_smoothWave
#print axioms Strauss.Free.fderiv_smoothWave
#check Strauss.Free.contDiff_smoothWave
#print axioms Strauss.Free.contDiff_smoothWave
#check Strauss.Free.hasDerivAt_smoothWave
#print axioms Strauss.Free.hasDerivAt_smoothWave
#check Strauss.Free.laplacian_smoothWave
#print axioms Strauss.Free.laplacian_smoothWave

-- Strauss.Free.Cauchy
#check Strauss.Free.complexify_laplacian
#print axioms Strauss.Free.complexify_laplacian
#check Strauss.Free.contDiff_realWave
#print axioms Strauss.Free.contDiff_realWave
#check Strauss.Free.hasDerivAt_realWave
#print axioms Strauss.Free.hasDerivAt_realWave
#check Strauss.Free.laplacian_realWave
#print axioms Strauss.Free.laplacian_realWave
#check Strauss.Free.hasDerivAt_velocity
#print axioms Strauss.Free.hasDerivAt_velocity
#check Strauss.Free.wave_equation
#print axioms Strauss.Free.wave_equation
#check Strauss.Free.initial_data
#print axioms Strauss.Free.initial_data
#check Strauss.Free.smooth_compact_cauchy
#print axioms Strauss.Free.smooth_compact_cauchy

-- Strauss.Free.Spatial
#check Strauss.Free.complexify_line
#print axioms Strauss.Free.complexify_line
#check Strauss.Free.complexify_injective
#print axioms Strauss.Free.complexify_injective
#check Strauss.Free.fourier_inj
#print axioms Strauss.Free.fourier_inj
#check Strauss.Free.line_realWave
#print axioms Strauss.Free.line_realWave
#check Strauss.Free.line_laplacian
#print axioms Strauss.Free.line_laplacian
#check Strauss.Free.coord
#print axioms Strauss.Free.coord
#check Strauss.Free.coord_apply
#print axioms Strauss.Free.coord_apply
#check Strauss.Free.laplacian_coords
#print axioms Strauss.Free.laplacian_coords
#check Strauss.Free.coord_realWave
#print axioms Strauss.Free.coord_realWave
#check Strauss.Free.hasDerivAt_coord
#print axioms Strauss.Free.hasDerivAt_coord

-- Strauss.Free.Density
#check Strauss.Free.density
#print axioms Strauss.Free.density
#check Strauss.Free.flux
#print axioms Strauss.Free.flux
#check Strauss.Free.fluxDiv
#print axioms Strauss.Free.fluxDiv
#check Strauss.Free.energy
#print axioms Strauss.Free.energy
#check Strauss.Free.density_nonneg
#print axioms Strauss.Free.density_nonneg
#check Strauss.Free.density_velocity_le
#print axioms Strauss.Free.density_velocity_le
#check Strauss.Free.contDiff_flux
#print axioms Strauss.Free.contDiff_flux
#check Strauss.Free.contDiff_energy
#print axioms Strauss.Free.contDiff_energy
#check Strauss.Free.fluxDiv_eq
#print axioms Strauss.Free.fluxDiv_eq
#check Strauss.Free.hasDerivAt_energy
#print axioms Strauss.Free.hasDerivAt_energy
#check Strauss.Free.fderiv_energy_time
#print axioms Strauss.Free.fderiv_energy_time

-- Strauss.Free.Boundary
#check Strauss.Free.radial
#print axioms Strauss.Free.radial
#check Strauss.Free.radial_eq_sum
#print axioms Strauss.Free.radial_eq_sum
#check Strauss.Free.radial_sq_le
#print axioms Strauss.Free.radial_sq_le
#check Strauss.Free.boundary
#print axioms Strauss.Free.boundary
#check Strauss.Free.boundary_square
#print axioms Strauss.Free.boundary_square
#check Strauss.Free.boundary_nonneg
#print axioms Strauss.Free.boundary_nonneg
#check Strauss.Free.gauss
#print axioms Strauss.Free.gauss
#check Strauss.Free.continuous_density
#print axioms Strauss.Free.continuous_density
#check Strauss.Free.sphereIntegral_boundary
#print axioms Strauss.Free.sphereIntegral_boundary
#check Strauss.Free.hasDerivAt_interior
#print axioms Strauss.Free.hasDerivAt_interior

-- Strauss.Free.FluxInfinity
#check Strauss.Free.integrable_product
#print axioms Strauss.Free.integrable_product
#check Strauss.Free.integrable_square
#print axioms Strauss.Free.integrable_square
#check Strauss.Free.integrable_density
#print axioms Strauss.Free.integrable_density
#check Strauss.Free.integrable_flux_deriv
#print axioms Strauss.Free.integrable_flux_deriv
#check Strauss.Free.integrable_fluxDiv
#print axioms Strauss.Free.integrable_fluxDiv
#check Strauss.Free.integral_flux_deriv
#print axioms Strauss.Free.integral_flux_deriv
#check Strauss.Free.integral_fluxDiv
#print axioms Strauss.Free.integral_fluxDiv
#check Strauss.Free.tendsto_outer_flux
#print axioms Strauss.Free.tendsto_outer_flux

-- Strauss.Free.Slab
#check Strauss.Free.wave_zero_data
#print axioms Strauss.Free.wave_zero_data
#check Strauss.Free.norm_wave_le
#print axioms Strauss.Free.norm_wave_le
#check Strauss.Free.integral_realWave_sq
#print axioms Strauss.Free.integral_realWave_sq
#check Strauss.Free.memLp_realWave_slab
#print axioms Strauss.Free.memLp_realWave_slab
#check Strauss.Free.integrable_fluxDiv_slab
#print axioms Strauss.Free.integrable_fluxDiv_slab
#check Strauss.Free.continuous_fluxDiv_time
#print axioms Strauss.Free.continuous_fluxDiv_time
#check Strauss.Free.total_energy
#print axioms Strauss.Free.total_energy

-- Strauss.Free.Exterior
#check Strauss.Free.exterior
#print axioms Strauss.Free.exterior
#check Strauss.Free.integral_exterior_eq
#print axioms Strauss.Free.integral_exterior_eq
#check Strauss.Free.exterior_eq
#print axioms Strauss.Free.exterior_eq
#check Strauss.Free.exterior_divergence
#print axioms Strauss.Free.exterior_divergence
#check Strauss.Free.hasDerivWithinAt_exterior_raw
#print axioms Strauss.Free.hasDerivWithinAt_exterior_raw
#check Strauss.Free.hasDerivWithinAt_exterior
#print axioms Strauss.Free.hasDerivWithinAt_exterior
#check Strauss.Free.exterior_nonneg
#print axioms Strauss.Free.exterior_nonneg
#check Strauss.Free.exterior_antitone
#print axioms Strauss.Free.exterior_antitone
#check Strauss.Free.exterior_balance
#print axioms Strauss.Free.exterior_balance

-- Strauss.Free.Propagation
#check Strauss.Free.coord_zero_outside
#print axioms Strauss.Free.coord_zero_outside
#check Strauss.Free.exterior_initial
#print axioms Strauss.Free.exterior_initial
#check Strauss.Free.exterior_zero
#print axioms Strauss.Free.exterior_zero
#check Strauss.Free.velocity_zero_outside
#print axioms Strauss.Free.velocity_zero_outside
#check Strauss.Free.realWave_zero_outside
#print axioms Strauss.Free.realWave_zero_outside
#check Strauss.Free.tsupport_realWave
#print axioms Strauss.Free.tsupport_realWave

-- Strauss.Free.Mollify
#check Strauss.Free.RealL2
#print axioms Strauss.Free.RealL2
#check Strauss.Free.mollifierScale
#print axioms Strauss.Free.mollifierScale
#check Strauss.Free.mollifierScale_pos
#print axioms Strauss.Free.mollifierScale_pos
#check Strauss.Free.tendsto_mollifierScale
#print axioms Strauss.Free.tendsto_mollifierScale
#check Strauss.Free.mollifier_radius
#print axioms Strauss.Free.mollifier_radius
#check Strauss.Free.smoothData
#print axioms Strauss.Free.smoothData
#check Strauss.Free.contDiff_smoothData
#print axioms Strauss.Free.contDiff_smoothData
#check Strauss.Free.support_smoothData
#print axioms Strauss.Free.support_smoothData
#check Strauss.Free.compactData
#print axioms Strauss.Free.compactData
#check Strauss.Free.compactData_zero
#print axioms Strauss.Free.compactData_zero
#check Strauss.Free.compactData_toLp
#print axioms Strauss.Free.compactData_toLp
#check Strauss.Free.tendsto_compactData
#print axioms Strauss.Free.tendsto_compactData

-- Strauss.Free.EnergyData
#check Strauss.Free.embed
#print axioms Strauss.Free.embed
#check Strauss.Free.projectReal
#print axioms Strauss.Free.projectReal
#check Strauss.Free.realEvolution
#print axioms Strauss.Free.realEvolution
#check Strauss.Free.project_embed
#print axioms Strauss.Free.project_embed
#check Strauss.Free.embed_toLp
#print axioms Strauss.Free.embed_toLp
#check Strauss.Free.embed_realWave_toLp
#print axioms Strauss.Free.embed_realWave_toLp
#check Strauss.Free.realEvolution_schwartz
#print axioms Strauss.Free.realEvolution_schwartz
#check Strauss.Free.embed_realEvolution
#print axioms Strauss.Free.embed_realEvolution
#check Strauss.Free.fourier_realEvolution
#print axioms Strauss.Free.fourier_realEvolution
#check Strauss.Free.wave_zero_outside
#print axioms Strauss.Free.wave_zero_outside
#check Strauss.Free.realEvolution_zero_outside
#print axioms Strauss.Free.realEvolution_zero_outside

-- Strauss.Free.Uniform
#check Strauss.Free.uniform_cosine
#print axioms Strauss.Free.uniform_cosine
#check Strauss.Free.uniform_sine
#print axioms Strauss.Free.uniform_sine

-- Strauss.Free.Formula
#check Strauss.Free.angularFourier
#print axioms Strauss.Free.angularFourier
#check Strauss.Free.angularFourier_xi
#print axioms Strauss.Free.angularFourier_xi
#check Strauss.Free.xi_surjective
#print axioms Strauss.Free.xi_surjective
#check Strauss.Free.sine_angular
#print axioms Strauss.Free.sine_angular
#check Strauss.Free.freeFourier
#print axioms Strauss.Free.freeFourier
#check Strauss.Free.freeCone
#print axioms Strauss.Free.freeCone
#check Strauss.Free.norm_embed
#print axioms Strauss.Free.norm_embed
#check Strauss.Free.norm_realEvolution_sub_le
#print axioms Strauss.Free.norm_realEvolution_sub_le
#check Strauss.Free.tendstoUniformlyOn_realEvolution
#print axioms Strauss.Free.tendstoUniformlyOn_realEvolution

-- Strauss.Free.Weight
#check Strauss.Free.weight
#print axioms Strauss.Free.weight
#check Strauss.Free.weight_space
#print axioms Strauss.Free.weight_space
#check Strauss.Free.weight_pos
#print axioms Strauss.Free.weight_pos
#check Strauss.Free.weight_even
#print axioms Strauss.Free.weight_even
#check Strauss.Free.continuous_weight
#print axioms Strauss.Free.continuous_weight
#check Strauss.Free.weight_zero
#print axioms Strauss.Free.weight_zero
#check Strauss.Free.weight_add
#print axioms Strauss.Free.weight_add
#check Strauss.Free.weight_neg
#print axioms Strauss.Free.weight_neg
#check Strauss.Free.weight_mono
#print axioms Strauss.Free.weight_mono
#check Strauss.Free.one_le_weight
#print axioms Strauss.Free.one_le_weight
#check Strauss.Free.norm_xi_le_weight_one
#print axioms Strauss.Free.norm_xi_le_weight_one
#check Strauss.Free.weight_comparison
#print axioms Strauss.Free.weight_comparison
#check Strauss.Free.MemHs
#print axioms Strauss.Free.MemHs
#check Strauss.Free.memHs_iff
#print axioms Strauss.Free.memHs_iff
#check Strauss.Free.memHs_schwartz
#print axioms Strauss.Free.memHs_schwartz
#check Strauss.Free.freeConeEnergy
#print axioms Strauss.Free.freeConeEnergy

-- Strauss.Free.Cutoff
#check Strauss.Free.scalarCut
#print axioms Strauss.Free.scalarCut
#check Strauss.Free.chi
#print axioms Strauss.Free.chi
#check Strauss.Free.chi_radial
#print axioms Strauss.Free.chi_radial
#check Strauss.Free.chi_one
#print axioms Strauss.Free.chi_one
#check Strauss.Free.chi_zero
#print axioms Strauss.Free.chi_zero
#check Strauss.Free.contDiff_chi
#print axioms Strauss.Free.contDiff_chi
#check Strauss.Free.compact_chi
#print axioms Strauss.Free.compact_chi
#check Strauss.Free.piece
#print axioms Strauss.Free.piece
#check Strauss.Free.piece_zero
#print axioms Strauss.Free.piece_zero
#check Strauss.Free.chi_dilate
#print axioms Strauss.Free.chi_dilate
#check Strauss.Free.piece_succ
#print axioms Strauss.Free.piece_succ
#check Strauss.Free.piece_even
#print axioms Strauss.Free.piece_even
#check Strauss.Free.contDiff_piece
#print axioms Strauss.Free.contDiff_piece
#check Strauss.Free.sum_piece
#print axioms Strauss.Free.sum_piece
#check Strauss.Free.hasSum_piece
#print axioms Strauss.Free.hasSum_piece
#check Strauss.Free.abs_piece_le_one
#print axioms Strauss.Free.abs_piece_le_one
#check Strauss.Free.piece_zero_high
#print axioms Strauss.Free.piece_zero_high
#check Strauss.Free.piece_zero_low
#print axioms Strauss.Free.piece_zero_low
#check Strauss.Free.piece_separated
#print axioms Strauss.Free.piece_separated
#check Strauss.Free.continuous_norm_xi
#print axioms Strauss.Free.continuous_norm_xi
#check Strauss.Free.tsupport_piece_high
#print axioms Strauss.Free.tsupport_piece_high
#check Strauss.Free.tsupport_piece_succ
#print axioms Strauss.Free.tsupport_piece_succ
#check Strauss.Free.compact_piece
#print axioms Strauss.Free.compact_piece
#check Strauss.Free.piece_overlap
#print axioms Strauss.Free.piece_overlap
#check Strauss.Free.sum_piece_sq_le
#print axioms Strauss.Free.sum_piece_sq_le
#check Strauss.Free.piece_vanish
#print axioms Strauss.Free.piece_vanish
#check Strauss.Free.sum_piece_eq_one
#print axioms Strauss.Free.sum_piece_eq_one
#check Strauss.Free.one_le_mul_sum_piece_sq
#print axioms Strauss.Free.one_le_mul_sum_piece_sq

-- Strauss.Ten.Dyadic
#check Strauss.Ten.dyadic
#print axioms Strauss.Ten.dyadic
#check Strauss.Ten.dyadic_pos
#print axioms Strauss.Ten.dyadic_pos
#check Strauss.Ten.dyadic_eq
#print axioms Strauss.Ten.dyadic_eq
#check Strauss.Ten.dyadic_sq
#print axioms Strauss.Ten.dyadic_sq
#check Strauss.Ten.dyadic_neg
#print axioms Strauss.Ten.dyadic_neg
#check Strauss.Ten.weight_le_dyadic
#print axioms Strauss.Ten.weight_le_dyadic
#check Strauss.Ten.dyadic_le_weight
#print axioms Strauss.Ten.dyadic_le_weight
#check Strauss.Ten.tsum_piece_truncate
#print axioms Strauss.Ten.tsum_piece_truncate
#check Strauss.Ten.summable_piece_sq
#print axioms Strauss.Ten.summable_piece_sq
#check Strauss.Ten.weighted_piece_upper
#print axioms Strauss.Ten.weighted_piece_upper
#check Strauss.Ten.weighted_piece_lower
#print axioms Strauss.Ten.weighted_piece_lower
#check Strauss.Ten.weighted_partition
#print axioms Strauss.Ten.weighted_partition

-- Strauss.Ten.Block
#check Strauss.Ten.blockTwo
#print axioms Strauss.Ten.blockTwo
#check Strauss.Ten.fourier_blockTwo
#print axioms Strauss.Ten.fourier_blockTwo
#check Strauss.Ten.enorm_blockTwo_sq
#print axioms Strauss.Ten.enorm_blockTwo_sq
#check Strauss.Ten.eHsSq
#print axioms Strauss.Ten.eHsSq
#check Strauss.Ten.eHsSq_lt_top_iff
#print axioms Strauss.Ten.eHsSq_lt_top_iff
#check Strauss.Ten.eBesovTwoSq
#print axioms Strauss.Ten.eBesovTwoSq
#check Strauss.Ten.eBesovTwoSq_eq_lintegral
#print axioms Strauss.Ten.eBesovTwoSq_eq_lintegral
#check Strauss.Ten.besovTwo_compare
#print axioms Strauss.Ten.besovTwo_compare
#check Strauss.Ten.eBesovTwoSq_lt_top_iff
#print axioms Strauss.Ten.eBesovTwoSq_lt_top_iff

-- Strauss.Ten.Kernel
#check Strauss.Ten.pieceSymbol
#print axioms Strauss.Ten.pieceSymbol
#check Strauss.Ten.pieceSymbol_apply
#print axioms Strauss.Ten.pieceSymbol_apply
#check Strauss.Ten.radialKernel
#print axioms Strauss.Ten.radialKernel
#check Strauss.Ten.fourier_radialKernel
#print axioms Strauss.Ten.fourier_radialKernel
#check Strauss.Ten.fourier_kernelBlock
#print axioms Strauss.Ten.fourier_kernelBlock
#check Strauss.Ten.distribBlock
#print axioms Strauss.Ten.distribBlock
#check Strauss.Ten.distribBlock_eq
#print axioms Strauss.Ten.distribBlock_eq
#check Strauss.Ten.distribBlock_two
#print axioms Strauss.Ten.distribBlock_two
#check Strauss.Ten.blockLp
#print axioms Strauss.Ten.blockLp
#check Strauss.Ten.distribBlock_lp
#print axioms Strauss.Ten.distribBlock_lp
#check Strauss.Ten.blockLp_two
#print axioms Strauss.Ten.blockLp_two
#check Strauss.Ten.kernelBound
#print axioms Strauss.Ten.kernelBound
#check Strauss.Ten.kernelBound_nonneg
#print axioms Strauss.Ten.kernelBound_nonneg
#check Strauss.Ten.kernelL1_le
#print axioms Strauss.Ten.kernelL1_le
#check Strauss.Ten.norm_blockLp_le
#print axioms Strauss.Ten.norm_blockLp_le

-- Strauss.Ten.Reconstruct
#check Strauss.Ten.eq_of_distribBlock_eq
#print axioms Strauss.Ten.eq_of_distribBlock_eq
#check Strauss.Ten.distribBlock_separated
#print axioms Strauss.Ten.distribBlock_separated
#check Strauss.Ten.distribBlock_partial_sum
#print axioms Strauss.Ten.distribBlock_partial_sum
#check Strauss.Ten.eq_of_tendsto_distribBlock
#print axioms Strauss.Ten.eq_of_tendsto_distribBlock
#check Strauss.Ten.eq_of_tendsto_Lp_blocks
#print axioms Strauss.Ten.eq_of_tendsto_Lp_blocks

-- Strauss.Ten.Sequence
#check Strauss.Ten.embedConst
#print axioms Strauss.Ten.embedConst
#check Strauss.Ten.embedConst_pos
#print axioms Strauss.Ten.embedConst_pos
#check Strauss.Ten.embedConst_eq
#print axioms Strauss.Ten.embedConst_eq
#check Strauss.Ten.hasSum_dyadic_inv_sq
#print axioms Strauss.Ten.hasSum_dyadic_inv_sq
#check Strauss.Ten.SquareFamily
#print axioms Strauss.Ten.SquareFamily
#check Strauss.Ten.unweight
#print axioms Strauss.Ten.unweight
#check Strauss.Ten.norm_unweight
#print axioms Strauss.Ten.norm_unweight
#check Strauss.Ten.summable_norm_unweight_le
#print axioms Strauss.Ten.summable_norm_unweight_le
#check Strauss.Ten.summable_unweight
#print axioms Strauss.Ten.summable_unweight
#check Strauss.Ten.synthesize
#print axioms Strauss.Ten.synthesize
#check Strauss.Ten.tendsto_unweight
#print axioms Strauss.Ten.tendsto_unweight
#check Strauss.Ten.norm_synthesize_le
#print axioms Strauss.Ten.norm_synthesize_le

-- Strauss.Ten.Besov
#check Strauss.Ten.SpatialLp
#print axioms Strauss.Ten.SpatialLp
#check Strauss.Ten.weightedFamily
#print axioms Strauss.Ten.weightedFamily
#check Strauss.Ten.norm_weightedFamily
#print axioms Strauss.Ten.norm_weightedFamily
#check Strauss.Ten.MemBesov
#print axioms Strauss.Ten.MemBesov
#check Strauss.Ten.memBesov_iff_of_blocks
#print axioms Strauss.Ten.memBesov_iff_of_blocks
#check Strauss.Ten.eBlockSum
#print axioms Strauss.Ten.eBlockSum
#check Strauss.Ten.eBlockSum_eq
#print axioms Strauss.Ten.eBlockSum_eq
#check Strauss.Ten.mem_weightedFamily_iff
#print axioms Strauss.Ten.mem_weightedFamily_iff
#check Strauss.Ten.eBlockSum_of_mem
#print axioms Strauss.Ten.eBlockSum_of_mem
#check Strauss.Ten.unweight_weightedFamily
#print axioms Strauss.Ten.unweight_weightedFamily
#check Strauss.Ten.sum_norm_blocks_le
#print axioms Strauss.Ten.sum_norm_blocks_le
#check Strauss.Ten.MemBesov.exists_lp
#print axioms Strauss.Ten.MemBesov.exists_lp
#check Strauss.Ten.memBesov_lp_iff
#print axioms Strauss.Ten.memBesov_lp_iff
#check Strauss.Ten.memBesov_two_iff
#print axioms Strauss.Ten.memBesov_two_iff
#check Strauss.Ten.memBesov_two_iff_exists
#print axioms Strauss.Ten.memBesov_two_iff_exists

-- Strauss.Ten.BandKernel
#check Strauss.Ten.kernel_young
#print axioms Strauss.Ten.kernel_young
#check Strauss.Ten.exists_blockLp_le
#print axioms Strauss.Ten.exists_blockLp_le
#check Strauss.Ten.eLpNorm_schwartzDilate
#print axioms Strauss.Ten.eLpNorm_schwartzDilate
#check Strauss.Ten.norm_deriv_kernel_scale
#print axioms Strauss.Ten.norm_deriv_kernel_scale
#check Strauss.Ten.deriv_kernel_multiplier
#print axioms Strauss.Ten.deriv_kernel_multiplier
#check Strauss.Ten.iterated_deriv_kernel_multiplier
#print axioms Strauss.Ten.iterated_deriv_kernel_multiplier

-- Strauss.Ten.BandSupport
#check Strauss.Ten.vanishing_compl_dsupport
#print axioms Strauss.Ten.vanishing_compl_dsupport
#check Strauss.Ten.frequencyBall
#print axioms Strauss.Ten.frequencyBall
#check Strauss.Ten.frequencyBall_eq
#print axioms Strauss.Ten.frequencyBall_eq
#check Strauss.Ten.BandLimited
#print axioms Strauss.Ten.BandLimited
#check Strauss.Ten.bandLimited_iff
#print axioms Strauss.Ten.bandLimited_iff
#check Strauss.Ten.bandKernel
#print axioms Strauss.Ten.bandKernel
#check Strauss.Ten.fourier_bandKernel_one
#print axioms Strauss.Ten.fourier_bandKernel_one
#check Strauss.Ten.tsupport_bandKernel_sub_one
#print axioms Strauss.Ten.tsupport_bandKernel_sub_one
#check Strauss.Ten.band_reproduce
#print axioms Strauss.Ten.band_reproduce

-- Strauss.Ten.Bernstein
#check Strauss.Ten.youngIndex
#print axioms Strauss.Ten.youngIndex
#check Strauss.Ten.youngIndex_spec
#print axioms Strauss.Ten.youngIndex_spec
#check Strauss.Ten.band_convolution
#print axioms Strauss.Ten.band_convolution
#check Strauss.Ten.bernstein_kernel
#print axioms Strauss.Ten.bernstein_kernel
#check Strauss.Ten.bernstein
#print axioms Strauss.Ten.bernstein
#check Strauss.Ten.bernstein_coord
#print axioms Strauss.Ten.bernstein_coord

-- Strauss.Ten.BandBlocks
#check Strauss.Ten.bandLimited_distribBlock
#print axioms Strauss.Ten.bandLimited_distribBlock
#check Strauss.Ten.bandLimited_blockLp
#print axioms Strauss.Ten.bandLimited_blockLp
#check Strauss.Ten.bernstein_block
#print axioms Strauss.Ten.bernstein_block
#check Strauss.Ten.bernstein_same
#print axioms Strauss.Ten.bernstein_same
#check Strauss.Ten.bernstein_top
#print axioms Strauss.Ten.bernstein_top

-- Strauss.Ten.Difference
#check Strauss.Ten.FourierL2
#print axioms Strauss.Ten.FourierL2
#check Strauss.Ten.difference
#print axioms Strauss.Ten.difference
#check Strauss.Ten.difference_succ
#print axioms Strauss.Ten.difference_succ
#check Strauss.Ten.difference_ae
#print axioms Strauss.Ten.difference_ae
#check Strauss.Ten.difference_ae_of_eq
#print axioms Strauss.Ten.difference_ae_of_eq
#check Strauss.Ten.fourier_difference
#print axioms Strauss.Ten.fourier_difference
#check Strauss.Ten.coordFreq
#print axioms Strauss.Ten.coordFreq
#check Strauss.Ten.fourierCharFn_axis
#print axioms Strauss.Ten.fourierCharFn_axis
#check Strauss.Ten.fourier_fourth
#print axioms Strauss.Ten.fourier_fourth
#check Strauss.Ten.chord
#print axioms Strauss.Ten.chord
#check Strauss.Ten.enorm_fourth_sq
#print axioms Strauss.Ten.enorm_fourth_sq
#check Strauss.Ten.enorm_fourth_eq_physical
#print axioms Strauss.Ten.enorm_fourth_eq_physical

-- Strauss.Ten.Chord
#check Strauss.Ten.chordEnergy
#print axioms Strauss.Ten.chordEnergy
#check Strauss.Ten.phaseIntegral
#print axioms Strauss.Ten.phaseIntegral
#check Strauss.Ten.chord_eq_sin
#print axioms Strauss.Ten.chord_eq_sin
#check Strauss.Ten.chord_abs
#print axioms Strauss.Ten.chord_abs
#check Strauss.Ten.chord_le_two
#print axioms Strauss.Ten.chord_le_two
#check Strauss.Ten.chord_le_abs
#print axioms Strauss.Ten.chord_le_abs
#check Strauss.Ten.chord_pos
#print axioms Strauss.Ten.chord_pos
#check Strauss.Ten.measurable_chordEnergy
#print axioms Strauss.Ten.measurable_chordEnergy
#check Strauss.Ten.phaseLower
#print axioms Strauss.Ten.phaseLower
#check Strauss.Ten.phaseLower_pos
#print axioms Strauss.Ten.phaseLower_pos
#check Strauss.Ten.phase_scale
#print axioms Strauss.Ten.phase_scale
#check Strauss.Ten.chordEnergy_small
#print axioms Strauss.Ten.chordEnergy_small
#check Strauss.Ten.phase_low
#print axioms Strauss.Ten.phase_low
#check Strauss.Ten.chordEnergy_large
#print axioms Strauss.Ten.chordEnergy_large
#check Strauss.Ten.phase_tail
#print axioms Strauss.Ten.phase_tail
#check Strauss.Ten.phaseUpper
#print axioms Strauss.Ten.phaseUpper
#check Strauss.Ten.phase_high
#print axioms Strauss.Ten.phase_high
#check Strauss.Ten.phaseLower_lt_top
#print axioms Strauss.Ten.phaseLower_lt_top
#check Strauss.Ten.phaseUpper_pos
#print axioms Strauss.Ten.phaseUpper_pos

-- Strauss.Ten.Axis
#check Strauss.Ten.weight_sq_eq
#print axioms Strauss.Ten.weight_sq_eq
#check Strauss.Ten.rpow_double
#print axioms Strauss.Ten.rpow_double
#check Strauss.Ten.coord_le_weight_sq
#print axioms Strauss.Ten.coord_le_weight_sq
#check Strauss.Ten.max_coord
#print axioms Strauss.Ten.max_coord
#check Strauss.Ten.weight_sq_le_coord
#print axioms Strauss.Ten.weight_sq_le_coord
#check Strauss.Ten.axisFactor
#print axioms Strauss.Ten.axisFactor
#check Strauss.Ten.phase_le_weight
#print axioms Strauss.Ten.phase_le_weight
#check Strauss.Ten.axisFactor_le
#print axioms Strauss.Ten.axisFactor_le
#check Strauss.Ten.phase_recover
#print axioms Strauss.Ten.phase_recover
#check Strauss.Ten.weight_le_axisFactor
#print axioms Strauss.Ten.weight_le_axisFactor
#check Strauss.Ten.axis_compare
#print axioms Strauss.Ten.axis_compare

-- Strauss.Ten.Fourth
#check Strauss.Ten.axisEnergy
#print axioms Strauss.Ten.axisEnergy
#check Strauss.Ten.fourthEnergy
#print axioms Strauss.Ten.fourthEnergy
#check Strauss.Ten.measurable_phaseIntegral
#print axioms Strauss.Ten.measurable_phaseIntegral
#check Strauss.Ten.measurable_coordFreq
#print axioms Strauss.Ten.measurable_coordFreq
#check Strauss.Ten.aemeasurable_fourth
#print axioms Strauss.Ten.aemeasurable_fourth
#check Strauss.Ten.axisEnergy_eq
#print axioms Strauss.Ten.axisEnergy_eq
#check Strauss.Ten.fourthEnergy_eq
#print axioms Strauss.Ten.fourthEnergy_eq
#check Strauss.Ten.fourth_compare
#print axioms Strauss.Ten.fourth_compare
#check Strauss.Ten.memHs_iff_fourth
#print axioms Strauss.Ten.memHs_iff_fourth
#check Strauss.Ten.axisEnergy_physical
#print axioms Strauss.Ten.axisEnergy_physical
#check Strauss.Ten.fourthEnergy_line
#print axioms Strauss.Ten.fourthEnergy_line
#check Strauss.Ten.fourthEnergy_space
#print axioms Strauss.Ten.fourthEnergy_space

-- Strauss.Ten.Line
#check Strauss.Ten.eHsSq_schwartz
#print axioms Strauss.Ten.eHsSq_schwartz
#check Strauss.Ten.weight_isometry
#print axioms Strauss.Ten.weight_isometry
#check Strauss.Ten.eHsSq_isometry
#print axioms Strauss.Ten.eHsSq_isometry
#check Strauss.Ten.lineCoord
#print axioms Strauss.Ten.lineCoord
#check Strauss.Ten.unitDir
#print axioms Strauss.Ten.unitDir
#check Strauss.Ten.norm_unitDir
#print axioms Strauss.Ten.norm_unitDir
#check Strauss.Ten.lineLift
#print axioms Strauss.Ten.lineLift
#check Strauss.Ten.lineLift_apply
#print axioms Strauss.Ten.lineLift_apply
#check Strauss.Ten.lineLift_eHsSq
#print axioms Strauss.Ten.lineLift_eHsSq
#check Strauss.Ten.lineDeriv_lineLift
#print axioms Strauss.Ten.lineDeriv_lineLift
#check Strauss.Ten.lineLift_iterated
#print axioms Strauss.Ten.lineLift_iterated
#check Strauss.Ten.iterated_line_apply
#print axioms Strauss.Ten.iterated_line_apply
#check Strauss.Ten.lineLift_iterated_apply
#print axioms Strauss.Ten.lineLift_iterated_apply

-- Strauss.Ten.Integer
#check Strauss.Ten.schwartz_sq_eq
#print axioms Strauss.Ten.schwartz_sq_eq
#check Strauss.Ten.schwartz_plancherel
#print axioms Strauss.Ten.schwartz_plancherel
#check Strauss.Ten.norm_fourier_iterated_line
#print axioms Strauss.Ten.norm_fourier_iterated_line
#check Strauss.Ten.iteratedDeriv_plancherel
#print axioms Strauss.Ten.iteratedDeriv_plancherel
#check Strauss.Ten.iteratedDeriv_two_le
#print axioms Strauss.Ten.iteratedDeriv_two_le
#check Strauss.Ten.derivPower
#print axioms Strauss.Ten.derivPower
#check Strauss.Ten.derivPower_endpoint
#print axioms Strauss.Ten.derivPower_endpoint

-- Strauss.Ten.SmoothBlock
#check Strauss.Ten.schwartz_point_le_top
#print axioms Strauss.Ten.schwartz_point_le_top
#check Strauss.Ten.schwartz_top_le_iff
#print axioms Strauss.Ten.schwartz_top_le_iff
#check Strauss.Ten.smoothBlock
#print axioms Strauss.Ten.smoothBlock
#check Strauss.Ten.fourier_smoothBlock
#print axioms Strauss.Ten.fourier_smoothBlock
#check Strauss.Ten.distribBlock_smooth
#print axioms Strauss.Ten.distribBlock_smooth
#check Strauss.Ten.distribBlock_smooth_lp
#print axioms Strauss.Ten.distribBlock_smooth_lp
#check Strauss.Ten.smoothBlock_two
#print axioms Strauss.Ten.smoothBlock_two
#check Strauss.Ten.smoothBlock_deriv_bound
#print axioms Strauss.Ten.smoothBlock_deriv_bound
#check Strauss.Ten.smoothBlock_deriv_two
#print axioms Strauss.Ten.smoothBlock_deriv_two
#check Strauss.Ten.smoothBlock_deriv_point
#print axioms Strauss.Ten.smoothBlock_deriv_point

-- Strauss.Ten.SmoothSum
#check Strauss.Ten.fourier_smoothBlock_deriv
#print axioms Strauss.Ten.fourier_smoothBlock_deriv
#check Strauss.Ten.fourier_sum_smoothBlock_deriv
#print axioms Strauss.Ten.fourier_sum_smoothBlock_deriv
#check Strauss.Ten.sum_piece_abs_le
#print axioms Strauss.Ten.sum_piece_abs_le
#check Strauss.Ten.eventually_sum_piece_one
#print axioms Strauss.Ten.eventually_sum_piece_one
#check Strauss.Ten.schwartz_inversion_at
#print axioms Strauss.Ten.schwartz_inversion_at
#check Strauss.Ten.tendsto_smoothBlock_deriv
#print axioms Strauss.Ten.tendsto_smoothBlock_deriv

-- Strauss.Ten.DerivSquare
#check Strauss.Ten.dyadic_add
#print axioms Strauss.Ten.dyadic_add
#check Strauss.Ten.weightedSquare
#print axioms Strauss.Ten.weightedSquare
#check Strauss.Ten.summable_of_weightedSquare
#print axioms Strauss.Ten.summable_of_weightedSquare
#check Strauss.Ten.weightedSquare_eq
#print axioms Strauss.Ten.weightedSquare_eq
#check Strauss.Ten.derivSeq
#print axioms Strauss.Ten.derivSeq
#check Strauss.Ten.derivSquare
#print axioms Strauss.Ten.derivSquare
#check Strauss.Ten.measurable_derivSquare
#print axioms Strauss.Ten.measurable_derivSquare
#check Strauss.Ten.lintegral_derivSquare
#print axioms Strauss.Ten.lintegral_derivSquare
#check Strauss.Ten.derivSquare_besov
#print axioms Strauss.Ten.derivSquare_besov
#check Strauss.Ten.derivSquare_le
#print axioms Strauss.Ten.derivSquare_le
#check Strauss.Ten.derivSquare_ae
#print axioms Strauss.Ten.derivSquare_ae

-- Strauss.Ten.LowHigh
#check Strauss.Ten.dyadic_pow
#print axioms Strauss.Ten.dyadic_pow
#check Strauss.Ten.dyadic_add_index
#print axioms Strauss.Ten.dyadic_add_index
#check Strauss.Ten.choose_frequency
#print axioms Strauss.Ten.choose_frequency
#check Strauss.Ten.lowConst
#print axioms Strauss.Ten.lowConst
#check Strauss.Ten.lowConst_pos
#print axioms Strauss.Ten.lowConst_pos
#check Strauss.Ten.sum_dyadic_le
#print axioms Strauss.Ten.sum_dyadic_le
#check Strauss.Ten.weightedRoot
#print axioms Strauss.Ten.weightedRoot
#check Strauss.Ten.weightedRoot_nonneg
#print axioms Strauss.Ten.weightedRoot_nonneg
#check Strauss.Ten.weightedRoot_sq
#print axioms Strauss.Ten.weightedRoot_sq
#check Strauss.Ten.hasSum_dyadic_tail
#print axioms Strauss.Ten.hasSum_dyadic_tail
#check Strauss.Ten.cauchy_tail
#print axioms Strauss.Ten.cauchy_tail

-- Strauss.Ten.Pointwise
#check Strauss.Ten.norm_limit_le_tsum
#print axioms Strauss.Ten.norm_limit_le_tsum
#check Strauss.Ten.low_high_sum
#print axioms Strauss.Ten.low_high_sum
#check Strauss.Ten.low_high_bound
#print axioms Strauss.Ten.low_high_bound
#check Strauss.Ten.frequency_head
#print axioms Strauss.Ten.frequency_head
#check Strauss.Ten.frequency_tail
#print axioms Strauss.Ten.frequency_tail
#check Strauss.Ten.pointConst
#print axioms Strauss.Ten.pointConst
#check Strauss.Ten.pointConst_pos
#print axioms Strauss.Ten.pointConst_pos
#check Strauss.Ten.pointwise_interpolation
#print axioms Strauss.Ten.pointwise_interpolation

-- Strauss.Ten.Interpolation
#check Strauss.Ten.pointwise_power
#print axioms Strauss.Ten.pointwise_power
#check Strauss.Ten.derivPower_space
#print axioms Strauss.Ten.derivPower_space
#check Strauss.Ten.lineLift_top_le
#print axioms Strauss.Ten.lineLift_top_le
#check Strauss.Ten.lineLift_derivPower
#print axioms Strauss.Ten.lineLift_derivPower
#check Strauss.Ten.derivPower_strict
#print axioms Strauss.Ten.derivPower_strict
#check Strauss.Ten.derivPower_le
#print axioms Strauss.Ten.derivPower_le

-- Strauss.Ten.RealInterpolation
#check Strauss.Ten.lineData
#print axioms Strauss.Ten.lineData
#check Strauss.Ten.lineData_apply
#print axioms Strauss.Ten.lineData_apply
#check Strauss.Ten.abs_le_of_top_le
#print axioms Strauss.Ten.abs_le_of_top_le
#check Strauss.Ten.lineData_top_le
#print axioms Strauss.Ten.lineData_top_le
#check Strauss.Ten.lineData_iteratedDeriv
#print axioms Strauss.Ten.lineData_iteratedDeriv
#check Strauss.Ten.compact_iteratedDeriv
#print axioms Strauss.Ten.compact_iteratedDeriv
#check Strauss.Ten.integrable_derivPower
#print axioms Strauss.Ten.integrable_derivPower
#check Strauss.Ten.integral_derivPower_eq
#print axioms Strauss.Ten.integral_derivPower_eq
#check Strauss.Ten.lineNormSq
#print axioms Strauss.Ten.lineNormSq
#check Strauss.Ten.lineNormSq_nonneg
#print axioms Strauss.Ten.lineNormSq_nonneg
#check Strauss.Ten.lineNormSq_spec
#print axioms Strauss.Ten.lineNormSq_spec
#check Strauss.Ten.real_interpolation_order
#print axioms Strauss.Ten.real_interpolation_order
#check Strauss.Ten.real_interpolation
#print axioms Strauss.Ten.real_interpolation

-- Strauss.Ten.ZeroWeight
#check Strauss.Ten.zeroPrimitive
#print axioms Strauss.Ten.zeroPrimitive
#check Strauss.Ten.zeroPrimitive_hasDerivAt
#print axioms Strauss.Ten.zeroPrimitive_hasDerivAt
#check Strauss.Ten.zeroPrimitive_abs_le
#print axioms Strauss.Ten.zeroPrimitive_abs_le
#check Strauss.Ten.zeroWeight_identity
#print axioms Strauss.Ten.zeroWeight_identity
#check Strauss.Ten.zeroWeight_holder
#print axioms Strauss.Ten.zeroWeight_holder
#check Strauss.Ten.zeroWeight_uniform
#print axioms Strauss.Ten.zeroWeight_uniform
#check Strauss.Ten.zeroWeight_integrable
#print axioms Strauss.Ten.zeroWeight_integrable
#check Strauss.Ten.zeroWeight_limit
#print axioms Strauss.Ten.zeroWeight_limit

-- Strauss.Ten.ZeroSobolev
#check Strauss.Ten.zeroWeight_exponents
#print axioms Strauss.Ten.zeroWeight_exponents
#check Strauss.Ten.zeroWeight_sobolev
#print axioms Strauss.Ten.zeroWeight_sobolev

-- Strauss.Ten.TaylorPhase
#check Strauss.Ten.taylorPhase
#print axioms Strauss.Ten.taylorPhase
#check Strauss.Ten.taylorPhase_zero
#print axioms Strauss.Ten.taylorPhase_zero
#check Strauss.Ten.taylorPhase_neg
#print axioms Strauss.Ten.taylorPhase_neg
#check Strauss.Ten.norm_taylorPhase_abs
#print axioms Strauss.Ten.norm_taylorPhase_abs
#check Strauss.Ten.continuous_taylorPhase
#print axioms Strauss.Ten.continuous_taylorPhase
#check Strauss.Ten.pow_div_factorial_le
#print axioms Strauss.Ten.pow_div_factorial_le
#check Strauss.Ten.taylorPhase_small
#print axioms Strauss.Ten.taylorPhase_small
#check Strauss.Ten.taylorPhase_large
#print axioms Strauss.Ten.taylorPhase_large
#check Strauss.Ten.phaseRemainder
#print axioms Strauss.Ten.phaseRemainder
#check Strauss.Ten.phaseRemainderIntegral
#print axioms Strauss.Ten.phaseRemainderIntegral
#check Strauss.Ten.phaseRemainder_le
#print axioms Strauss.Ten.phaseRemainder_le
#check Strauss.Ten.phaseRemainder_low
#print axioms Strauss.Ten.phaseRemainder_low
#check Strauss.Ten.phaseRemainder_high
#print axioms Strauss.Ten.phaseRemainder_high
#check Strauss.Ten.phaseRemainderIntegral_lt_top
#print axioms Strauss.Ten.phaseRemainderIntegral_lt_top
#check Strauss.Ten.phaseRemainder_scale
#print axioms Strauss.Ten.phaseRemainder_scale

-- Strauss.Ten.TaylorShift
#check Strauss.Ten.lineFreq
#print axioms Strauss.Ten.lineFreq
#check Strauss.Ten.taylorAt
#print axioms Strauss.Ten.taylorAt
#check Strauss.Ten.taylorError
#print axioms Strauss.Ten.taylorError
#check Strauss.Ten.taylorAt_zero
#print axioms Strauss.Ten.taylorAt_zero
#check Strauss.Ten.taylorError_zero
#print axioms Strauss.Ten.taylorError_zero
#check Strauss.Ten.schwartzTaylor
#print axioms Strauss.Ten.schwartzTaylor
#check Strauss.Ten.schwartzTaylor_apply
#print axioms Strauss.Ten.schwartzTaylor_apply
#check Strauss.Ten.fourier_forward_shift
#print axioms Strauss.Ten.fourier_forward_shift
#check Strauss.Ten.fourier_real_deriv
#print axioms Strauss.Ten.fourier_real_deriv
#check Strauss.Ten.fourier_schwartzTaylor
#print axioms Strauss.Ten.fourier_schwartzTaylor
#check Strauss.Ten.taylor_plancherel
#print axioms Strauss.Ten.taylor_plancherel

-- Strauss.Ten.TaylorProduct
#check Strauss.Ten.taylorIntegrand
#print axioms Strauss.Ten.taylorIntegrand
#check Strauss.Ten.continuous_taylorError
#print axioms Strauss.Ten.continuous_taylorError
#check Strauss.Ten.measurable_taylorIntegrand
#print axioms Strauss.Ten.measurable_taylorIntegrand
#check Strauss.Ten.taylorFrequency
#print axioms Strauss.Ten.taylorFrequency
#check Strauss.Ten.measurable_taylorFrequency
#print axioms Strauss.Ten.measurable_taylorFrequency
#check Strauss.Ten.taylor_step_integral
#print axioms Strauss.Ten.taylor_step_integral
#check Strauss.Ten.taylor_frequency_integral
#print axioms Strauss.Ten.taylor_frequency_integral
#check Strauss.Ten.lineHomogeneousSq
#print axioms Strauss.Ten.lineHomogeneousSq
#check Strauss.Ten.taylor_product
#print axioms Strauss.Ten.taylor_product
#check Strauss.Ten.lineHomogeneousSq_le
#print axioms Strauss.Ten.lineHomogeneousSq_le

-- Strauss.Ten.TaylorL2
#check Strauss.Ten.taylor_order
#print axioms Strauss.Ten.taylor_order
#check Strauss.Ten.taylorControl
#print axioms Strauss.Ten.taylorControl
#check Strauss.Ten.taylorControl_pos
#print axioms Strauss.Ten.taylorControl_pos
#check Strauss.Ten.taylor_total_le
#print axioms Strauss.Ten.taylor_total_le
#check Strauss.Ten.taylor_integrable_bound
#print axioms Strauss.Ten.taylor_integrable_bound
#check Strauss.Ten.taylorL2
#print axioms Strauss.Ten.taylorL2

-- Strauss.Ten.ScalarBase
#check Strauss.Ten.scalar_exponents
#print axioms Strauss.Ten.scalar_exponents
#check Strauss.Ten.absPower
#print axioms Strauss.Ten.absPower
#check Strauss.Ten.absPower_nonneg
#print axioms Strauss.Ten.absPower_nonneg
#check Strauss.Ten.absPower_zero
#print axioms Strauss.Ten.absPower_zero
#check Strauss.Ten.absPower_le_self
#print axioms Strauss.Ten.absPower_le_self
#check Strauss.Ten.continuous_absPower
#print axioms Strauss.Ten.continuous_absPower
#check Strauss.Ten.absPower_memLp
#print axioms Strauss.Ten.absPower_memLp
#check Strauss.Ten.linePower
#print axioms Strauss.Ten.linePower
#check Strauss.Ten.linePower_ae
#print axioms Strauss.Ten.linePower_ae
#check Strauss.Ten.linePower_norm_le
#print axioms Strauss.Ten.linePower_norm_le

-- Strauss.Ten.JetRadius
#check Strauss.Ten.jetCoeff
#print axioms Strauss.Ten.jetCoeff
#check Strauss.Ten.jetSize
#print axioms Strauss.Ten.jetSize
#check Strauss.Ten.jetSize_eq
#print axioms Strauss.Ten.jetSize_eq
#check Strauss.Ten.jetSize_nonneg
#print axioms Strauss.Ten.jetSize_nonneg
#check Strauss.Ten.jetSize_le
#print axioms Strauss.Ten.jetSize_le
#check Strauss.Ten.rootScale
#print axioms Strauss.Ten.rootScale
#check Strauss.Ten.rootScale_pos
#print axioms Strauss.Ten.rootScale_pos
#check Strauss.Ten.rootScale_pow
#print axioms Strauss.Ten.rootScale_pow
#check Strauss.Ten.jetBound
#print axioms Strauss.Ten.jetBound
#check Strauss.Ten.jetRadius
#print axioms Strauss.Ten.jetRadius

-- Strauss.Ten.JetRange
#check Strauss.Ten.taylorAt_sum
#print axioms Strauss.Ten.taylorAt_sum
#check Strauss.Ten.taylorAt_tail
#print axioms Strauss.Ten.taylorAt_tail
#check Strauss.Ten.taylorAt_tail_le
#print axioms Strauss.Ten.taylorAt_tail_le
#check Strauss.Ten.taylorAt_flat
#print axioms Strauss.Ten.taylorAt_flat
#check Strauss.Ten.jet_geometric
#print axioms Strauss.Ten.jet_geometric
#check Strauss.Ten.jet_term_le
#print axioms Strauss.Ten.jet_term_le
#check Strauss.Ten.taylorAt_close
#print axioms Strauss.Ten.taylorAt_close
#check Strauss.Ten.taylorAt_range
#print axioms Strauss.Ten.taylorAt_range
#check Strauss.Ten.taylorAt_ne_zero
#print axioms Strauss.Ten.taylorAt_ne_zero

-- Strauss.Ten.JetDeriv
#check Strauss.Ten.contDiff_taylorAt
#print axioms Strauss.Ten.contDiff_taylorAt
#check Strauss.Ten.taylorAt_iterated
#print axioms Strauss.Ten.taylorAt_iterated
#check Strauss.Ten.jet_derivative_term
#print axioms Strauss.Ten.jet_derivative_term
#check Strauss.Ten.taylorAt_derivative
#print axioms Strauss.Ten.taylorAt_derivative

-- Strauss.Ten.AbsDeriv
#check Strauss.Ten.contDiffAt_absPower
#print axioms Strauss.Ten.contDiffAt_absPower
#check Strauss.Ten.absPower_iterated_pos
#print axioms Strauss.Ten.absPower_iterated_pos
#check Strauss.Ten.absPower_iterated_abs
#print axioms Strauss.Ten.absPower_iterated_abs
#check Strauss.Ten.powerFactor
#print axioms Strauss.Ten.powerFactor
#check Strauss.Ten.powerConst
#print axioms Strauss.Ten.powerConst
#check Strauss.Ten.powerFactor_nonneg
#print axioms Strauss.Ten.powerFactor_nonneg
#check Strauss.Ten.powerConst_pos
#print axioms Strauss.Ten.powerConst_pos
#check Strauss.Ten.powerFactor_le
#print axioms Strauss.Ten.powerFactor_le
#check Strauss.Ten.power_scale_bound
#print axioms Strauss.Ten.power_scale_bound
#check Strauss.Ten.absPower_derivative
#print axioms Strauss.Ten.absPower_derivative

-- Strauss.Ten.JetChain
#check Strauss.Ten.iterated_comp_abs_le
#print axioms Strauss.Ten.iterated_comp_abs_le
#check Strauss.Ten.jet_prod_le
#print axioms Strauss.Ten.jet_prod_le
#check Strauss.Ten.power_jet_cancel
#print axioms Strauss.Ten.power_jet_cancel
#check Strauss.Ten.jetFourthConst
#print axioms Strauss.Ten.jetFourthConst
#check Strauss.Ten.jetFourthConst_pos
#print axioms Strauss.Ten.jetFourthConst_pos
#check Strauss.Ten.power_jet_fourth
#print axioms Strauss.Ten.power_jet_fourth

-- Strauss.Ten.ForwardFTC
#check Strauss.Ten.contDiffAt_iterated
#print axioms Strauss.Ten.contDiffAt_iterated
#check Strauss.Ten.contDiffAt_forward
#print axioms Strauss.Ten.contDiffAt_forward
#check Strauss.Ten.forward_iterated_integral
#print axioms Strauss.Ten.forward_iterated_integral
#check Strauss.Ten.forward_iterated_bound
#print axioms Strauss.Ten.forward_iterated_bound
#check Strauss.Ten.forward_ftc
#print axioms Strauss.Ten.forward_ftc
#check Strauss.Ten.power_jet_difference
#print axioms Strauss.Ten.power_jet_difference

-- Strauss.Ten.PowerSmall
#check Strauss.Ten.absPower_lipschitz
#print axioms Strauss.Ten.absPower_lipschitz
#check Strauss.Ten.higherDiff_real
#print axioms Strauss.Ten.higherDiff_real
#check Strauss.Ten.real_fourth_bound
#print axioms Strauss.Ten.real_fourth_bound
#check Strauss.Ten.real_fourth_compare
#print axioms Strauss.Ten.real_fourth_compare
#check Strauss.Ten.taylorErrorSum
#print axioms Strauss.Ten.taylorErrorSum
#check Strauss.Ten.taylorErrorSum_nonneg
#print axioms Strauss.Ten.taylorErrorSum_nonneg
#check Strauss.Ten.taylorError_le_sum
#print axioms Strauss.Ten.taylorError_le_sum
#check Strauss.Ten.errorConst
#print axioms Strauss.Ten.errorConst
#check Strauss.Ten.errorConst_pos
#print axioms Strauss.Ten.errorConst_pos
#check Strauss.Ten.power_fourth_compare
#print axioms Strauss.Ten.power_fourth_compare
#check Strauss.Ten.power_fourth_small
#print axioms Strauss.Ten.power_fourth_small
#check Strauss.Ten.power_fourth_flat
#print axioms Strauss.Ten.power_fourth_flat

-- Strauss.Ten.JetCaps
#check Strauss.Ten.capPower
#print axioms Strauss.Ten.capPower
#check Strauss.Ten.capPower_nonneg
#print axioms Strauss.Ten.capPower_nonneg
#check Strauss.Ten.capPower_le
#print axioms Strauss.Ten.capPower_le
#check Strauss.Ten.capPower_bound
#print axioms Strauss.Ten.capPower_bound
#check Strauss.Ten.jetCaps
#print axioms Strauss.Ten.jetCaps
#check Strauss.Ten.jetCaps_nonneg
#print axioms Strauss.Ten.jetCaps_nonneg
#check Strauss.Ten.jetCap_le
#print axioms Strauss.Ten.jetCap_le
#check Strauss.Ten.jet_displacement
#print axioms Strauss.Ten.jet_displacement
#check Strauss.Ten.jet_max_bound
#print axioms Strauss.Ten.jet_max_bound

-- Strauss.Ten.PowerLarge
#check Strauss.Ten.capPower_max
#print axioms Strauss.Ten.capPower_max
#check Strauss.Ten.capPower_max_le
#print axioms Strauss.Ten.capPower_max_le
#check Strauss.Ten.power_step_large
#print axioms Strauss.Ten.power_step_large
#check Strauss.Ten.largeConst
#print axioms Strauss.Ten.largeConst
#check Strauss.Ten.largeConst_pos
#print axioms Strauss.Ten.largeConst_pos
#check Strauss.Ten.power_fourth_large
#print axioms Strauss.Ten.power_fourth_large

-- Strauss.Ten.StepMass
#check Strauss.Ten.stepMass
#print axioms Strauss.Ten.stepMass
#check Strauss.Ten.stepMass_split
#print axioms Strauss.Ten.stepMass_split
#check Strauss.Ten.stepMass_mono
#print axioms Strauss.Ten.stepMass_mono
#check Strauss.Ten.stepMass_mul
#print axioms Strauss.Ten.stepMass_mul
#check Strauss.Ten.stepMass_monomial
#print axioms Strauss.Ten.stepMass_monomial
#check Strauss.Ten.stepMass_low
#print axioms Strauss.Ten.stepMass_low
#check Strauss.Ten.stepMass_high
#print axioms Strauss.Ten.stepMass_high
#check Strauss.Ten.sq_rpow_eq
#print axioms Strauss.Ten.sq_rpow_eq
#check Strauss.Ten.stepMass_constant
#print axioms Strauss.Ten.stepMass_constant

-- Strauss.Ten.StepEnds
#check Strauss.Ten.stepMass_fourth
#print axioms Strauss.Ten.stepMass_fourth
#check Strauss.Ten.stepMass_linear
#print axioms Strauss.Ten.stepMass_linear
#check Strauss.Ten.jet_first_le
#print axioms Strauss.Ten.jet_first_le
#check Strauss.Ten.stepMass_linear_le
#print axioms Strauss.Ten.stepMass_linear_le

-- Strauss.Ten.StepCut
#check Strauss.Ten.capRadius
#print axioms Strauss.Ten.capRadius
#check Strauss.Ten.capRadius_pos
#print axioms Strauss.Ten.capRadius_pos
#check Strauss.Ten.capRadius_eq
#print axioms Strauss.Ten.capRadius_eq
#check Strauss.Ten.capRadius_power
#print axioms Strauss.Ten.capRadius_power
#check Strauss.Ten.capPower_before
#print axioms Strauss.Ten.capPower_before
#check Strauss.Ten.capPower_after
#print axioms Strauss.Ten.capPower_after
#check Strauss.Ten.stepMass_cap_low
#print axioms Strauss.Ten.stepMass_cap_low
#check Strauss.Ten.stepMass_cap_high
#print axioms Strauss.Ten.stepMass_cap_high
#check Strauss.Ten.stepMass_cap
#print axioms Strauss.Ten.stepMass_cap

-- Strauss.Ten.RadiusBounds
#check Strauss.Ten.radiusTerm
#print axioms Strauss.Ten.radiusTerm
#check Strauss.Ten.radiusTerm_nonneg
#print axioms Strauss.Ten.radiusTerm_nonneg
#check Strauss.Ten.radius_power_eq
#print axioms Strauss.Ten.radius_power_eq
#check Strauss.Ten.radius_sum_le
#print axioms Strauss.Ten.radius_sum_le
#check Strauss.Ten.sum_orders_split
#print axioms Strauss.Ten.sum_orders_split
#check Strauss.Ten.upperDerivs
#print axioms Strauss.Ten.upperDerivs
#check Strauss.Ten.lineCharge
#print axioms Strauss.Ten.lineCharge
#check Strauss.Ten.upperDerivs_nonneg
#print axioms Strauss.Ten.upperDerivs_nonneg
#check Strauss.Ten.upperDerivs_le
#print axioms Strauss.Ten.upperDerivs_le
#check Strauss.Ten.lineCharge_nonneg
#print axioms Strauss.Ten.lineCharge_nonneg
#check Strauss.Ten.radiusTerm_first
#print axioms Strauss.Ten.radiusTerm_first
#check Strauss.Ten.radiusTerm_higher
#print axioms Strauss.Ten.radiusTerm_higher
#check Strauss.Ten.radius_terms_bound
#print axioms Strauss.Ten.radius_terms_bound
#check Strauss.Ten.radius_bounds
#print axioms Strauss.Ten.radius_bounds

-- Strauss.Ten.Isolated
#check Strauss.Ten.nonflatZeros
#print axioms Strauss.Ten.nonflatZeros
#check Strauss.Ten.first_nonzero_jet
#print axioms Strauss.Ten.first_nonzero_jet
#check Strauss.Ten.taylorWithinEval_jet
#print axioms Strauss.Ten.taylorWithinEval_jet
#check Strauss.Ten.first_jet_expansion
#print axioms Strauss.Ten.first_jet_expansion
#check Strauss.Ten.nonflat_zero_isolated
#print axioms Strauss.Ten.nonflat_zero_isolated
#check Strauss.Ten.nonflatZeros_countable
#print axioms Strauss.Ten.nonflatZeros_countable
#check Strauss.Ten.nonflatZeros_null
#print axioms Strauss.Ten.nonflatZeros_null
#check Strauss.Ten.ae_flat_or_nonzero
#print axioms Strauss.Ten.ae_flat_or_nonzero

-- Strauss.Ten.MassSum
#check Strauss.Ten.stepMass_mono_set
#print axioms Strauss.Ten.stepMass_mono_set
#check Strauss.Ten.stepMass_abs
#print axioms Strauss.Ten.stepMass_abs
#check Strauss.Ten.measurable_step_square
#print axioms Strauss.Ten.measurable_step_square
#check Strauss.Ten.stepMass_add
#print axioms Strauss.Ten.stepMass_add
#check Strauss.Ten.stepMass_sum
#print axioms Strauss.Ten.stepMass_sum

-- Strauss.Ten.PointCharge
#check Strauss.Ten.errorMass
#print axioms Strauss.Ten.errorMass
#check Strauss.Ten.pointCharge
#print axioms Strauss.Ten.pointCharge
#check Strauss.Ten.errorMass_eq
#print axioms Strauss.Ten.errorMass_eq
#check Strauss.Ten.charge_le_point
#print axioms Strauss.Ten.charge_le_point
#check Strauss.Ten.stepMass_errors
#print axioms Strauss.Ten.stepMass_errors
#check Strauss.Ten.scaled_sum_bound
#print axioms Strauss.Ten.scaled_sum_bound
#check Strauss.Ten.charge_div_bound
#print axioms Strauss.Ten.charge_div_bound
#check Strauss.Ten.stepMass_scale_bound
#print axioms Strauss.Ten.stepMass_scale_bound
#check Strauss.Ten.stepMass_add_bound
#print axioms Strauss.Ten.stepMass_add_bound

-- Strauss.Ten.CapCharge
#check Strauss.Ten.tailFactor
#print axioms Strauss.Ten.tailFactor
#check Strauss.Ten.tailFactor_pos
#print axioms Strauss.Ten.tailFactor_pos
#check Strauss.Ten.measurable_capStep
#print axioms Strauss.Ten.measurable_capStep
#check Strauss.Ten.measurable_jetCaps
#print axioms Strauss.Ten.measurable_jetCaps
#check Strauss.Ten.stepMass_higher_cap
#print axioms Strauss.Ten.stepMass_higher_cap
#check Strauss.Ten.stepMass_higher_caps
#print axioms Strauss.Ten.stepMass_higher_caps
#check Strauss.Ten.capsConst
#print axioms Strauss.Ten.capsConst
#check Strauss.Ten.capsConst_pos
#print axioms Strauss.Ten.capsConst_pos
#check Strauss.Ten.stepMass_jetCaps
#print axioms Strauss.Ten.stepMass_jetCaps

-- Strauss.Ten.StepBound
#check Strauss.Ten.fourthStep
#print axioms Strauss.Ten.fourthStep
#check Strauss.Ten.earlyConst
#print axioms Strauss.Ten.earlyConst
#check Strauss.Ten.lateConst
#print axioms Strauss.Ten.lateConst
#check Strauss.Ten.earlyConst_pos
#print axioms Strauss.Ten.earlyConst_pos
#check Strauss.Ten.lateConst_pos
#print axioms Strauss.Ten.lateConst_pos
#check Strauss.Ten.stepMass_early
#print axioms Strauss.Ten.stepMass_early
#check Strauss.Ten.stepMass_late
#print axioms Strauss.Ten.stepMass_late
#check Strauss.Ten.stepMass_flat
#print axioms Strauss.Ten.stepMass_flat

-- Strauss.Ten.StepAE
#check Strauss.Ten.stepConst
#print axioms Strauss.Ten.stepConst
#check Strauss.Ten.stepConst_pos
#print axioms Strauss.Ten.stepConst_pos
#check Strauss.Ten.stepMass_ae
#print axioms Strauss.Ten.stepMass_ae
#check Strauss.Ten.scalar_orders
#print axioms Strauss.Ten.scalar_orders

-- Strauss.Ten.ChargeIntegral
#check Strauss.Ten.lineCharge_integral
#print axioms Strauss.Ten.lineCharge_integral
#check Strauss.Ten.measurable_errorMass
#print axioms Strauss.Ten.measurable_errorMass
#check Strauss.Ten.sum_errorMass
#print axioms Strauss.Ten.sum_errorMass
#check Strauss.Ten.pointCharge_integral
#print axioms Strauss.Ten.pointCharge_integral

-- Strauss.Ten.PowerIntegral
#check Strauss.Ten.fourthEnergy_real_line
#print axioms Strauss.Ten.fourthEnergy_real_line
#check Strauss.Ten.power_step_integral
#print axioms Strauss.Ten.power_step_integral

-- Strauss.Ten.Fractional
#check Strauss.Ten.enorm_sq_le_eHsSq
#print axioms Strauss.Ten.enorm_sq_le_eHsSq
#check Strauss.Ten.linePower_zero_order
#print axioms Strauss.Ten.linePower_zero_order
#check Strauss.Ten.linePower_fourth
#print axioms Strauss.Ten.linePower_fourth
#check Strauss.Ten.scalar_fractional
#print axioms Strauss.Ten.scalar_fractional

-- Strauss.Ten.RegPower
#check Strauss.Ten.regBase
#print axioms Strauss.Ten.regBase
#check Strauss.Ten.regPower
#print axioms Strauss.Ten.regPower
#check Strauss.Ten.regBase_pos
#print axioms Strauss.Ten.regBase_pos
#check Strauss.Ten.sq_half_power
#print axioms Strauss.Ten.sq_half_power
#check Strauss.Ten.regPower_zero
#print axioms Strauss.Ten.regPower_zero
#check Strauss.Ten.contDiff_regPower
#print axioms Strauss.Ten.contDiff_regPower
#check Strauss.Ten.hasDerivAt_regBase_pow
#print axioms Strauss.Ten.hasDerivAt_regBase_pow
#check Strauss.Ten.hasDerivAt_regPower
#print axioms Strauss.Ten.hasDerivAt_regPower
#check Strauss.Ten.regPower_first
#print axioms Strauss.Ten.regPower_first
#check Strauss.Ten.regPower_second
#print axioms Strauss.Ten.regPower_second
#check Strauss.Ten.regPower_third
#print axioms Strauss.Ten.regPower_third

-- Strauss.Ten.RegBounds
#check Strauss.Ten.regBase_comp
#print axioms Strauss.Ten.regBase_comp
#check Strauss.Ten.regBase_bound
#print axioms Strauss.Ten.regBase_bound
#check Strauss.Ten.reg_scale_eq
#print axioms Strauss.Ten.reg_scale_eq
#check Strauss.Ten.reg_monomial
#print axioms Strauss.Ten.reg_monomial
#check Strauss.Ten.regConst
#print axioms Strauss.Ten.regConst
#check Strauss.Ten.regConst_pos
#print axioms Strauss.Ten.regConst_pos
#check Strauss.Ten.regPower_bound
#print axioms Strauss.Ten.regPower_bound

-- Strauss.Ten.RegUniform
#check Strauss.Ten.regBound
#print axioms Strauss.Ten.regBound
#check Strauss.Ten.regBound_pos
#print axioms Strauss.Ten.regBound_pos
#check Strauss.Ten.regPower_lower
#print axioms Strauss.Ten.regPower_lower
#check Strauss.Ten.regPower_strict_lower
#print axioms Strauss.Ten.regPower_strict_lower
#check Strauss.Ten.regPower_top_sq
#print axioms Strauss.Ten.regPower_top_sq
#check Strauss.Ten.regPower_value
#print axioms Strauss.Ten.regPower_value

-- Strauss.Ten.HolderFactors
#check Strauss.Ten.sum_deriv_fractions
#print axioms Strauss.Ten.sum_deriv_fractions
#check Strauss.Ten.holder_deriv_indices
#print axioms Strauss.Ten.holder_deriv_indices
#check Strauss.Ten.eLpNorm_deriv_factor
#print axioms Strauss.Ten.eLpNorm_deriv_factor
#check Strauss.Ten.holder_deriv_product
#print axioms Strauss.Ten.holder_deriv_product
#check Strauss.Ten.deriv_factor_product_le
#print axioms Strauss.Ten.deriv_factor_product_le
#check Strauss.Ten.deriv_prod_sq_integral
#print axioms Strauss.Ten.deriv_prod_sq_integral
#check Strauss.Ten.deriv_prod_interpolation
#print axioms Strauss.Ten.deriv_prod_interpolation

-- Strauss.Ten.RegAtom
#check Strauss.Ten.regTerm
#print axioms Strauss.Ten.regTerm
#check Strauss.Ten.regTerm_sum
#print axioms Strauss.Ten.regTerm_sum
#check Strauss.Ten.regTerm_of_full
#print axioms Strauss.Ten.regTerm_of_full
#check Strauss.Ten.regPower_expansion
#print axioms Strauss.Ten.regPower_expansion
#check Strauss.Ten.regTerm_sq_top
#print axioms Strauss.Ten.regTerm_sq_top
#check Strauss.Ten.regTerm_sq_lower
#print axioms Strauss.Ten.regTerm_sq_lower

-- Strauss.Ten.RegSum
#check Strauss.Ten.continuous_regTerm
#print axioms Strauss.Ten.continuous_regTerm
#check Strauss.Ten.lintegral_scaled_bound
#print axioms Strauss.Ten.lintegral_scaled_bound
#check Strauss.Ten.regTerm_integral
#print axioms Strauss.Ten.regTerm_integral
#check Strauss.Ten.integral_sq_finite_sum
#print axioms Strauss.Ten.integral_sq_finite_sum
#check Strauss.Ten.regPower_deriv_integral
#print axioms Strauss.Ten.regPower_deriv_integral

-- Strauss.Ten.RegWeight
#check Strauss.Ten.weight_sq_nat_le
#print axioms Strauss.Ten.weight_sq_nat_le
#check Strauss.Ten.eHsSq_nat_schwartz
#print axioms Strauss.Ten.eHsSq_nat_schwartz
#check Strauss.Ten.eHsSq_nat_line
#print axioms Strauss.Ten.eHsSq_nat_line
#check Strauss.Ten.line_sq_le
#print axioms Strauss.Ten.line_sq_le
#check Strauss.Ten.regPower_integral
#print axioms Strauss.Ten.regPower_integral
#check Strauss.Ten.regDatum
#print axioms Strauss.Ten.regDatum
#check Strauss.Ten.regDatum_apply
#print axioms Strauss.Ten.regDatum_apply
#check Strauss.Ten.regPower_sobolev
#print axioms Strauss.Ten.regPower_sobolev

-- Strauss.Ten.RegLimit
#check Strauss.Ten.mollifierScale_lt_one
#print axioms Strauss.Ten.mollifierScale_lt_one
#check Strauss.Ten.tendsto_regPower
#print axioms Strauss.Ten.tendsto_regPower
#check Strauss.Ten.regPower_error_sq
#print axioms Strauss.Ten.regPower_error_sq
#check Strauss.Ten.tendsto_regDatum
#print axioms Strauss.Ten.tendsto_regDatum

-- Strauss.Ten.HsFatou
#check Strauss.Ten.hsDensity
#print axioms Strauss.Ten.hsDensity
#check Strauss.Ten.aesm_hsDensity
#print axioms Strauss.Ten.aesm_hsDensity
#check Strauss.Ten.eHsSq_eq_density
#print axioms Strauss.Ten.eHsSq_eq_density
#check Strauss.Ten.fourier_ae_subsequence
#print axioms Strauss.Ten.fourier_ae_subsequence
#check Strauss.Ten.eHsSq_fatou
#print axioms Strauss.Ten.eHsSq_fatou
#check Strauss.Ten.memHs_of_uniform_eHsSq
#print axioms Strauss.Ten.memHs_of_uniform_eHsSq

-- Strauss.Ten.Normalized
#check Strauss.Ten.scalar_integer
#print axioms Strauss.Ten.scalar_integer
#check Strauss.Ten.scalar_normalized
#print axioms Strauss.Ten.scalar_normalized

-- Strauss.Ten.Rescale
#check Strauss.Ten.eHsSq_real_smul
#print axioms Strauss.Ten.eHsSq_real_smul
#check Strauss.Ten.lineMax
#print axioms Strauss.Ten.lineMax
#check Strauss.Ten.lineMax_nonneg
#print axioms Strauss.Ten.lineMax_nonneg
#check Strauss.Ten.lineMax_spec
#print axioms Strauss.Ten.lineMax_spec
#check Strauss.Ten.abs_le_lineMax
#print axioms Strauss.Ten.abs_le_lineMax
#check Strauss.Ten.lineUnit
#print axioms Strauss.Ten.lineUnit
#check Strauss.Ten.contDiff_lineUnit
#print axioms Strauss.Ten.contDiff_lineUnit
#check Strauss.Ten.compact_lineUnit
#print axioms Strauss.Ten.compact_lineUnit
#check Strauss.Ten.lineUnit_bound
#print axioms Strauss.Ten.lineUnit_bound
#check Strauss.Ten.lineUnit_recover
#print axioms Strauss.Ten.lineUnit_recover
#check Strauss.Ten.lineData_rescale
#print axioms Strauss.Ten.lineData_rescale
#check Strauss.Ten.linePower_rescale
#print axioms Strauss.Ten.linePower_rescale
#check Strauss.Ten.scale_power_eq
#print axioms Strauss.Ten.scale_power_eq
#check Strauss.Ten.scalar_smooth
#print axioms Strauss.Ten.scalar_smooth

-- Strauss.Ten.HsNorm
#check Strauss.Ten.hsLift
#print axioms Strauss.Ten.hsLift
#check Strauss.Ten.hsLift_ae
#print axioms Strauss.Ten.hsLift_ae
#check Strauss.Ten.hsLift_sq
#print axioms Strauss.Ten.hsLift_sq
#check Strauss.Ten.hsNorm
#print axioms Strauss.Ten.hsNorm
#check Strauss.Ten.hsNorm_nonneg
#print axioms Strauss.Ten.hsNorm_nonneg
#check Strauss.Ten.hsNorm_eq
#print axioms Strauss.Ten.hsNorm_eq
#check Strauss.Ten.ofReal_hsNorm_sq
#print axioms Strauss.Ten.ofReal_hsNorm_sq
#check Strauss.Ten.norm_le_hsNorm
#print axioms Strauss.Ten.norm_le_hsNorm
#check Strauss.Ten.memHs_sub
#print axioms Strauss.Ten.memHs_sub
#check Strauss.Ten.hsLift_sub
#print axioms Strauss.Ten.hsLift_sub
#check Strauss.Ten.hsNorm_sub
#print axioms Strauss.Ten.hsNorm_sub
#check Strauss.Ten.tendsto_hsLift
#print axioms Strauss.Ten.tendsto_hsLift
#check Strauss.Ten.tendsto_hsNorm
#print axioms Strauss.Ten.tendsto_hsNorm
#check Strauss.Ten.tendsto_L2_of_hsNorm
#print axioms Strauss.Ten.tendsto_L2_of_hsNorm

-- Strauss.Ten.HsDense
#check Strauss.Ten.besselImage
#print axioms Strauss.Ten.besselImage
#check Strauss.Ten.besselImage_ae
#print axioms Strauss.Ten.besselImage_ae
#check Strauss.Ten.dense_besselImage
#print axioms Strauss.Ten.dense_besselImage
#check Strauss.Ten.unscaled_memLp
#print axioms Strauss.Ten.unscaled_memLp
#check Strauss.Ten.hsNorm_approx_le
#print axioms Strauss.Ten.hsNorm_approx_le
#check Strauss.Ten.exists_compact_hs_approx
#print axioms Strauss.Ten.exists_compact_hs_approx

-- Strauss.Ten.HsReal
#check Strauss.Ten.memHs_add
#print axioms Strauss.Ten.memHs_add
#check Strauss.Ten.hsLift_add
#print axioms Strauss.Ten.hsLift_add
#check Strauss.Ten.hsNorm_add_le
#print axioms Strauss.Ten.hsNorm_add_le
#check Strauss.Ten.hsNorm_real_smul
#print axioms Strauss.Ten.hsNorm_real_smul
#check Strauss.Ten.fourier_conjSchwartz
#print axioms Strauss.Ten.fourier_conjSchwartz
#check Strauss.Ten.hsNorm_conjSchwartz
#print axioms Strauss.Ten.hsNorm_conjSchwartz
#check Strauss.Ten.lpRe
#print axioms Strauss.Ten.lpRe
#check Strauss.Ten.lpRe_ae
#print axioms Strauss.Ten.lpRe_ae
#check Strauss.Ten.lpRe_schwartz
#print axioms Strauss.Ten.lpRe_schwartz
#check Strauss.Ten.hsNorm_lpRe_schwartz
#print axioms Strauss.Ten.hsNorm_lpRe_schwartz

-- Strauss.Ten.RealDense
#check Strauss.Ten.lpRe_schwartz_eq
#print axioms Strauss.Ten.lpRe_schwartz_eq
#check Strauss.Ten.eHsSq_lpRe_le
#print axioms Strauss.Ten.eHsSq_lpRe_le
#check Strauss.Ten.hsNorm_lpRe_le
#print axioms Strauss.Ten.hsNorm_lpRe_le
#check Strauss.Ten.complexL2
#print axioms Strauss.Ten.complexL2
#check Strauss.Ten.complexL2_ae
#print axioms Strauss.Ten.complexL2_ae
#check Strauss.Ten.lpRe_complexL2
#print axioms Strauss.Ten.lpRe_complexL2
#check Strauss.Ten.complexL2_congr
#print axioms Strauss.Ten.complexL2_congr
#check Strauss.Ten.complexL2_sub
#print axioms Strauss.Ten.complexL2_sub
#check Strauss.Ten.exists_real_hs_approx
#print axioms Strauss.Ten.exists_real_hs_approx

-- Strauss.Ten.LineEmbedding
#check Strauss.Ten.lineEmbeddingConst
#print axioms Strauss.Ten.lineEmbeddingConst
#check Strauss.Ten.lineEmbeddingConst_nonneg
#print axioms Strauss.Ten.lineEmbeddingConst_nonneg
#check Strauss.Ten.line_bracket_memLp
#print axioms Strauss.Ten.line_bracket_memLp
#check Strauss.Ten.lineEmbeddingConst_eq
#print axioms Strauss.Ten.lineEmbeddingConst_eq
#check Strauss.Ten.line_fourier_L1
#print axioms Strauss.Ten.line_fourier_L1
#check Strauss.Ten.line_ae_bound
#print axioms Strauss.Ten.line_ae_bound
#check Strauss.Ten.line_embedding
#print axioms Strauss.Ten.line_embedding

-- Strauss.Ten.LineConvergence
#check Strauss.Ten.lineMax_ae
#print axioms Strauss.Ten.lineMax_ae
#check Strauss.Ten.lineMax_sub_le
#print axioms Strauss.Ten.lineMax_sub_le
#check Strauss.Ten.tendsto_lineMax_sub
#print axioms Strauss.Ten.tendsto_lineMax_sub
#check Strauss.Ten.tendsto_lineMax
#print axioms Strauss.Ten.tendsto_lineMax
#check Strauss.Ten.line_power_memLp
#print axioms Strauss.Ten.line_power_memLp
#check Strauss.Ten.line_power_norm_sub_le
#print axioms Strauss.Ten.line_power_norm_sub_le
#check Strauss.Ten.tendsto_line_power
#print axioms Strauss.Ten.tendsto_line_power

-- Strauss.Ten.ScalarDirect
#check Strauss.Ten.complexL2_smooth
#print axioms Strauss.Ten.complexL2_smooth
#check Strauss.Ten.complexL2_power_smooth
#print axioms Strauss.Ten.complexL2_power_smooth
#check Strauss.Ten.hsNorm_bound_of_sq
#print axioms Strauss.Ten.hsNorm_bound_of_sq
#check Strauss.Ten.scalar_direct_sq
#print axioms Strauss.Ten.scalar_direct_sq
#check Strauss.Ten.scalar_direct
#print axioms Strauss.Ten.scalar_direct

-- Strauss.Ten.FreqYoung
#check Strauss.Ten.sliceFactor
#print axioms Strauss.Ten.sliceFactor
#check Strauss.Ten.sliceFactor_pos
#print axioms Strauss.Ten.sliceFactor_pos
#check Strauss.Ten.freqKernel
#print axioms Strauss.Ten.freqKernel
#check Strauss.Ten.freqKernel_pos
#print axioms Strauss.Ten.freqKernel_pos
#check Strauss.Ten.dyadic_mul_sliceFactor
#print axioms Strauss.Ten.dyadic_mul_sliceFactor
#check Strauss.Ten.summable_freqKernel
#print axioms Strauss.Ten.summable_freqKernel
#check Strauss.Ten.freqConst
#print axioms Strauss.Ten.freqConst
#check Strauss.Ten.freqConst_pos
#print axioms Strauss.Ten.freqConst_pos
#check Strauss.Ten.extendFreq
#print axioms Strauss.Ten.extendFreq
#check Strauss.Ten.extendFreq_nat
#print axioms Strauss.Ten.extendFreq_nat
#check Strauss.Ten.tsum_extendFreq
#print axioms Strauss.Ten.tsum_extendFreq
#check Strauss.Ten.freqSum
#print axioms Strauss.Ten.freqSum
#check Strauss.Ten.freqSum_sq_le
#print axioms Strauss.Ten.freqSum_sq_le

-- Strauss.Ten.FreqMixed
#check Strauss.Ten.eFreqNorm
#print axioms Strauss.Ten.eFreqNorm
#check Strauss.Ten.eFreqNorm_sq
#print axioms Strauss.Ten.eFreqNorm_sq
#check Strauss.Ten.eFreqNorm_sq_lp
#print axioms Strauss.Ten.eFreqNorm_sq_lp
#check Strauss.Ten.freqSum_lqNorm_le
#print axioms Strauss.Ten.freqSum_lqNorm_le
#check Strauss.Ten.freqSum_slice_eq
#print axioms Strauss.Ten.freqSum_slice_eq
#check Strauss.Ten.eFreqNorm_slice_le
#print axioms Strauss.Ten.eFreqNorm_slice_le
#check Strauss.Ten.measurable_eFreqNorm
#print axioms Strauss.Ten.measurable_eFreqNorm
#check Strauss.Ten.mixed_eFreqNorm_le
#print axioms Strauss.Ten.mixed_eFreqNorm_le
#check Strauss.Ten.mixed_tsum_le
#print axioms Strauss.Ten.mixed_tsum_le
#check Strauss.Ten.mixed_slice_le
#print axioms Strauss.Ten.mixed_slice_le

-- Strauss.Ten.SliceCoord
#check Strauss.Ten.slicePoint
#print axioms Strauss.Ten.slicePoint
#check Strauss.Ten.slicePoint_same
#print axioms Strauss.Ten.slicePoint_same
#check Strauss.Ten.slicePoint_succAbove
#print axioms Strauss.Ten.slicePoint_succAbove
#check Strauss.Ten.slicePoint_add
#print axioms Strauss.Ten.slicePoint_add
#check Strauss.Ten.measurable_slicePoint
#print axioms Strauss.Ten.measurable_slicePoint
#check Strauss.Ten.lintegral_slicePoint
#print axioms Strauss.Ten.lintegral_slicePoint
#check Strauss.Ten.measurable_eLpNorm_slicePoint
#print axioms Strauss.Ten.measurable_eLpNorm_slicePoint
#check Strauss.Ten.eLpNorm_slicePoint
#print axioms Strauss.Ten.eLpNorm_slicePoint

-- Strauss.Ten.SliceOverlap
#check Strauss.Ten.finite_line_translates
#print axioms Strauss.Ten.finite_line_translates
#check Strauss.Ten.sum_translate_norm_le
#print axioms Strauss.Ten.sum_translate_norm_le
#check Strauss.Ten.overlap_line
#print axioms Strauss.Ten.overlap_line

-- Strauss.Ten.SliceMeasure
#check Strauss.Ten.SliceBase
#print axioms Strauss.Ten.SliceBase
#check Strauss.Ten.sliceMeasure
#print axioms Strauss.Ten.sliceMeasure
#check Strauss.Ten.eLpNorm_sliceMeasure
#print axioms Strauss.Ten.eLpNorm_sliceMeasure
#check Strauss.Ten.sliceMeasure_rpow
#print axioms Strauss.Ten.sliceMeasure_rpow
#check Strauss.Ten.measurable_eLpNorm_section
#print axioms Strauss.Ten.measurable_eLpNorm_section
#check Strauss.Ten.sliceNorm
#print axioms Strauss.Ten.sliceNorm
#check Strauss.Ten.sliceWindow
#print axioms Strauss.Ten.sliceWindow
#check Strauss.Ten.spatialWindow
#print axioms Strauss.Ten.spatialWindow
#check Strauss.Ten.measurable_spatialWindow
#print axioms Strauss.Ten.measurable_spatialWindow
#check Strauss.Ten.measurable_sliceWindow
#print axioms Strauss.Ten.measurable_sliceWindow
#check Strauss.Ten.sliceWindow_eq
#print axioms Strauss.Ten.sliceWindow_eq
#check Strauss.Ten.sliceNorm_window_eq
#print axioms Strauss.Ten.sliceNorm_window_eq
#check Strauss.Ten.sliceNorm_window_bound
#print axioms Strauss.Ten.sliceNorm_window_bound
#check Strauss.Ten.sliceMeasure_sigmaFinite
#print axioms Strauss.Ten.sliceMeasure_sigmaFinite

-- Strauss.Ten.SliceJet
#check Strauss.Ten.slicePoint_affine
#print axioms Strauss.Ten.slicePoint_affine
#check Strauss.Ten.contDiff_slicePoint
#print axioms Strauss.Ten.contDiff_slicePoint
#check Strauss.Ten.hasDerivAt_slicePoint
#print axioms Strauss.Ten.hasDerivAt_slicePoint
#check Strauss.Ten.axisJet
#print axioms Strauss.Ten.axisJet
#check Strauss.Ten.iteratedDeriv_slicePoint
#print axioms Strauss.Ten.iteratedDeriv_slicePoint
#check Strauss.Ten.compact_sliceWindow
#print axioms Strauss.Ten.compact_sliceWindow
#check Strauss.Ten.contDiff_sliceWindow
#print axioms Strauss.Ten.contDiff_sliceWindow
#check Strauss.Ten.sliceTest
#print axioms Strauss.Ten.sliceTest
#check Strauss.Ten.sliceTest_apply
#print axioms Strauss.Ten.sliceTest_apply
#check Strauss.Ten.compact_cutoff_deriv
#print axioms Strauss.Ten.compact_cutoff_deriv
#check Strauss.Ten.iteratedDeriv_sliceWindow
#print axioms Strauss.Ten.iteratedDeriv_sliceWindow

-- Strauss.Ten.SliceBounds
#check Strauss.Ten.sliceNorm_eq
#print axioms Strauss.Ten.sliceNorm_eq
#check Strauss.Ten.measurable_sliceWindow_deriv
#print axioms Strauss.Ten.measurable_sliceWindow_deriv
#check Strauss.Ten.sliceNorm_deriv_le
#print axioms Strauss.Ten.sliceNorm_deriv_le
#check Strauss.Ten.dyadic_nat_mono
#print axioms Strauss.Ten.dyadic_nat_mono
#check Strauss.Ten.eLpNorm_schwartz
#print axioms Strauss.Ten.eLpNorm_schwartz
#check Strauss.Ten.axisJet_bound
#print axioms Strauss.Ten.axisJet_bound
#check Strauss.Ten.sliceNorm_deriv_block
#print axioms Strauss.Ten.sliceNorm_deriv_block

-- Strauss.Ten.ReverseLine
#check Strauss.Ten.smoothBlock_lp
#print axioms Strauss.Ten.smoothBlock_lp
#check Strauss.Ten.norm_smoothBlock_le
#print axioms Strauss.Ten.norm_smoothBlock_le
#check Strauss.Ten.smoothBlock_deriv_comm
#print axioms Strauss.Ten.smoothBlock_deriv_comm
#check Strauss.Ten.innerRadius
#print axioms Strauss.Ten.innerRadius
#check Strauss.Ten.innerRadius_pos
#print axioms Strauss.Ten.innerRadius_pos
#check Strauss.Ten.annulus_succ
#print axioms Strauss.Ten.annulus_succ
#check Strauss.Ten.innerRadius_ratio
#print axioms Strauss.Ten.innerRadius_ratio
#check Strauss.Ten.reverse_lp_line
#print axioms Strauss.Ten.reverse_lp_line

-- Strauss.Ten.ReverseBlock
#check Strauss.Ten.reverse_block_lp
#print axioms Strauss.Ten.reverse_block_lp
#check Strauss.Ten.reverse_line_block
#print axioms Strauss.Ten.reverse_line_block
#check Strauss.Ten.eLpNorm_lineLift
#print axioms Strauss.Ten.eLpNorm_lineLift
#check Strauss.Ten.eLpNorm_lineLift_deriv
#print axioms Strauss.Ten.eLpNorm_lineLift_deriv
#check Strauss.Ten.lineBlockNorm
#print axioms Strauss.Ten.lineBlockNorm
#check Strauss.Ten.lineBlockNorm_le
#print axioms Strauss.Ten.lineBlockNorm_le
#check Strauss.Ten.lineBlockNorm_high
#print axioms Strauss.Ten.lineBlockNorm_high

-- Strauss.Ten.LpRebuild
#check Strauss.Ten.integral_radialKernel
#print axioms Strauss.Ten.integral_radialKernel
#check Strauss.Ten.radialApprox
#print axioms Strauss.Ten.radialApprox
#check Strauss.Ten.fourier_radialApprox
#print axioms Strauss.Ten.fourier_radialApprox
#check Strauss.Ten.sum_distribBlock_radial
#print axioms Strauss.Ten.sum_distribBlock_radial
#check Strauss.Ten.sum_blockLp_radial
#print axioms Strauss.Ten.sum_blockLp_radial
#check Strauss.Ten.tendsto_sum_blockLp
#print axioms Strauss.Ten.tendsto_sum_blockLp
#check Strauss.Ten.tendsto_sum_smooth_lp
#print axioms Strauss.Ten.tendsto_sum_smooth_lp

-- Strauss.Ten.SliceMeas
#check Strauss.Ten.measurable_param_transform
#print axioms Strauss.Ten.measurable_param_transform
#check Strauss.Ten.measurable_param_fourier
#print axioms Strauss.Ten.measurable_param_fourier
#check Strauss.Ten.measurable_param_block
#print axioms Strauss.Ten.measurable_param_block
#check Strauss.Ten.sliceBlockNorm
#print axioms Strauss.Ten.sliceBlockNorm
#check Strauss.Ten.sliceBesov
#print axioms Strauss.Ten.sliceBesov
#check Strauss.Ten.measurable_sliceBesov
#print axioms Strauss.Ten.measurable_sliceBesov

-- Strauss.Ten.SliceBlock
#check Strauss.Ten.sliceBlockNorm_mono
#print axioms Strauss.Ten.sliceBlockNorm_mono
#check Strauss.Ten.sliceBlockNorm_low
#print axioms Strauss.Ten.sliceBlockNorm_low
#check Strauss.Ten.sliceBlockNorm_high
#print axioms Strauss.Ten.sliceBlockNorm_high
#check Strauss.Ten.sliceBlock_bound
#print axioms Strauss.Ten.sliceBlock_bound
#check Strauss.Ten.measurable_sliceBlockNorm
#print axioms Strauss.Ten.measurable_sliceBlockNorm

-- Strauss.Ten.SliceSum
#check Strauss.Ten.sliceTestLinear
#print axioms Strauss.Ten.sliceTestLinear
#check Strauss.Ten.sliceProjection
#print axioms Strauss.Ten.sliceProjection
#check Strauss.Ten.sliceBlockNorm_eq
#print axioms Strauss.Ten.sliceBlockNorm_eq
#check Strauss.Ten.sliceBlockTotal
#print axioms Strauss.Ten.sliceBlockTotal
#check Strauss.Ten.sliceBlockTotal_add
#print axioms Strauss.Ten.sliceBlockTotal_add
#check Strauss.Ten.sliceBlockTotal_sum
#print axioms Strauss.Ten.sliceBlockTotal_sum
#check Strauss.Ten.tendsto_smooth_remainder
#print axioms Strauss.Ten.tendsto_smooth_remainder
#check Strauss.Ten.sliceBlockTotal_tsum
#print axioms Strauss.Ten.sliceBlockTotal_tsum

-- Strauss.Ten.CoordinateSlice
#check Strauss.Ten.smoothLpFamily
#print axioms Strauss.Ten.smoothLpFamily
#check Strauss.Ten.distribBlock_smoothFamily
#print axioms Strauss.Ten.distribBlock_smoothFamily
#check Strauss.Ten.smoothBesov
#print axioms Strauss.Ten.smoothBesov
#check Strauss.Ten.smoothBesov_sq
#print axioms Strauss.Ten.smoothBesov_sq
#check Strauss.Ten.memBesov_iff_freq
#print axioms Strauss.Ten.memBesov_iff_freq
#check Strauss.Ten.memBesov_smooth_iff
#print axioms Strauss.Ten.memBesov_smooth_iff
#check Strauss.Ten.sliceBesov_eq
#print axioms Strauss.Ten.sliceBesov_eq
#check Strauss.Ten.sliceBlock_series
#print axioms Strauss.Ten.sliceBlock_series
#check Strauss.Ten.coordinate_slice
#print axioms Strauss.Ten.coordinate_slice
#check Strauss.Ten.coordinate_slice_integral
#print axioms Strauss.Ten.coordinate_slice_integral

-- Strauss.Ten.SmoothDecay
#check Strauss.Ten.reverse_space_lp
#print axioms Strauss.Ten.reverse_space_lp
#check Strauss.Ten.dyadic_decay_of_succ
#print axioms Strauss.Ten.dyadic_decay_of_succ
#check Strauss.Ten.smoothLpFamily_deriv
#print axioms Strauss.Ten.smoothLpFamily_deriv
#check Strauss.Ten.norm_smoothLpFamily
#print axioms Strauss.Ten.norm_smoothLpFamily
#check Strauss.Ten.norm_smoothBlock_decay
#print axioms Strauss.Ten.norm_smoothBlock_decay
#check Strauss.Ten.mem_weightedFamily_of_decay
#print axioms Strauss.Ten.mem_weightedFamily_of_decay
#check Strauss.Ten.memBesov_smooth
#print axioms Strauss.Ten.memBesov_smooth
#check Strauss.Ten.smoothBesov_lt_top
#print axioms Strauss.Ten.smoothBesov_lt_top

-- Strauss.Ten.DiffCube
#check Strauss.Ten.fwdDiff_segment
#print axioms Strauss.Ten.fwdDiff_segment
#check Strauss.Ten.higherDiff_schwartz_succ
#print axioms Strauss.Ten.higherDiff_schwartz_succ
#check Strauss.Ten.higherDiff_segment
#print axioms Strauss.Ten.higherDiff_segment
#check Strauss.Ten.fourthDiff_cube
#print axioms Strauss.Ten.fourthDiff_cube
#check Strauss.Ten.iterated_fwd_comm
#print axioms Strauss.Ten.iterated_fwd_comm
#check Strauss.Ten.eLpNorm_fwd_schwartz
#print axioms Strauss.Ten.eLpNorm_fwd_schwartz
#check Strauss.Ten.eLpNorm_higher_schwartz
#print axioms Strauss.Ten.eLpNorm_higher_schwartz

-- Strauss.Ten.DiffLp
#check Strauss.Ten.diffLp
#print axioms Strauss.Ten.diffLp
#check Strauss.Ten.diffLp_succ
#print axioms Strauss.Ten.diffLp_succ
#check Strauss.Ten.diffLp_ae
#print axioms Strauss.Ten.diffLp_ae
#check Strauss.Ten.diffLp_ae_of_eq
#print axioms Strauss.Ten.diffLp_ae_of_eq
#check Strauss.Ten.eNorm_diffLp
#print axioms Strauss.Ten.eNorm_diffLp
#check Strauss.Ten.eNorm_diffLp_crude
#print axioms Strauss.Ten.eNorm_diffLp_crude
#check Strauss.Ten.eNorm_diffLp_smooth
#print axioms Strauss.Ten.eNorm_diffLp_smooth
#check Strauss.Ten.eNorm_diffLp_tsum
#print axioms Strauss.Ten.eNorm_diffLp_tsum

-- Strauss.Ten.DiffBernstein
#check Strauss.Ten.extend_block_estimate
#print axioms Strauss.Ten.extend_block_estimate
#check Strauss.Ten.diffLp_block_sharp
#print axioms Strauss.Ten.diffLp_block_sharp
#check Strauss.Ten.diffLp_block_min
#print axioms Strauss.Ten.diffLp_block_min

-- Strauss.Ten.StepCompare
#check Strauss.Ten.stepShell
#print axioms Strauss.Ten.stepShell
#check Strauss.Ten.stepShell_pos
#print axioms Strauss.Ten.stepShell_pos
#check Strauss.Ten.stepShell_weight
#print axioms Strauss.Ten.stepShell_weight
#check Strauss.Ten.stepShell_fourth
#print axioms Strauss.Ten.stepShell_fourth
#check Strauss.Ten.stepShell_min
#print axioms Strauss.Ten.stepShell_min
#check Strauss.Ten.stepShell_diffLp
#print axioms Strauss.Ten.stepShell_diffLp

-- Strauss.Ten.StepMassDyadic
#check Strauss.Ten.stepShell_cover
#print axioms Strauss.Ten.stepShell_cover
#check Strauss.Ten.stepShell_mass
#print axioms Strauss.Ten.stepShell_mass
#check Strauss.Ten.weight_fourth_split
#print axioms Strauss.Ten.weight_fourth_split
#check Strauss.Ten.integrate_stepShell
#print axioms Strauss.Ten.integrate_stepShell

-- Strauss.Ten.BlockSum
#check Strauss.Ten.lpBesov
#print axioms Strauss.Ten.lpBesov
#check Strauss.Ten.lpBesov_sq
#print axioms Strauss.Ten.lpBesov_sq
#check Strauss.Ten.memBesov_lp_iff_norm
#print axioms Strauss.Ten.memBesov_lp_iff_norm
#check Strauss.Ten.lpBesov_smooth
#print axioms Strauss.Ten.lpBesov_smooth
#check Strauss.Ten.blockSum_axis
#print axioms Strauss.Ten.blockSum_axis
#check Strauss.Ten.lineDifferenceSq
#print axioms Strauss.Ten.lineDifferenceSq
#check Strauss.Ten.line_diffLp
#print axioms Strauss.Ten.line_diffLp
#check Strauss.Ten.blockSum_line
#print axioms Strauss.Ten.blockSum_line
#check Strauss.Ten.blockSum
#print axioms Strauss.Ten.blockSum

-- Strauss.Ten.LpEmbed
#check Strauss.Ten.ae_eq_of_distrib_eq
#print axioms Strauss.Ten.ae_eq_of_distrib_eq
#check Strauss.Ten.eFreqNorm_of_mem
#print axioms Strauss.Ten.eFreqNorm_of_mem
#check Strauss.Ten.weighted_block_sum
#print axioms Strauss.Ten.weighted_block_sum
#check Strauss.Ten.eLpNorm_distrib_sum
#print axioms Strauss.Ten.eLpNorm_distrib_sum
#check Strauss.Ten.lpBesov_self
#print axioms Strauss.Ten.lpBesov_self
#check Strauss.Ten.lpBesov_gain
#print axioms Strauss.Ten.lpBesov_gain
#check Strauss.Ten.lpBesov_line_top
#print axioms Strauss.Ten.lpBesov_line_top

-- Strauss.Ten.LocalSupport
#check Strauss.Ten.fourth_congr_steps
#print axioms Strauss.Ten.fourth_congr_steps
#check Strauss.Ten.fourth_step_bounds
#print axioms Strauss.Ten.fourth_step_bounds
#check Strauss.Ten.fourth_support
#print axioms Strauss.Ten.fourth_support
#check Strauss.Ten.intervalFactor
#print axioms Strauss.Ten.intervalFactor
#check Strauss.Ten.intervalFactor_ne_top
#print axioms Strauss.Ten.intervalFactor_ne_top
#check Strauss.Ten.eLpNorm_two_interval
#print axioms Strauss.Ten.eLpNorm_two_interval
#check Strauss.Ten.local_base_two
#print axioms Strauss.Ten.local_base_two
#check Strauss.Ten.local_difference_two
#print axioms Strauss.Ten.local_difference_two

-- Strauss.Ten.LineTerms
#check Strauss.Ten.lineDifferenceSq_congr
#print axioms Strauss.Ten.lineDifferenceSq_congr
#check Strauss.Ten.eLpNorm_two_sq
#print axioms Strauss.Ten.eLpNorm_two_sq
#check Strauss.Ten.lineDifferenceSq_physical
#print axioms Strauss.Ten.lineDifferenceSq_physical
#check Strauss.Ten.fourthEnergy_line_eq
#print axioms Strauss.Ten.fourthEnergy_line_eq
#check Strauss.Ten.eLpNorm_line_rep
#print axioms Strauss.Ten.eLpNorm_line_rep
#check Strauss.Ten.lineLift_rep
#print axioms Strauss.Ten.lineLift_rep
#check Strauss.Ten.local_line_top
#print axioms Strauss.Ten.local_line_top
#check Strauss.Ten.local_line_memLp_two
#print axioms Strauss.Ten.local_line_memLp_two

-- Strauss.Ten.LocalHs
#check Strauss.Ten.local_line_fourth
#print axioms Strauss.Ten.local_line_fourth
#check Strauss.Ten.local_line_hs
#print axioms Strauss.Ten.local_line_hs
#check Strauss.Ten.smooth_line_top
#print axioms Strauss.Ten.smooth_line_top
#check Strauss.Ten.smooth_line_hs
#print axioms Strauss.Ten.smooth_line_hs

-- Strauss.Ten.PowerLine
#check Strauss.Ten.RealValued
#print axioms Strauss.Ten.RealValued
#check Strauss.Ten.RealValued.ofReal_re
#print axioms Strauss.Ten.RealValued.ofReal_re
#check Strauss.Ten.powerValue
#print axioms Strauss.Ten.powerValue
#check Strauss.Ten.powerValue_real
#print axioms Strauss.Ten.powerValue_real
#check Strauss.Ten.powerValue_continuous
#print axioms Strauss.Ten.powerValue_continuous
#check Strauss.Ten.RealValued.eLpNorm_re
#print axioms Strauss.Ten.RealValued.eLpNorm_re
#check Strauss.Ten.scalar_power_energy
#print axioms Strauss.Ten.scalar_power_energy

-- Strauss.Ten.LocalPower
#check Strauss.Ten.local_power_sq
#print axioms Strauss.Ten.local_power_sq
#check Strauss.Ten.lineEnergy
#print axioms Strauss.Ten.lineEnergy
#check Strauss.Ten.lineEnergy_eq
#print axioms Strauss.Ten.lineEnergy_eq
#check Strauss.Ten.local_power_energy
#print axioms Strauss.Ten.local_power_energy

-- Strauss.Ten.Window
#check Strauss.Ten.windowBump
#print axioms Strauss.Ten.windowBump
#check Strauss.Ten.window
#print axioms Strauss.Ten.window
#check Strauss.Ten.window_smooth
#print axioms Strauss.Ten.window_smooth
#check Strauss.Ten.window_compact
#print axioms Strauss.Ten.window_compact
#check Strauss.Ten.window_one
#print axioms Strauss.Ten.window_one
#check Strauss.Ten.window_support
#print axioms Strauss.Ten.window_support
#check Strauss.Ten.unitCell
#print axioms Strauss.Ten.unitCell
#check Strauss.Ten.localSlice
#print axioms Strauss.Ten.localSlice
#check Strauss.Ten.localSlice_apply
#print axioms Strauss.Ten.localSlice_apply
#check Strauss.Ten.localSlice_real
#print axioms Strauss.Ten.localSlice_real
#check Strauss.Ten.localSlice_support
#print axioms Strauss.Ten.localSlice_support
#check Strauss.Ten.localSlice_eq
#print axioms Strauss.Ten.localSlice_eq
#check Strauss.Ten.localSlice_fourth
#print axioms Strauss.Ten.localSlice_fourth

-- Strauss.Ten.Tile
#check Strauss.Ten.lintegral_unit_cells
#print axioms Strauss.Ten.lintegral_unit_cells
#check Strauss.Ten.lintegral_sliceMeasure
#print axioms Strauss.Ten.lintegral_sliceMeasure
#check Strauss.Ten.lintegral_slice_cells
#print axioms Strauss.Ten.lintegral_slice_cells
#check Strauss.Ten.lintegral_localized_eq
#print axioms Strauss.Ten.lintegral_localized_eq
#check Strauss.Ten.lintegral_localized_le
#print axioms Strauss.Ten.lintegral_localized_le
#check Strauss.Ten.localPower
#print axioms Strauss.Ten.localPower
#check Strauss.Ten.measurable_localPower
#print axioms Strauss.Ten.measurable_localPower
#check Strauss.Ten.power_cells
#print axioms Strauss.Ten.power_cells
#check Strauss.Ten.fourth_cells
#print axioms Strauss.Ten.fourth_cells

-- Strauss.Ten.SliceEnergy
#check Strauss.Ten.measurable_family_higherDiff
#print axioms Strauss.Ten.measurable_family_higherDiff
#check Strauss.Ten.lineStep
#print axioms Strauss.Ten.lineStep
#check Strauss.Ten.measurable_lineStep
#print axioms Strauss.Ten.measurable_lineStep
#check Strauss.Ten.slice_power_base_le
#print axioms Strauss.Ten.slice_power_base_le
#check Strauss.Ten.slice_power_fourth_le
#print axioms Strauss.Ten.slice_power_fourth_le
#check Strauss.Ten.spatialStep
#print axioms Strauss.Ten.spatialStep
#check Strauss.Ten.slice_power_steps_le
#print axioms Strauss.Ten.slice_power_steps_le
#check Strauss.Ten.slice_power_energy_le
#print axioms Strauss.Ten.slice_power_energy_le

-- Strauss.Ten.PowerHolder
#check Strauss.Ten.power_holder_indices
#print axioms Strauss.Ten.power_holder_indices
#check Strauss.Ten.holder_power_integral
#print axioms Strauss.Ten.holder_power_integral
#check Strauss.Ten.power_holder
#print axioms Strauss.Ten.power_holder

-- Strauss.Ten.SliceProduct
#check Strauss.Ten.slice_product_integral
#print axioms Strauss.Ten.slice_product_integral
#check Strauss.Ten.slice_product_energy
#print axioms Strauss.Ten.slice_product_energy

-- Strauss.Ten.PowerSmooth
#check Strauss.Ten.spaceEnergy
#print axioms Strauss.Ten.spaceEnergy
#check Strauss.Ten.spaceEnergy_eq
#print axioms Strauss.Ten.spaceEnergy_eq
#check Strauss.Ten.spaceEnergy_memLp
#print axioms Strauss.Ten.spaceEnergy_memLp
#check Strauss.Ten.power_smooth_energy
#print axioms Strauss.Ten.power_smooth_energy
#check Strauss.Ten.power_smooth
#print axioms Strauss.Ten.power_smooth

-- Strauss.Ten.PowerReal
#check Strauss.Ten.eRho0
#print axioms Strauss.Ten.eRho0
#check Strauss.Ten.eRho1
#print axioms Strauss.Ten.eRho1
#check Strauss.Ten.eRho0_gt
#print axioms Strauss.Ten.eRho0_gt
#check Strauss.Ten.eRho_lt
#print axioms Strauss.Ten.eRho_lt
#check Strauss.Ten.eRho1_gt
#print axioms Strauss.Ten.eRho1_gt
#check Strauss.Ten.eRho0_ne_top
#print axioms Strauss.Ten.eRho0_ne_top
#check Strauss.Ten.eRho1_ne_top
#print axioms Strauss.Ten.eRho1_ne_top
#check Strauss.Ten.toReal_eRho0
#print axioms Strauss.Ten.toReal_eRho0
#check Strauss.Ten.toReal_eRho1
#print axioms Strauss.Ten.toReal_eRho1
#check Strauss.Ten.ten_power_indices
#print axioms Strauss.Ten.ten_power_indices
#check Strauss.Ten.ten_power_smooth
#print axioms Strauss.Ten.ten_power_smooth
#check Strauss.Ten.fact_eRho0
#print axioms Strauss.Ten.fact_eRho0
#check Strauss.Ten.fact_eRho1
#print axioms Strauss.Ten.fact_eRho1

-- Strauss.Ten.FreqOverlap
#check Strauss.Ten.lowSum
#print axioms Strauss.Ten.lowSum
#check Strauss.Ten.lowSum_distrib
#print axioms Strauss.Ten.lowSum_distrib
#check Strauss.Ten.blockLp_separated
#print axioms Strauss.Ten.blockLp_separated
#check Strauss.Ten.blockLp_lowSum
#print axioms Strauss.Ten.blockLp_lowSum
#check Strauss.Ten.blockLp_sub_lowSum
#print axioms Strauss.Ten.blockLp_sub_lowSum
#check Strauss.Ten.near_sliceFactor
#print axioms Strauss.Ten.near_sliceFactor
#check Strauss.Ten.tailBlocks
#print axioms Strauss.Ten.tailBlocks
#check Strauss.Ten.blockLp_tail_le
#print axioms Strauss.Ten.blockLp_tail_le

-- Strauss.Ten.FreqTail
#check Strauss.Ten.blockSquare
#print axioms Strauss.Ten.blockSquare
#check Strauss.Ten.blockSquare_sum
#print axioms Strauss.Ten.blockSquare_sum
#check Strauss.Ten.tailBlocks_sq
#print axioms Strauss.Ten.tailBlocks_sq
#check Strauss.Ten.lowSum_error_sq
#print axioms Strauss.Ten.lowSum_error_sq
#check Strauss.Ten.tendsto_blockSquare_tail
#print axioms Strauss.Ten.tendsto_blockSquare_tail
#check Strauss.Ten.tendsto_enorm_of_sq
#print axioms Strauss.Ten.tendsto_enorm_of_sq
#check Strauss.Ten.tendsto_lowSum_error
#print axioms Strauss.Ten.tendsto_lowSum_error

-- Strauss.Ten.LowDeriv
#check Strauss.Ten.lowSum_derivatives
#print axioms Strauss.Ten.lowSum_derivatives
#check Strauss.Ten.lowSum_top
#print axioms Strauss.Ten.lowSum_top
#check Strauss.Ten.distribBlock_comm
#print axioms Strauss.Ten.distribBlock_comm
#check Strauss.Ten.lowSum_reproduce
#print axioms Strauss.Ten.lowSum_reproduce

-- Strauss.Ten.LowSmooth
#check Strauss.Ten.smooth_convolution_top
#print axioms Strauss.Ten.smooth_convolution_top
#check Strauss.Ten.lowSum_smooth
#print axioms Strauss.Ten.lowSum_smooth
#check Strauss.Ten.lowSum_congr
#print axioms Strauss.Ten.lowSum_congr

-- Strauss.Ten.AEReal
#check Strauss.Ten.AEReal
#print axioms Strauss.Ten.AEReal
#check Strauss.Ten.AEReal.congr
#print axioms Strauss.Ten.AEReal.congr
#check Strauss.Ten.AEReal.pointwise
#print axioms Strauss.Ten.AEReal.pointwise
#check Strauss.Ten.real_convolution
#print axioms Strauss.Ten.real_convolution
#check Strauss.Ten.lowSum_ae_convolution
#print axioms Strauss.Ten.lowSum_ae_convolution

-- Strauss.Ten.LowReal
#check Strauss.Ten.radialApprox_symm
#print axioms Strauss.Ten.radialApprox_symm
#check Strauss.Ten.radialApprox_real
#print axioms Strauss.Ten.radialApprox_real
#check Strauss.Ten.lowSum_real
#print axioms Strauss.Ten.lowSum_real
#check Strauss.Ten.lowSum_common
#print axioms Strauss.Ten.lowSum_common

-- Strauss.Ten.CutJet
#check Strauss.Ten.zeta
#print axioms Strauss.Ten.zeta
#check Strauss.Ten.zeta_one
#print axioms Strauss.Ten.zeta_one
#check Strauss.Ten.zeta_real
#print axioms Strauss.Ten.zeta_real
#check Strauss.Ten.zeta_compact
#print axioms Strauss.Ten.zeta_compact
#check Strauss.Ten.cutJet
#print axioms Strauss.Ten.cutJet
#check Strauss.Ten.cutJet_temperate
#print axioms Strauss.Ten.cutJet_temperate
#check Strauss.Ten.cutJet_compact
#print axioms Strauss.Ten.cutJet_compact
#check Strauss.Ten.cutJet_deriv
#print axioms Strauss.Ten.cutJet_deriv
#check Strauss.Ten.cutDistrib
#print axioms Strauss.Ten.cutDistrib
#check Strauss.Ten.cutDistrib_deriv
#print axioms Strauss.Ten.cutDistrib_deriv

-- Strauss.Ten.CutLp
#check Strauss.Ten.norm_cutJet_le
#print axioms Strauss.Ten.norm_cutJet_le
#check Strauss.Ten.cutJet_memLp
#print axioms Strauss.Ten.cutJet_memLp
#check Strauss.Ten.cutLp
#print axioms Strauss.Ten.cutLp
#check Strauss.Ten.cutLp_ae
#print axioms Strauss.Ten.cutLp_ae
#check Strauss.Ten.cutDistrib_lp
#print axioms Strauss.Ten.cutDistrib_lp
#check Strauss.Ten.norm_cutLp_le
#print axioms Strauss.Ten.norm_cutLp_le
#check Strauss.Ten.tendsto_radius
#print axioms Strauss.Ten.tendsto_radius
#check Strauss.Ten.tendsto_cutLp_pos
#print axioms Strauss.Ten.tendsto_cutLp_pos
#check Strauss.Ten.norm_zeta_le
#print axioms Strauss.Ten.norm_zeta_le
#check Strauss.Ten.cutJet_eventually
#print axioms Strauss.Ten.cutJet_eventually
#check Strauss.Ten.tendsto_cutLp_zero
#print axioms Strauss.Ten.tendsto_cutLp_zero

-- Strauss.Ten.CutDeriv
#check Strauss.Ten.DerivsLp
#print axioms Strauss.Ten.DerivsLp
#check Strauss.Ten.lowSum_derivsLp
#print axioms Strauss.Ten.lowSum_derivsLp
#check Strauss.Ten.DerivsLp.deriv
#print axioms Strauss.Ten.DerivsLp.deriv
#check Strauss.Ten.cutDistrib_limit
#print axioms Strauss.Ten.cutDistrib_limit
#check Strauss.Ten.cutDistrib_error
#print axioms Strauss.Ten.cutDistrib_error

-- Strauss.Ten.CutCompact
#check Strauss.Ten.compactApprox
#print axioms Strauss.Ten.compactApprox
#check Strauss.Ten.compactApprox_apply
#print axioms Strauss.Ten.compactApprox_apply
#check Strauss.Ten.compactApprox_support
#print axioms Strauss.Ten.compactApprox_support
#check Strauss.Ten.compactApprox_real
#print axioms Strauss.Ten.compactApprox_real
#check Strauss.Ten.compactApprox_lp
#print axioms Strauss.Ten.compactApprox_lp
#check Strauss.Ten.compactApprox_error
#print axioms Strauss.Ten.compactApprox_error
#check Strauss.Ten.compactApprox_laplacian_sq
#print axioms Strauss.Ten.compactApprox_laplacian_sq

-- Strauss.Ten.Annulus
#check Strauss.Ten.annulusQuotient
#print axioms Strauss.Ten.annulusQuotient
#check Strauss.Ten.annulusQuotient_zero
#print axioms Strauss.Ten.annulusQuotient_zero
#check Strauss.Ten.annulusQuotient_smooth
#print axioms Strauss.Ten.annulusQuotient_smooth
#check Strauss.Ten.annulusQuotient_compact
#print axioms Strauss.Ten.annulusQuotient_compact
#check Strauss.Ten.annulusSymbol
#print axioms Strauss.Ten.annulusSymbol
#check Strauss.Ten.annulusSymbol_apply
#print axioms Strauss.Ten.annulusSymbol_apply
#check Strauss.Ten.annulusKernel
#print axioms Strauss.Ten.annulusKernel
#check Strauss.Ten.annulusKernel_L1
#print axioms Strauss.Ten.annulusKernel_L1
#check Strauss.Ten.piece_one_scaled
#print axioms Strauss.Ten.piece_one_scaled
#check Strauss.Ten.fourier_annulusKernel
#print axioms Strauss.Ten.fourier_annulusKernel

-- Strauss.Ten.Biharmonic
#check Strauss.Ten.lapSymbol
#print axioms Strauss.Ten.lapSymbol
#check Strauss.Ten.lapSymbol_eq
#print axioms Strauss.Ten.lapSymbol_eq
#check Strauss.Ten.lapSymbol_temperate
#print axioms Strauss.Ten.lapSymbol_temperate
#check Strauss.Ten.laplacian_angular
#print axioms Strauss.Ten.laplacian_angular
#check Strauss.Ten.biharmonic_angular
#print axioms Strauss.Ten.biharmonic_angular
#check Strauss.Ten.dyadic_neg_four
#print axioms Strauss.Ten.dyadic_neg_four
#check Strauss.Ten.annulus_symbol_identity
#print axioms Strauss.Ten.annulus_symbol_identity
#check Strauss.Ten.block_from_biharmonic
#print axioms Strauss.Ten.block_from_biharmonic
#check Strauss.Ten.annulusBound
#print axioms Strauss.Ten.annulusBound
#check Strauss.Ten.annulusBound_nonneg
#print axioms Strauss.Ten.annulusBound_nonneg
#check Strauss.Ten.blockLp_biharmonic
#print axioms Strauss.Ten.blockLp_biharmonic
#check Strauss.Ten.norm_blockLp_biharmonic
#print axioms Strauss.Ten.norm_blockLp_biharmonic

-- Strauss.Ten.BesovFourth
#check Strauss.Ten.fourthTail
#print axioms Strauss.Ten.fourthTail
#check Strauss.Ten.fourthTail_sq
#print axioms Strauss.Ten.fourthTail_sq
#check Strauss.Ten.fourthTail_ne_top
#print axioms Strauss.Ten.fourthTail_ne_top
#check Strauss.Ten.blockSquare_zero_le
#print axioms Strauss.Ten.blockSquare_zero_le
#check Strauss.Ten.blockSquare_biharmonic
#print axioms Strauss.Ten.blockSquare_biharmonic
#check Strauss.Ten.lpBesov_biharmonic
#print axioms Strauss.Ten.lpBesov_biharmonic

-- Strauss.Ten.BesovCut
#check Strauss.Ten.lpBesov_add_le
#print axioms Strauss.Ten.lpBesov_add_le
#check Strauss.Ten.lpBesov_sub_rev
#print axioms Strauss.Ten.lpBesov_sub_rev
#check Strauss.Ten.lpBesov_sub_triangle
#print axioms Strauss.Ten.lpBesov_sub_triangle
#check Strauss.Ten.tendsto_besov_of_biharmonic
#print axioms Strauss.Ten.tendsto_besov_of_biharmonic
#check Strauss.Ten.tendsto_lowSum_cut
#print axioms Strauss.Ten.tendsto_lowSum_cut
#check Strauss.Ten.exists_common_cut
#print axioms Strauss.Ten.exists_common_cut

-- Strauss.Ten.BesovApprox
#check Strauss.Ten.tendsto_total_error
#print axioms Strauss.Ten.tendsto_total_error
#check Strauss.Ten.besov_common_approx
#print axioms Strauss.Ten.besov_common_approx
#check Strauss.Ten.tendsto_lpBesov_norm
#print axioms Strauss.Ten.tendsto_lpBesov_norm
#check Strauss.Ten.tendsto_smoothBesov
#print axioms Strauss.Ten.tendsto_smoothBesov
#check Strauss.Ten.tendsto_Lp_of_besov
#print axioms Strauss.Ten.tendsto_Lp_of_besov

-- Strauss.Ten.PowerValue
#check Strauss.Ten.powerValue_enorm
#print axioms Strauss.Ten.powerValue_enorm
#check Strauss.Ten.powerValue_sub_le
#print axioms Strauss.Ten.powerValue_sub_le

-- Strauss.Ten.PowerLp
#check Strauss.Ten.power_lp_le
#print axioms Strauss.Ten.power_lp_le
#check Strauss.Ten.power_mem_lp
#print axioms Strauss.Ten.power_mem_lp
#check Strauss.Ten.power_lp_sub_le
#print axioms Strauss.Ten.power_lp_sub_le

-- Strauss.Ten.PowerCont
#check Strauss.Ten.tendsto_power_L2
#print axioms Strauss.Ten.tendsto_power_L2
#check Strauss.Ten.tendsto_power_of_besov
#print axioms Strauss.Ten.tendsto_power_of_besov

-- Strauss.Ten.HsLiminf
#check Strauss.Ten.eHsNorm
#print axioms Strauss.Ten.eHsNorm
#check Strauss.Ten.eHsNorm_sq
#print axioms Strauss.Ten.eHsNorm_sq
#check Strauss.Ten.eHsNorm_toReal
#print axioms Strauss.Ten.eHsNorm_toReal
#check Strauss.Ten.eHsNorm_lt_top_iff
#print axioms Strauss.Ten.eHsNorm_lt_top_iff
#check Strauss.Ten.eHsNorm_liminf_subseq
#print axioms Strauss.Ten.eHsNorm_liminf_subseq
#check Strauss.Ten.eHsNorm_le_liminf
#print axioms Strauss.Ten.eHsNorm_le_liminf
#check Strauss.Ten.eHsNorm_fatou
#print axioms Strauss.Ten.eHsNorm_fatou

-- Strauss.Ten.PowerBesov
#check Strauss.Ten.tendsto_besov_product
#print axioms Strauss.Ten.tendsto_besov_product
#check Strauss.Ten.power_besov
#print axioms Strauss.Ten.power_besov

-- Strauss.Ten.PowerProduct
#check Strauss.Ten.ten_power_lp
#print axioms Strauss.Ten.ten_power_lp
#check Strauss.Ten.powerProduct
#print axioms Strauss.Ten.powerProduct

-- Strauss.Ten.BesovGain
#check Strauss.Ten.besov_bernstein_block
#print axioms Strauss.Ten.besov_bernstein_block
#check Strauss.Ten.lpBesov_bernstein
#print axioms Strauss.Ten.lpBesov_bernstein

-- Strauss.Ten.TenEmbed
#check Strauss.Ten.ten_loss
#print axioms Strauss.Ten.ten_loss
#check Strauss.Ten.ten_embed
#print axioms Strauss.Ten.ten_embed

-- Strauss.Ten.TimeKernel
#check Strauss.Ten.timeDecay
#print axioms Strauss.Ten.timeDecay
#check Strauss.Ten.time_margin
#print axioms Strauss.Ten.time_margin
#check Strauss.Ten.timeDecay_pos
#print axioms Strauss.Ten.timeDecay_pos
#check Strauss.Ten.timeKernel
#print axioms Strauss.Ten.timeKernel
#check Strauss.Ten.timeKernel_pos
#print axioms Strauss.Ten.timeKernel_pos
#check Strauss.Ten.continuous_timeKernel
#print axioms Strauss.Ten.continuous_timeKernel
#check Strauss.Ten.timeKernel_memLp
#print axioms Strauss.Ten.timeKernel_memLp
#check Strauss.Ten.timeKernel_endpoint
#print axioms Strauss.Ten.timeKernel_endpoint

-- Strauss.Ten.TimeYoung
#check Strauss.Ten.time_two_le
#print axioms Strauss.Ten.time_two_le
#check Strauss.Ten.time_young_indices
#print axioms Strauss.Ten.time_young_indices
#check Strauss.Ten.time_young
#print axioms Strauss.Ten.time_young

-- Strauss.Ten.Duhamel
#check Strauss.Ten.cosSymbol_eq
#print axioms Strauss.Ten.cosSymbol_eq
#check Strauss.Ten.sinSymbol_eq
#print axioms Strauss.Ten.sinSymbol_eq
#check Strauss.Ten.sinSymbol_zero
#print axioms Strauss.Ten.sinSymbol_zero
#check Strauss.Ten.wave_eq_propagators
#print axioms Strauss.Ten.wave_eq_propagators
#check Strauss.Ten.wave_zero_data_left
#print axioms Strauss.Ten.wave_zero_data_left
#check Strauss.Ten.continuous_wave_L2
#print axioms Strauss.Ten.continuous_wave_L2
#check Strauss.Ten.duhamel
#print axioms Strauss.Ten.duhamel
#check Strauss.Ten.duhamel_def
#print axioms Strauss.Ten.duhamel_def
#check Strauss.Ten.duhamel_wave
#print axioms Strauss.Ten.duhamel_wave
#check Strauss.Ten.duhamel_zero
#print axioms Strauss.Ten.duhamel_zero
#check Strauss.Ten.duhamel_congr
#print axioms Strauss.Ten.duhamel_congr
#check Strauss.Ten.duhamel_integrable
#print axioms Strauss.Ten.duhamel_integrable
#check Strauss.Ten.norm_duhamel_le
#print axioms Strauss.Ten.norm_duhamel_le
#check Strauss.Ten.continuousOn_duhamel
#print axioms Strauss.Ten.continuousOn_duhamel

-- Strauss.Ten.PolarJoin
#check Strauss.Ten.polar_axis
#print axioms Strauss.Ten.polar_axis
#check Strauss.Ten.polarJoin
#print axioms Strauss.Ten.polarJoin
#check Strauss.Ten.polarJoin_first
#print axioms Strauss.Ten.polarJoin_first
#check Strauss.Ten.polarJoin_sq
#print axioms Strauss.Ten.polarJoin_sq
#check Strauss.Ten.polarJoin_measurePreserving
#print axioms Strauss.Ten.polarJoin_measurePreserving
#check Strauss.Ten.Directions
#print axioms Strauss.Ten.Directions
#check Strauss.Ten.surface
#print axioms Strauss.Ten.surface
#check Strauss.Ten.polarJoin_norm
#print axioms Strauss.Ten.polarJoin_norm
#check Strauss.Ten.integral_polarJoin
#print axioms Strauss.Ten.integral_polarJoin

-- Strauss.Ten.PolarRay
#check Strauss.Ten.rayBall
#print axioms Strauss.Ten.rayBall
#check Strauss.Ten.rayBall_integrable
#print axioms Strauss.Ten.rayBall_integrable
#check Strauss.Ten.rayBall_smul
#print axioms Strauss.Ten.rayBall_smul
#check Strauss.Ten.radial_nine
#print axioms Strauss.Ten.radial_nine
#check Strauss.Ten.rayBall_polar
#print axioms Strauss.Ten.rayBall_polar
#check Strauss.Ten.rayBall_cylinder
#print axioms Strauss.Ten.rayBall_cylinder

-- Strauss.Ten.PolarPlane
#check Strauss.Ten.diskDensity
#print axioms Strauss.Ten.diskDensity
#check Strauss.Ten.diskDensity_integrable
#print axioms Strauss.Ten.diskDensity_integrable
#check Strauss.Ten.rayBall_disk
#print axioms Strauss.Ten.rayBall_disk
#check Strauss.Ten.disk_polar_apply
#print axioms Strauss.Ten.disk_polar_apply
#check Strauss.Ten.rayBall_plane
#print axioms Strauss.Ten.rayBall_plane
#check Strauss.Ten.sphere_angle
#print axioms Strauss.Ten.sphere_angle

-- Strauss.Ten.BesovGain

-- Strauss.Ten.TenEmbed

-- Strauss.Ten.TimeKernel

-- Strauss.Ten.TimeYoung

-- Strauss.Ten.Duhamel

-- Strauss.Ten.PolarJoin

-- Strauss.Ten.PolarRay

-- Strauss.Ten.PolarPlane

-- Strauss.Ten.Latitude
#check Strauss.Ten.latitude
#print axioms Strauss.Ten.latitude
#check Strauss.Ten.continuous_latitude
#print axioms Strauss.Ten.continuous_latitude
#check Strauss.Ten.latitude_cos
#print axioms Strauss.Ten.latitude_cos
#check Strauss.Ten.integral_cos_latitude
#print axioms Strauss.Ten.integral_cos_latitude
#check Strauss.Ten.sphere_latitude
#print axioms Strauss.Ten.sphere_latitude

-- Strauss.Ten.SphereOsc
#check Strauss.Ten.oscillation
#print axioms Strauss.Ten.oscillation
#check Strauss.Ten.continuous_oscillation
#print axioms Strauss.Ten.continuous_oscillation
#check Strauss.Ten.norm_oscillation
#print axioms Strauss.Ten.norm_oscillation
#check Strauss.Ten.sphere_oscillation_integrable
#print axioms Strauss.Ten.sphere_oscillation_integrable
#check Strauss.Ten.latitude_projection
#print axioms Strauss.Ten.latitude_projection
#check Strauss.Ten.sphere_oscillation
#print axioms Strauss.Ten.sphere_oscillation

-- Strauss.Ten.LatitudeJet
#check Strauss.Ten.latitudeProduct
#print axioms Strauss.Ten.latitudeProduct
#check Strauss.Ten.latitude_eqOn_product
#print axioms Strauss.Ten.latitude_eqOn_product
#check Strauss.Ten.latitude_eq_jet
#print axioms Strauss.Ten.latitude_eq_jet
#check Strauss.Ten.latitude_hasDeriv
#print axioms Strauss.Ten.latitude_hasDeriv
#check Strauss.Ten.latitude_extension
#print axioms Strauss.Ten.latitude_extension
#check Strauss.Ten.latitude_four
#print axioms Strauss.Ten.latitude_four

-- Strauss.Ten.LatitudeBound
#check Strauss.Ten.endpointWeight
#print axioms Strauss.Ten.endpointWeight
#check Strauss.Ten.latitude_four_bound
#print axioms Strauss.Ten.latitude_four_bound
#check Strauss.Ten.intervalIntegrable_endpointWeight
#print axioms Strauss.Ten.intervalIntegrable_endpointWeight
#check Strauss.Ten.latitude_jet_continuous
#print axioms Strauss.Ten.latitude_jet_continuous
#check Strauss.Ten.latitude_jet_intervalIntegrable
#print axioms Strauss.Ten.latitude_jet_intervalIntegrable
#check Strauss.Ten.latitude_endpoints
#print axioms Strauss.Ten.latitude_endpoints

-- Strauss.Ten.OscParts
#check Strauss.Ten.oscIntegral
#print axioms Strauss.Ten.oscIntegral
#check Strauss.Ten.oscBoundary
#print axioms Strauss.Ten.oscBoundary
#check Strauss.Ten.intervalIntegrable_complex
#print axioms Strauss.Ten.intervalIntegrable_complex
#check Strauss.Ten.intervalIntegrable_oscillation
#print axioms Strauss.Ten.intervalIntegrable_oscillation
#check Strauss.Ten.osc_four
#print axioms Strauss.Ten.osc_four
#check Strauss.Ten.osc_four_vanishing
#print axioms Strauss.Ten.osc_four_vanishing
#check Strauss.Ten.oscIntegral_le
#print axioms Strauss.Ten.oscIntegral_le
#check Strauss.Ten.osc_four_le
#print axioms Strauss.Ten.osc_four_le

-- Strauss.Ten.Trim
#check Strauss.Ten.trim_mem
#print axioms Strauss.Ten.trim_mem
#check Strauss.Ten.trim_tendsto
#print axioms Strauss.Ten.trim_tendsto
#check Strauss.Ten.tendsto_trim_integral
#print axioms Strauss.Ten.tendsto_trim_integral
#check Strauss.Ten.angularJet
#print axioms Strauss.Ten.angularJet
#check Strauss.Ten.tendsto_trim_osc
#print axioms Strauss.Ten.tendsto_trim_osc
#check Strauss.Ten.tendsto_trim_boundary
#print axioms Strauss.Ten.tendsto_trim_boundary
#check Strauss.Ten.tendsto_trim_sum
#print axioms Strauss.Ten.tendsto_trim_sum

-- Strauss.Ten.AngularDecay
#check Strauss.Ten.angular_trim
#print axioms Strauss.Ten.angular_trim
#check Strauss.Ten.angular_four
#print axioms Strauss.Ten.angular_four
#check Strauss.Ten.angularCost
#print axioms Strauss.Ten.angularCost
#check Strauss.Ten.angularCost_nonneg
#print axioms Strauss.Ten.angularCost_nonneg
#check Strauss.Ten.sphere_oscillation_le
#print axioms Strauss.Ten.sphere_oscillation_le
#check Strauss.Ten.sphere_oscillation_large
#print axioms Strauss.Ten.sphere_oscillation_large

-- Strauss.Ten.WaveCut
#check Strauss.Ten.IsWaveCut.compact
#print axioms Strauss.Ten.IsWaveCut.compact
#check Strauss.Ten.IsWaveCut.zero
#print axioms Strauss.Ten.IsWaveCut.zero
#check Strauss.Ten.pole
#print axioms Strauss.Ten.pole
#check Strauss.Ten.norm_pole
#print axioms Strauss.Ten.norm_pole
#check Strauss.Ten.waveProfile
#print axioms Strauss.Ten.waveProfile
#check Strauss.Ten.IsWaveCut.profile
#print axioms Strauss.Ten.IsWaveCut.profile
#check Strauss.Ten.IsWaveCut.profile_zero
#print axioms Strauss.Ten.IsWaveCut.profile_zero
#check Strauss.Ten.waveAmp
#print axioms Strauss.Ten.waveAmp
#check Strauss.Ten.IsWaveCut.amp_smooth
#print axioms Strauss.Ten.IsWaveCut.amp_smooth
#check Strauss.Ten.IsWaveCut.amp_zero_nhds
#print axioms Strauss.Ten.IsWaveCut.amp_zero_nhds
#check Strauss.Ten.IsWaveCut.amp_endpoints
#print axioms Strauss.Ten.IsWaveCut.amp_endpoints
#check Strauss.Ten.IsWaveCut
#print axioms Strauss.Ten.IsWaveCut
#check Strauss.Ten.IsWaveCut.smooth
#print axioms Strauss.Ten.IsWaveCut.smooth
#check Strauss.Ten.IsWaveCut.supp
#print axioms Strauss.Ten.IsWaveCut.supp
#check Strauss.Ten.IsWaveCut.radial
#print axioms Strauss.Ten.IsWaveCut.radial

-- Strauss.Ten.RadialDecay
#check Strauss.Ten.IsWaveCut.amp_continuous
#print axioms Strauss.Ten.IsWaveCut.amp_continuous
#check Strauss.Ten.IsWaveCut.amp_deriv
#print axioms Strauss.Ten.IsWaveCut.amp_deriv
#check Strauss.Ten.IsWaveCut.radial_four
#print axioms Strauss.Ten.IsWaveCut.radial_four
#check Strauss.Ten.radialCost
#print axioms Strauss.Ten.radialCost
#check Strauss.Ten.radialCost_nonneg
#print axioms Strauss.Ten.radialCost_nonneg
#check Strauss.Ten.radial_phase_lower
#print axioms Strauss.Ten.radial_phase_lower
#check Strauss.Ten.IsWaveCut.radial_small
#print axioms Strauss.Ten.IsWaveCut.radial_small

-- Strauss.Ten.WaveDensity
#check Strauss.Ten.waveDensity
#print axioms Strauss.Ten.waveDensity
#check Strauss.Ten.waveFactor
#print axioms Strauss.Ten.waveFactor
#check Strauss.Ten.waveKernel
#print axioms Strauss.Ten.waveKernel
#check Strauss.Ten.waveFactor_pos
#print axioms Strauss.Ten.waveFactor_pos
#check Strauss.Ten.IsWaveCut.density_integrable
#print axioms Strauss.Ten.IsWaveCut.density_integrable
#check Strauss.Ten.norm_waveDensity
#print axioms Strauss.Ten.norm_waveDensity
#check Strauss.Ten.norm_waveKernel
#print axioms Strauss.Ten.norm_waveKernel
#check Strauss.Ten.waveKernel_absolute
#print axioms Strauss.Ten.waveKernel_absolute
#check Strauss.Ten.IsWaveCut.density_radial
#print axioms Strauss.Ten.IsWaveCut.density_radial
#check Strauss.Ten.IsWaveCut.density_angular
#print axioms Strauss.Ten.IsWaveCut.density_angular

-- Strauss.Ten.PolarWave
#check Strauss.Ten.IsWaveCut.restrict_amp
#print axioms Strauss.Ten.IsWaveCut.restrict_amp
#check Strauss.Ten.IsWaveCut.integral_radial
#print axioms Strauss.Ten.IsWaveCut.integral_radial
#check Strauss.Ten.IsWaveCut.integral_angular
#print axioms Strauss.Ten.IsWaveCut.integral_angular

-- Strauss.Ten.WaveDecay
#check Strauss.Ten.smallCost
#print axioms Strauss.Ten.smallCost
#check Strauss.Ten.largeCost
#print axioms Strauss.Ten.largeCost
#check Strauss.Ten.IsWaveCut.kernel_small
#print axioms Strauss.Ten.IsWaveCut.kernel_small
#check Strauss.Ten.IsWaveCut.kernel_large
#print axioms Strauss.Ten.IsWaveCut.kernel_large
#check Strauss.Ten.IsWaveCut.kernel_long
#print axioms Strauss.Ten.IsWaveCut.kernel_long
#check Strauss.Ten.kernelControl
#print axioms Strauss.Ten.kernelControl
#check Strauss.Ten.kernelControl_pos
#print axioms Strauss.Ten.kernelControl_pos
#check Strauss.Ten.IsWaveCut.kernel_decay_inv
#print axioms Strauss.Ten.IsWaveCut.kernel_decay_inv
#check Strauss.Ten.IsWaveCut.kernel_decay
#print axioms Strauss.Ten.IsWaveCut.kernel_decay

-- Strauss.Ten.UnitSymbol
#check Strauss.Ten.IsWaveCut.square
#print axioms Strauss.Ten.IsWaveCut.square
#check Strauss.Ten.IsWaveCut.xi_support
#print axioms Strauss.Ten.IsWaveCut.xi_support
#check Strauss.Ten.IsWaveCut.symbol_smooth
#print axioms Strauss.Ten.IsWaveCut.symbol_smooth
#check Strauss.Ten.IsWaveCut.symbol
#print axioms Strauss.Ten.IsWaveCut.symbol
#check Strauss.Ten.IsWaveCut.symbol_apply
#print axioms Strauss.Ten.IsWaveCut.symbol_apply
#check Strauss.Ten.IsWaveCut.symbol_oscillation
#print axioms Strauss.Ten.IsWaveCut.symbol_oscillation
#check Strauss.Ten.IsWaveCut.symbol_norm
#print axioms Strauss.Ten.IsWaveCut.symbol_norm
#check Strauss.Ten.IsWaveCut.symbol_star
#print axioms Strauss.Ten.IsWaveCut.symbol_star
#check Strauss.Ten.IsWaveCut.symbol_product
#print axioms Strauss.Ten.IsWaveCut.symbol_product

-- Strauss.Ten.UnitOperator
#check Strauss.Ten.IsWaveCut.multiplier
#print axioms Strauss.Ten.IsWaveCut.multiplier
#check Strauss.Ten.IsWaveCut.propagator
#print axioms Strauss.Ten.IsWaveCut.propagator
#check Strauss.Ten.IsWaveCut.coe_multiplier
#print axioms Strauss.Ten.IsWaveCut.coe_multiplier
#check Strauss.Ten.IsWaveCut.multiplier_star
#print axioms Strauss.Ten.IsWaveCut.multiplier_star
#check Strauss.Ten.IsWaveCut.multiplier_product
#print axioms Strauss.Ten.IsWaveCut.multiplier_product
#check Strauss.Ten.IsWaveCut.multiplier_norm_le
#print axioms Strauss.Ten.IsWaveCut.multiplier_norm_le
#check Strauss.Ten.IsWaveCut.propagator_bound
#print axioms Strauss.Ten.IsWaveCut.propagator_bound
#check Strauss.Ten.IsWaveCut.propagator_fourier
#print axioms Strauss.Ten.IsWaveCut.propagator_fourier
#check Strauss.Ten.IsWaveCut.propagator_adjoint
#print axioms Strauss.Ten.IsWaveCut.propagator_adjoint
#check Strauss.Ten.IsWaveCut.propagator_product
#print axioms Strauss.Ten.IsWaveCut.propagator_product
#check Strauss.Ten.IsWaveCut.ttstar_plancherel
#print axioms Strauss.Ten.IsWaveCut.ttstar_plancherel

-- Strauss.Ten.UnitKernel
#check Strauss.Ten.integral_xi
#print axioms Strauss.Ten.integral_xi
#check Strauss.Ten.inverse_phase
#print axioms Strauss.Ten.inverse_phase
#check Strauss.Ten.IsWaveCut.kernel_eq
#print axioms Strauss.Ten.IsWaveCut.kernel_eq
#check Strauss.Ten.IsWaveCut.ttstar_kernel
#print axioms Strauss.Ten.IsWaveCut.ttstar_kernel
#check Strauss.Ten.IsWaveCut.ttstar_top
#print axioms Strauss.Ten.IsWaveCut.ttstar_top

-- Strauss.Ten.UnitFormula
#check Strauss.Ten.physicalHat
#print axioms Strauss.Ten.physicalHat
#check Strauss.Ten.physicalHat_xi
#print axioms Strauss.Ten.physicalHat_xi
#check Strauss.Ten.unitIntegral
#print axioms Strauss.Ten.unitIntegral
#check Strauss.Ten.IsWaveCut.integrable_symbol_data
#print axioms Strauss.Ten.IsWaveCut.integrable_symbol_data
#check Strauss.Ten.IsWaveCut.inverse_symbol_data
#print axioms Strauss.Ten.IsWaveCut.inverse_symbol_data
#check Strauss.Ten.IsWaveCut.continuous_unitIntegral
#print axioms Strauss.Ten.IsWaveCut.continuous_unitIntegral
#check Strauss.Ten.IsWaveCut.propagator_integral
#print axioms Strauss.Ten.IsWaveCut.propagator_integral
#check Strauss.Ten.IsWaveCut.unit_integrable
#print axioms Strauss.Ten.IsWaveCut.unit_integrable

-- Strauss.Ten.SpatialRiesz
#check Strauss.Ten.waveCost
#print axioms Strauss.Ten.waveCost
#check Strauss.Ten.waveCost_factor
#print axioms Strauss.Ten.waveCost_factor
#check Strauss.Ten.IsWaveCut.interpCost
#print axioms Strauss.Ten.IsWaveCut.interpCost
#check Strauss.Ten.IsWaveCut.interpCost_pos
#print axioms Strauss.Ten.IsWaveCut.interpCost_pos
#check Strauss.Ten.IsWaveCut.ttstar_spatial
#print axioms Strauss.Ten.IsWaveCut.ttstar_spatial

-- Strauss.Ten.UnitAdjoint
#check Strauss.Ten.IsWaveCut.propagator_phase
#print axioms Strauss.Ten.IsWaveCut.propagator_phase
#check Strauss.Ten.IsWaveCut.continuous_propagator
#print axioms Strauss.Ten.IsWaveCut.continuous_propagator
#check Strauss.Ten.IsWaveCut.continuous_joint
#print axioms Strauss.Ten.IsWaveCut.continuous_joint
#check Strauss.Ten.IsWaveCut.integrable_adjoint
#print axioms Strauss.Ten.IsWaveCut.integrable_adjoint
#check Strauss.Ten.IsWaveCut.adjointIntegral
#print axioms Strauss.Ten.IsWaveCut.adjointIntegral
#check Strauss.Ten.IsWaveCut.ttstar_integral
#print axioms Strauss.Ten.IsWaveCut.ttstar_integral
#check Strauss.Ten.IsWaveCut.integrable_pairing
#print axioms Strauss.Ten.IsWaveCut.integrable_pairing
#check Strauss.Ten.IsWaveCut.adjoint_pairing
#print axioms Strauss.Ten.IsWaveCut.adjoint_pairing

-- Strauss.Ten.ComplexMinkowski
#check Strauss.Ten.inner_spatial
#print axioms Strauss.Ten.inner_spatial
#check Strauss.Ten.complex_minkowski
#print axioms Strauss.Ten.complex_minkowski

-- Strauss.Ten.WaveYoung
#check Strauss.Ten.waveMixed
#print axioms Strauss.Ten.waveMixed
#check Strauss.Ten.measurable_spatial
#print axioms Strauss.Ten.measurable_spatial
#check Strauss.Ten.IsWaveCut.ttstar_section
#print axioms Strauss.Ten.IsWaveCut.ttstar_section
#check Strauss.Ten.IsWaveCut.ttstar_convolution
#print axioms Strauss.Ten.IsWaveCut.ttstar_convolution
#check Strauss.Ten.IsWaveCut.ttCost
#print axioms Strauss.Ten.IsWaveCut.ttCost
#check Strauss.Ten.IsWaveCut.ttCost_ne_top
#print axioms Strauss.Ten.IsWaveCut.ttCost_ne_top
#check Strauss.Ten.IsWaveCut.ttstar_mixed
#print axioms Strauss.Ten.IsWaveCut.ttstar_mixed

-- Strauss.Ten.WavePair
#check Strauss.Ten.integral_pair_mixed
#print axioms Strauss.Ten.integral_pair_mixed
#check Strauss.Ten.waveMixed_indicator
#print axioms Strauss.Ten.waveMixed_indicator
#check Strauss.Ten.IsWaveCut.adjoint_indicator
#print axioms Strauss.Ten.IsWaveCut.adjoint_indicator
#check Strauss.Ten.IsWaveCut.ttstar_restrict
#print axioms Strauss.Ten.IsWaveCut.ttstar_restrict

-- Strauss.Ten.WaveSquare
#check Strauss.Ten.IsWaveCut.ttDensity
#print axioms Strauss.Ten.IsWaveCut.ttDensity
#check Strauss.Ten.IsWaveCut.ttDensity_integrable
#print axioms Strauss.Ten.IsWaveCut.ttDensity_integrable
#check Strauss.Ten.IsWaveCut.ttDensity_inner
#print axioms Strauss.Ten.IsWaveCut.ttDensity_inner
#check Strauss.Ten.IsWaveCut.ttDensity_integral
#print axioms Strauss.Ten.IsWaveCut.ttDensity_integral
#check Strauss.Ten.IsWaveCut.adjoint_square
#print axioms Strauss.Ten.IsWaveCut.adjoint_square
#check Strauss.Ten.IsWaveCut.adjoint_square_bound
#print axioms Strauss.Ten.IsWaveCut.adjoint_square_bound

-- Strauss.Ten.UnitDual
#check Strauss.Ten.IsWaveCut.unitCost
#print axioms Strauss.Ten.IsWaveCut.unitCost
#check Strauss.Ten.IsWaveCut.unitCost_ne_top
#print axioms Strauss.Ten.IsWaveCut.unitCost_ne_top
#check Strauss.Ten.IsWaveCut.adjoint_bound
#print axioms Strauss.Ten.IsWaveCut.adjoint_bound
#check Strauss.Ten.IsWaveCut.unit_pair
#print axioms Strauss.Ten.IsWaveCut.unit_pair
#check Strauss.Ten.IsWaveCut.unit_restrict
#print axioms Strauss.Ten.IsWaveCut.unit_restrict

-- Strauss.Ten.UnitWave
#check Strauss.Ten.eLpNorm_line_exhaustion
#print axioms Strauss.Ten.eLpNorm_line_exhaustion
#check Strauss.Ten.waveMixed_reverse
#print axioms Strauss.Ten.waveMixed_reverse
#check Strauss.Ten.IsWaveCut.unit_wave
#print axioms Strauss.Ten.IsWaveCut.unit_wave
#check Strauss.Ten.IsWaveCut.unit_wave_neg
#print axioms Strauss.Ten.IsWaveCut.unit_wave_neg
#check Strauss.Ten.unitWave
#print axioms Strauss.Ten.unitWave

-- Strauss.Ten.BandCut
#check Strauss.Ten.annularBump
#print axioms Strauss.Ten.annularBump
#check Strauss.Ten.bandCut
#print axioms Strauss.Ten.bandCut
#check Strauss.Ten.bandCut_valid
#print axioms Strauss.Ten.bandCut_valid
#check Strauss.Ten.bandCut_plateau
#print axioms Strauss.Ten.bandCut_plateau
#check Strauss.Ten.bandCut_near
#print axioms Strauss.Ten.bandCut_near
#check Strauss.Ten.bandCut_one
#print axioms Strauss.Ten.bandCut_one

-- Strauss.Ten.BandSymbol
#check Strauss.Ten.dyad
#print axioms Strauss.Ten.dyad
#check Strauss.Ten.dyad_pos
#print axioms Strauss.Ten.dyad_pos
#check Strauss.Ten.dyad_mono
#print axioms Strauss.Ten.dyad_mono
#check Strauss.Ten.dyad_add
#print axioms Strauss.Ten.dyad_add
#check Strauss.Ten.dyad_sub
#print axioms Strauss.Ten.dyad_sub
#check Strauss.Ten.shell
#print axioms Strauss.Ten.shell
#check Strauss.Ten.InBand
#print axioms Strauss.Ten.InBand
#check Strauss.Ten.qBase
#print axioms Strauss.Ten.qBase
#check Strauss.Ten.qKernel
#print axioms Strauss.Ten.qKernel
#check Strauss.Ten.qSymbol
#print axioms Strauss.Ten.qSymbol
#check Strauss.Ten.qSymbol_apply
#print axioms Strauss.Ten.qSymbol_apply
#check Strauss.Ten.qKernel_L1
#print axioms Strauss.Ten.qKernel_L1
#check Strauss.Ten.shell_one
#print axioms Strauss.Ten.shell_one
#check Strauss.Ten.qSymbol_plateau
#print axioms Strauss.Ten.qSymbol_plateau
#check Strauss.Ten.q_reproduce
#print axioms Strauss.Ten.q_reproduce
#check Strauss.Ten.qSymbol_support
#print axioms Strauss.Ten.qSymbol_support

-- Strauss.Ten.BandOperator
#check Strauss.Ten.qLp
#print axioms Strauss.Ten.qLp
#check Strauss.Ten.qCost
#print axioms Strauss.Ten.qCost
#check Strauss.Ten.qCost_nonneg
#print axioms Strauss.Ten.qCost_nonneg
#check Strauss.Ten.qLp_bound
#print axioms Strauss.Ten.qLp_bound
#check Strauss.Ten.qLp_distribution
#print axioms Strauss.Ten.qLp_distribution
#check Strauss.Ten.qLp_reproduce
#print axioms Strauss.Ten.qLp_reproduce
#check Strauss.Ten.qLp_consistent
#print axioms Strauss.Ten.qLp_consistent
#check Strauss.Ten.qLp_fourier
#print axioms Strauss.Ten.qLp_fourier
#check Strauss.Ten.qSmooth
#print axioms Strauss.Ten.qSmooth
#check Strauss.Ten.qSmooth_fourier
#print axioms Strauss.Ten.qSmooth_fourier
#check Strauss.Ten.qSmooth_support
#print axioms Strauss.Ten.qSmooth_support
#check Strauss.Ten.qLp_smooth
#print axioms Strauss.Ten.qLp_smooth

-- Strauss.Ten.BandOverlap
#check Strauss.Ten.dyad_strict
#print axioms Strauss.Ten.dyad_strict
#check Strauss.Ten.shell_mono
#print axioms Strauss.Ten.shell_mono
#check Strauss.Ten.shell_overlap
#print axioms Strauss.Ten.shell_overlap
#check Strauss.Ten.sum_sq_shell
#print axioms Strauss.Ten.sum_sq_shell
#check Strauss.Ten.Located
#print axioms Strauss.Ten.Located
#check Strauss.Ten.l2_sq_freq
#print axioms Strauss.Ten.l2_sq_freq
#check Strauss.Ten.integrable_sq_two
#print axioms Strauss.Ten.integrable_sq_two
#check Strauss.Ten.almost_orthogonal
#print axioms Strauss.Ten.almost_orthogonal
#check Strauss.Ten.qLp_located
#print axioms Strauss.Ten.qLp_located
#check Strauss.Ten.band_two
#print axioms Strauss.Ten.band_two

-- Strauss.Ten.BandProduct
#check Strauss.Ten.Schwartz10
#print axioms Strauss.Ten.Schwartz10
#check Strauss.Ten.schwartzProduct
#print axioms Strauss.Ten.schwartzProduct
#check Strauss.Ten.schwartzProduct_apply
#print axioms Strauss.Ten.schwartzProduct_apply
#check Strauss.Ten.lowerSet
#print axioms Strauss.Ten.lowerSet
#check Strauss.Ten.partialBand
#print axioms Strauss.Ten.partialBand
#check Strauss.Ten.ShellFamily
#print axioms Strauss.Ten.ShellFamily
#check Strauss.Ten.qSmooth_family
#print axioms Strauss.Ten.qSmooth_family
#check Strauss.Ten.low_partial_bound
#print axioms Strauss.Ten.low_partial_bound
#check Strauss.Ten.separated_shell
#print axioms Strauss.Ten.separated_shell
#check Strauss.Ten.farBand
#print axioms Strauss.Ten.farBand
#check Strauss.Ten.farBand_support
#print axioms Strauss.Ten.farBand_support
#check Strauss.Ten.farBand_located
#print axioms Strauss.Ten.farBand_located

-- Strauss.Ten.BandNorm
#check Strauss.Ten.fourthNorm
#print axioms Strauss.Ten.fourthNorm
#check Strauss.Ten.secondNorm
#print axioms Strauss.Ten.secondNorm
#check Strauss.Ten.fourthNorm_nonneg
#print axioms Strauss.Ten.fourthNorm_nonneg
#check Strauss.Ten.secondNorm_nonneg
#print axioms Strauss.Ten.secondNorm_nonneg
#check Strauss.Ten.band_product_le
#print axioms Strauss.Ten.band_product_le
#check Strauss.Ten.band_product_half
#print axioms Strauss.Ten.band_product_half
#check Strauss.Ten.band_square_eq
#print axioms Strauss.Ten.band_square_eq
#check Strauss.Ten.toLp_sum
#print axioms Strauss.Ten.toLp_sum
#check Strauss.Ten.secondNorm_sum_le
#print axioms Strauss.Ten.secondNorm_sum_le

-- Strauss.Ten.BandNear
#check Strauss.Ten.nearSet
#print axioms Strauss.Ten.nearSet
#check Strauss.Ten.nearSet_card
#print axioms Strauss.Ten.nearSet_card
#check Strauss.Ten.near_sum_swap
#print axioms Strauss.Ten.near_sum_swap
#check Strauss.Ten.near_average
#print axioms Strauss.Ten.near_average
#check Strauss.Ten.bandSq
#print axioms Strauss.Ten.bandSq
#check Strauss.Ten.bandSq_nonneg
#print axioms Strauss.Ten.bandSq_nonneg
#check Strauss.Ten.bandSq_mono
#print axioms Strauss.Ten.bandSq_mono
#check Strauss.Ten.nearSum
#print axioms Strauss.Ten.nearSum
#check Strauss.Ten.nearSum_bound
#print axioms Strauss.Ten.nearSum_bound

-- Strauss.Ten.BandSplit
#check Strauss.Ten.partialBand_max
#print axioms Strauss.Ten.partialBand_max
#check Strauss.Ten.partialBand_all
#print axioms Strauss.Ten.partialBand_all
#check Strauss.Ten.partialBand_lower
#print axioms Strauss.Ten.partialBand_lower
#check Strauss.Ten.schwartzProduct_comm
#print axioms Strauss.Ten.schwartzProduct_comm
#check Strauss.Ten.split_pair
#print axioms Strauss.Ten.split_pair
#check Strauss.Ten.split_square
#print axioms Strauss.Ten.split_square
#check Strauss.Ten.partialBand_split
#print axioms Strauss.Ten.partialBand_split

-- Strauss.Ten.BandFar
#check Strauss.Ten.secondNorm_add_le
#print axioms Strauss.Ten.secondNorm_add_le
#check Strauss.Ten.farSum_sq
#print axioms Strauss.Ten.farSum_sq
#check Strauss.Ten.farSum_bound
#print axioms Strauss.Ten.farSum_bound
#check Strauss.Ten.partialBand_bound
#print axioms Strauss.Ten.partialBand_bound
#check Strauss.Ten.absorb_partialBand
#print axioms Strauss.Ten.absorb_partialBand
#check Strauss.Ten.band_four_smooth
#print axioms Strauss.Ten.band_four_smooth

-- Strauss.Ten.BandDensity
#check Strauss.Ten.bandSize
#print axioms Strauss.Ten.bandSize
#check Strauss.Ten.bandSize_sq
#print axioms Strauss.Ten.bandSize_sq
#check Strauss.Ten.continuous_bandSize
#print axioms Strauss.Ten.continuous_bandSize
#check Strauss.Ten.bandConstant
#print axioms Strauss.Ten.bandConstant
#check Strauss.Ten.bandConstant_pos
#print axioms Strauss.Ten.bandConstant_pos
#check Strauss.Ten.bandSum
#print axioms Strauss.Ten.bandSum
#check Strauss.Ten.continuous_bandSum
#print axioms Strauss.Ten.continuous_bandSum
#check Strauss.Ten.band_bound_of_dense
#print axioms Strauss.Ten.band_bound_of_dense
#check Strauss.Ten.band_two_endpoint
#print axioms Strauss.Ten.band_two_endpoint
#check Strauss.Ten.assembly_four_smooth
#print axioms Strauss.Ten.assembly_four_smooth
#check Strauss.Ten.band_four
#print axioms Strauss.Ten.band_four

-- Strauss.Ten.StripData
#check Strauss.Ten.BandSimple
#print axioms Strauss.Ten.BandSimple
#check Strauss.Ten.simple_mem
#print axioms Strauss.Ten.simple_mem
#check Strauss.Ten.simpleLp
#print axioms Strauss.Ten.simpleLp
#check Strauss.Ten.simpleLp_ae
#print axioms Strauss.Ten.simpleLp_ae
#check Strauss.Ten.simpleLp_norm
#print axioms Strauss.Ten.simpleLp_norm
#check Strauss.Ten.stripPower
#print axioms Strauss.Ten.stripPower
#check Strauss.Ten.stripPower_one
#print axioms Strauss.Ten.stripPower_one
#check Strauss.Ten.stripPower_zero
#print axioms Strauss.Ten.stripPower_zero
#check Strauss.Ten.powSign_norm_eq
#print axioms Strauss.Ten.powSign_norm_eq
#check Strauss.Ten.stripPower_eLpNorm
#print axioms Strauss.Ten.stripPower_eLpNorm
#check Strauss.Ten.stripPower_unit
#print axioms Strauss.Ten.stripPower_unit

-- Strauss.Ten.StripLine
#check Strauss.Ten.stripD
#print axioms Strauss.Ten.stripD
#check Strauss.Ten.bandTheta
#print axioms Strauss.Ten.bandTheta
#check Strauss.Ten.bandTheta_mem
#print axioms Strauss.Ten.bandTheta_mem
#check Strauss.Ten.bandTheta_interpolate
#print axioms Strauss.Ten.bandTheta_interpolate
#check Strauss.Ten.stripD_re
#print axioms Strauss.Ten.stripD_re
#check Strauss.Ten.expo_band_input
#print axioms Strauss.Ten.expo_band_input
#check Strauss.Ten.expo_band_dual
#print axioms Strauss.Ten.expo_band_dual
#check Strauss.Ten.stripPower_line
#print axioms Strauss.Ten.stripPower_line
#check Strauss.Ten.stripPower_lines
#print axioms Strauss.Ten.stripPower_lines

-- Strauss.Ten.StripPair
#check Strauss.Ten.stripMap
#print axioms Strauss.Ten.stripMap
#check Strauss.Ten.stripMap_eq
#print axioms Strauss.Ten.stripMap_eq
#check Strauss.Ten.stripMap_fiber
#print axioms Strauss.Ten.stripMap_fiber
#check Strauss.Ten.bandPair
#print axioms Strauss.Ten.bandPair
#check Strauss.Ten.stripMap_ae
#print axioms Strauss.Ten.stripMap_ae
#check Strauss.Ten.stripInputs
#print axioms Strauss.Ten.stripInputs
#check Strauss.Ten.bandPair_integral
#print axioms Strauss.Ten.bandPair_integral
#check Strauss.Ten.bandPair_bound
#print axioms Strauss.Ten.bandPair_bound

-- Strauss.Ten.StripExp
#check Strauss.Ten.bandAnalytic
#print axioms Strauss.Ten.bandAnalytic
#check Strauss.Ten.bandAnalytic_self
#print axioms Strauss.Ten.bandAnalytic_self
#check Strauss.Ten.bandMatrix
#print axioms Strauss.Ten.bandMatrix
#check Strauss.Ten.bandAnalytic_sum
#print axioms Strauss.Ten.bandAnalytic_sum
#check Strauss.Ten.bandAnalytic_entire
#print axioms Strauss.Ten.bandAnalytic_entire
#check Strauss.Ten.bandAnalytic_bounded
#print axioms Strauss.Ten.bandAnalytic_bounded
#check Strauss.Ten.band_three_lines
#print axioms Strauss.Ten.band_three_lines

-- Strauss.Ten.StripBoundary
#check Strauss.Ten.stripInputs_size
#print axioms Strauss.Ten.stripInputs_size
#check Strauss.Ten.bandAnalytic_boundary
#print axioms Strauss.Ten.bandAnalytic_boundary
#check Strauss.Ten.bandPair_unit
#print axioms Strauss.Ten.bandPair_unit

-- Strauss.Ten.StripNorm
#check Strauss.Ten.bandNormalize
#print axioms Strauss.Ten.bandNormalize
#check Strauss.Ten.bandNormalize_eq
#print axioms Strauss.Ten.bandNormalize_eq
#check Strauss.Ten.bandNormalize_unit
#print axioms Strauss.Ten.bandNormalize_unit
#check Strauss.Ten.bandNormalize_factor
#print axioms Strauss.Ten.bandNormalize_factor
#check Strauss.Ten.bandNormalize_ae
#print axioms Strauss.Ten.bandNormalize_ae
#check Strauss.Ten.bandActive
#print axioms Strauss.Ten.bandActive
#check Strauss.Ten.bandActive_unit
#print axioms Strauss.Ten.bandActive_unit
#check Strauss.Ten.bandActive_size
#print axioms Strauss.Ten.bandActive_size
#check Strauss.Ten.bandActive_sum
#print axioms Strauss.Ten.bandActive_sum

-- Strauss.Ten.StripDual
#check Strauss.Ten.bandIntegral_unit
#print axioms Strauss.Ten.bandIntegral_unit
#check Strauss.Ten.bandIntegral_test
#print axioms Strauss.Ten.bandIntegral_test
#check Strauss.Ten.bandSimple_interior
#print axioms Strauss.Ten.bandSimple_interior
#check Strauss.Ten.simpleLp_dense
#print axioms Strauss.Ten.simpleLp_dense
#check Strauss.Ten.band_interior
#print axioms Strauss.Ten.band_interior

-- Strauss.Ten.Bands
#check Strauss.Ten.band_operator
#print axioms Strauss.Ten.band_operator
#check Strauss.Ten.bands_uniform
#print axioms Strauss.Ten.bands_uniform
#check Strauss.Ten.bands
#print axioms Strauss.Ten.bands

-- Strauss.Ten.HomSymbol
#check Strauss.Ten.homSymbol
#print axioms Strauss.Ten.homSymbol
#check Strauss.Ten.homSymbol_chi
#print axioms Strauss.Ten.homSymbol_chi
#check Strauss.Ten.homSymbol_continuous
#print axioms Strauss.Ten.homSymbol_continuous
#check Strauss.Ten.homSymbol_abs
#print axioms Strauss.Ten.homSymbol_abs
#check Strauss.Ten.homSymbol_shell
#print axioms Strauss.Ten.homSymbol_shell
#check Strauss.Ten.homSymbol_zero
#print axioms Strauss.Ten.homSymbol_zero
#check Strauss.Ten.homSymbol_hasSum
#print axioms Strauss.Ten.homSymbol_hasSum
#check Strauss.Ten.homSymbol_overlap
#print axioms Strauss.Ten.homSymbol_overlap
#check Strauss.Ten.homPart
#print axioms Strauss.Ten.homPart
#check Strauss.Ten.homPart_fourier
#print axioms Strauss.Ten.homPart_fourier
#check Strauss.Ten.homPart_located
#print axioms Strauss.Ten.homPart_located
#check Strauss.Ten.homPart_sq
#print axioms Strauss.Ten.homPart_sq

-- Strauss.Ten.HalfScale
#check Strauss.Ten.bandDilate
#print axioms Strauss.Ten.bandDilate
#check Strauss.Ten.spatialScale
#print axioms Strauss.Ten.spatialScale
#check Strauss.Ten.spatialScale_norm
#print axioms Strauss.Ten.spatialScale_norm
#check Strauss.Ten.spatialScale_ae
#print axioms Strauss.Ten.spatialScale_ae
#check Strauss.Ten.bandDilate_shell
#print axioms Strauss.Ten.bandDilate_shell
#check Strauss.Ten.unit_halfWave
#print axioms Strauss.Ten.unit_halfWave
#check Strauss.Ten.halfWave_scale
#print axioms Strauss.Ten.halfWave_scale
#check Strauss.Ten.halfWave_scale_ae
#print axioms Strauss.Ten.halfWave_scale_ae

-- Strauss.Ten.HalfBound
#check Strauss.Ten.half_exponent
#print axioms Strauss.Ten.half_exponent
#check Strauss.Ten.reciprocal_space_range
#print axioms Strauss.Ten.reciprocal_space_range
#check Strauss.Ten.eRho0_le_four
#print axioms Strauss.Ten.eRho0_le_four
#check Strauss.Ten.bandDilate_waveMixed
#print axioms Strauss.Ten.bandDilate_waveMixed
#check Strauss.Ten.half_bound
#print axioms Strauss.Ten.half_bound
#check Strauss.Ten.half_bound_neg
#print axioms Strauss.Ten.half_bound_neg
#check Strauss.Ten.waveIndices

-- Strauss.Ten.BandInverse
#check Strauss.Ten.annulus_inv_point
#print axioms Strauss.Ten.annulus_inv_point
#check Strauss.Ten.annulus_inv_bound
#print axioms Strauss.Ten.annulus_inv_bound
#check Strauss.Ten.annulus_inv_mem
#print axioms Strauss.Ten.annulus_inv_mem
#check Strauss.Ten.bandInverse
#print axioms Strauss.Ten.bandInverse
#check Strauss.Ten.bandInverse_fourier
#print axioms Strauss.Ten.bandInverse_fourier
#check Strauss.Ten.bandInverse_located
#print axioms Strauss.Ten.bandInverse_located
#check Strauss.Ten.bandInverse_norm
#print axioms Strauss.Ten.bandInverse_norm
#check Strauss.Ten.bandInverse_scaled
#print axioms Strauss.Ten.bandInverse_scaled

-- Strauss.Ten.BandSine
#check Strauss.Ten.annular_sine_identity
#print axioms Strauss.Ten.annular_sine_identity
#check Strauss.Ten.band_sine_eq
#print axioms Strauss.Ten.band_sine_eq
#check Strauss.Ten.band_sine_point
#print axioms Strauss.Ten.band_sine_point

-- Strauss.Ten.BandWave
#check Strauss.Ten.half_reflect_bound
#print axioms Strauss.Ten.half_reflect_bound
#check Strauss.Ten.band_cos_bound
#print axioms Strauss.Ten.band_cos_bound
#check Strauss.Ten.band_sin_bound
#print axioms Strauss.Ten.band_sin_bound
#check Strauss.Ten.annularCost
#print axioms Strauss.Ten.annularCost
#check Strauss.Ten.annular_wave
#print axioms Strauss.Ten.annular_wave

-- Strauss.Ten.BandBridge
#check Strauss.Ten.shell_closed
#print axioms Strauss.Ten.shell_closed
#check Strauss.Ten.Located.inBand
#print axioms Strauss.Ten.Located.inBand
#check Strauss.Ten.Located.wave
#print axioms Strauss.Ten.Located.wave
#check Strauss.Ten.bands_eNorm
#print axioms Strauss.Ten.bands_eNorm
#check Strauss.Ten.bands_spatial
#print axioms Strauss.Ten.bands_spatial

-- Strauss.Ten.BandMixed
#check Strauss.Ten.waveMixed_ae_mem
#print axioms Strauss.Ten.waveMixed_ae_mem
#check Strauss.Ten.bands_mixed
#print axioms Strauss.Ten.bands_mixed
#check Strauss.Ten.annularWave
#print axioms Strauss.Ten.annularWave
#check Strauss.Ten.annularWave_continuous
#print axioms Strauss.Ten.annularWave_continuous
#check Strauss.Ten.annularWave_located
#print axioms Strauss.Ten.annularWave_located
#check Strauss.Ten.annularWave_mixed
#print axioms Strauss.Ten.annularWave_mixed
#check Strauss.Ten.annularWave_finite
#print axioms Strauss.Ten.annularWave_finite
#check Strauss.Ten.annularWave_sum
#print axioms Strauss.Ten.annularWave_sum

-- Strauss.Ten.BandEnergy
#check Strauss.Ten.bandEnergy
#print axioms Strauss.Ten.bandEnergy
#check Strauss.Ten.finite_add_sq
#print axioms Strauss.Ten.finite_add_sq
#check Strauss.Ten.waveMixed_mono
#print axioms Strauss.Ten.waveMixed_mono
#check Strauss.Ten.bandPrice
#print axioms Strauss.Ten.bandPrice
#check Strauss.Ten.bandPrice_ne_top
#print axioms Strauss.Ten.bandPrice_ne_top
#check Strauss.Ten.annularWave_sq
#print axioms Strauss.Ten.annularWave_sq
#check Strauss.Ten.annularWave_sum_sq
#print axioms Strauss.Ten.annularWave_sum_sq

-- Strauss.Ten.GradientSq
#check Strauss.Ten.angularDeriv
#print axioms Strauss.Ten.angularDeriv
#check Strauss.Ten.angularDeriv_growth
#print axioms Strauss.Ten.angularDeriv_growth
#check Strauss.Ten.angularDeriv_norm
#print axioms Strauss.Ten.angularDeriv_norm
#check Strauss.Ten.angularDeriv_mem
#print axioms Strauss.Ten.angularDeriv_mem
#check Strauss.Ten.hOneDeriv
#print axioms Strauss.Ten.hOneDeriv
#check Strauss.Ten.hOneDeriv_fourier
#print axioms Strauss.Ten.hOneDeriv_fourier
#check Strauss.Ten.hOneDeriv_distr
#print axioms Strauss.Ten.hOneDeriv_distr
#check Strauss.Ten.gradientSq
#print axioms Strauss.Ten.gradientSq
#check Strauss.Ten.gradientSq_le
#print axioms Strauss.Ten.gradientSq_le
#check Strauss.Ten.gradientSq_ne_top
#print axioms Strauss.Ten.gradientSq_ne_top
#check Strauss.Ten.hOneDeriv_sq
#print axioms Strauss.Ten.hOneDeriv_sq
#check Strauss.Ten.gradientSq_eq
#print axioms Strauss.Ten.gradientSq_eq

-- Strauss.Ten.BandSum
#check Strauss.Ten.homOverlap
#print axioms Strauss.Ten.homOverlap
#check Strauss.Ten.homOverlap_bound
#print axioms Strauss.Ten.homOverlap_bound
#check Strauss.Ten.homSymbol_dyad
#print axioms Strauss.Ten.homSymbol_dyad
#check Strauss.Ten.weighted_homOverlap
#print axioms Strauss.Ten.weighted_homOverlap
#check Strauss.Ten.homPart_sq_integral
#print axioms Strauss.Ten.homPart_sq_integral
#check Strauss.Ten.homPart_sum
#print axioms Strauss.Ten.homPart_sum
#check Strauss.Ten.homPart_weighted
#print axioms Strauss.Ten.homPart_weighted
#check Strauss.Ten.bandEnergy_total
#print axioms Strauss.Ten.bandEnergy_total
#check Strauss.Ten.bandEnergy_finite
#print axioms Strauss.Ten.bandEnergy_finite

-- Strauss.Ten.BandTail
#check Strauss.Ten.bandWindow
#print axioms Strauss.Ten.bandWindow
#check Strauss.Ten.bandWindow_mono
#print axioms Strauss.Ten.bandWindow_mono
#check Strauss.Ten.bandWindow_tendsto
#print axioms Strauss.Ten.bandWindow_tendsto
#check Strauss.Ten.annularPartial
#print axioms Strauss.Ten.annularPartial
#check Strauss.Ten.annularPartial_continuous
#print axioms Strauss.Ten.annularPartial_continuous
#check Strauss.Ten.bandTail
#print axioms Strauss.Ten.bandTail
#check Strauss.Ten.bandTail_zero
#print axioms Strauss.Ten.bandTail_zero
#check Strauss.Ten.bandTail_le
#print axioms Strauss.Ten.bandTail_le
#check Strauss.Ten.eRoot_bound
#print axioms Strauss.Ten.eRoot_bound
#check Strauss.Ten.mixedTail
#print axioms Strauss.Ten.mixedTail
#check Strauss.Ten.mixedTail_zero
#print axioms Strauss.Ten.mixedTail_zero
#check Strauss.Ten.annularPartial_tail
#print axioms Strauss.Ten.annularPartial_tail
#check Strauss.Ten.annularPartial_cauchy
#print axioms Strauss.Ten.annularPartial_cauchy

-- Strauss.Ten.HomPartial
#check Strauss.Ten.homSymbol_mem_top
#print axioms Strauss.Ten.homSymbol_mem_top
#check Strauss.Ten.homMultiplier
#print axioms Strauss.Ten.homMultiplier
#check Strauss.Ten.homPart_eq_multiplier
#print axioms Strauss.Ten.homPart_eq_multiplier
#check Strauss.Ten.homSymbol_sum_le
#print axioms Strauss.Ten.homSymbol_sum_le
#check Strauss.Ten.homSymbol_sum_tendsto
#print axioms Strauss.Ten.homSymbol_sum_tendsto
#check Strauss.Ten.homPartial
#print axioms Strauss.Ten.homPartial
#check Strauss.Ten.homPartial_tendsto
#print axioms Strauss.Ten.homPartial_tendsto

-- Strauss.Ten.HomUniform
#check Strauss.Ten.annularPartial_eq
#print axioms Strauss.Ten.annularPartial_eq
#check Strauss.Ten.annularPartial_tendsto
#print axioms Strauss.Ten.annularPartial_tendsto
#check Strauss.Ten.annularPartial_uniform
#print axioms Strauss.Ten.annularPartial_uniform

-- Strauss.Ten.MixedFatou
#check Strauss.Ten.spatial_min_tendsto
#print axioms Strauss.Ten.spatial_min_tendsto
#check Strauss.Ten.waveMixed_le_of_tendsto
#print axioms Strauss.Ten.waveMixed_le_of_tendsto
#check Strauss.Ten.wave_remainder
#print axioms Strauss.Ten.wave_remainder
#check Strauss.Ten.wave_mixed_tendsto
#print axioms Strauss.Ten.wave_mixed_tendsto
#check Strauss.Ten.wave_mixed_energy
#print axioms Strauss.Ten.wave_mixed_energy

-- Strauss.Ten.TestSlice
#check Strauss.Ten.test_zero_off
#print axioms Strauss.Ten.test_zero_off
#check Strauss.Ten.testSlice_mem
#print axioms Strauss.Ten.testSlice_mem
#check Strauss.Ten.testSlice
#print axioms Strauss.Ten.testSlice
#check Strauss.Ten.testSlice_ae
#print axioms Strauss.Ten.testSlice_ae
#check Strauss.Ten.testSlice_continuous
#print axioms Strauss.Ten.testSlice_continuous
#check Strauss.Ten.testSlice_compact
#print axioms Strauss.Ten.testSlice_compact
#check Strauss.Ten.testSlice_mixed
#print axioms Strauss.Ten.testSlice_mixed

-- Strauss.Ten.TestPair
#check Strauss.Ten.slabTest
#print axioms Strauss.Ten.slabTest
#check Strauss.Ten.slabTest_eq
#print axioms Strauss.Ten.slabTest_eq
#check Strauss.Ten.slabTest_uniform
#print axioms Strauss.Ten.slabTest_uniform
#check Strauss.Ten.slabTest_mixed
#print axioms Strauss.Ten.slabTest_mixed
#check Strauss.Ten.slabTest_partial
#print axioms Strauss.Ten.slabTest_partial
#check Strauss.Ten.slabTest_limits
#print axioms Strauss.Ten.slabTest_limits
#check Strauss.Ten.slabTest_partial_mixed
#print axioms Strauss.Ten.slabTest_partial_mixed

-- Strauss.Ten.FreeStrichartz
#check Strauss.Ten.forwardTime
#print axioms Strauss.Ten.forwardTime
#check Strauss.Ten.gradientNorm
#print axioms Strauss.Ten.gradientNorm
#check Strauss.Ten.gradientNorm_sq
#print axioms Strauss.Ten.gradientNorm_sq
#check Strauss.Ten.gradientNorm_ne_top
#print axioms Strauss.Ten.gradientNorm_ne_top
#check Strauss.Ten.gradientNorm_zero
#print axioms Strauss.Ten.gradientNorm_zero
#check Strauss.Ten.bandEnergy_le
#print axioms Strauss.Ten.bandEnergy_le
#check Strauss.Ten.freePrice
#print axioms Strauss.Ten.freePrice
#check Strauss.Ten.freePrice_ne_top
#print axioms Strauss.Ten.freePrice_ne_top
#check Strauss.Ten.freeCost
#print axioms Strauss.Ten.freeCost
#check Strauss.Ten.freeCost_pos
#print axioms Strauss.Ten.freeCost_pos
#check Strauss.Ten.freePrice_le
#print axioms Strauss.Ten.freePrice_le
#check Strauss.Ten.wave_mixed_bound
#print axioms Strauss.Ten.wave_mixed_bound
#check Strauss.Ten.wave_mixed_finite
#print axioms Strauss.Ten.wave_mixed_finite
#check Strauss.Ten.freeStrichartz
#print axioms Strauss.Ten.freeStrichartz

-- Strauss.Ten.RetardedTime
#check Strauss.Ten.retardedWave
#print axioms Strauss.Ten.retardedWave
#check Strauss.Ten.retardedWave_source
#print axioms Strauss.Ten.retardedWave_source
#check Strauss.Ten.retardedWave_time
#print axioms Strauss.Ten.retardedWave_time
#check Strauss.Ten.source_interval
#print axioms Strauss.Ten.source_interval
#check Strauss.Ten.retardedWave_integrable
#print axioms Strauss.Ten.retardedWave_integrable
#check Strauss.Ten.duhamel_retarded
#print axioms Strauss.Ten.duhamel_retarded
#check Strauss.Ten.shift_forwardTime
#print axioms Strauss.Ten.shift_forwardTime
#check Strauss.Ten.waveMixed_shift
#print axioms Strauss.Ten.waveMixed_shift
#check Strauss.Ten.waveMixed_indicator_measure
#print axioms Strauss.Ten.waveMixed_indicator_measure
#check Strauss.Ten.retardedWave_restrict
#print axioms Strauss.Ten.retardedWave_restrict
#check Strauss.Ten.retardedWave_bound
#print axioms Strauss.Ten.retardedWave_bound

-- Strauss.Ten.TimeMinkowski
#check Strauss.Ten.time_minkowski
#print axioms Strauss.Ten.time_minkowski
#check Strauss.Ten.waveMixed_integral
#print axioms Strauss.Ten.waveMixed_integral

-- Strauss.Ten.DuhamelLow
#check Strauss.Ten.waveMixed_congr
#print axioms Strauss.Ten.waveMixed_congr
#check Strauss.Ten.retardedWave_meas
#print axioms Strauss.Ten.retardedWave_meas
#check Strauss.Ten.duhamel_retarded_ae
#print axioms Strauss.Ten.duhamel_retarded_ae
#check Strauss.Ten.duhamel_meas
#print axioms Strauss.Ten.duhamel_meas
#check Strauss.Ten.duhamel_minkowski
#print axioms Strauss.Ten.duhamel_minkowski
#check Strauss.Ten.duhamel_low
#print axioms Strauss.Ten.duhamel_low
#check Strauss.Ten.duhamel_low_finite
#print axioms Strauss.Ten.duhamel_low_finite

-- Strauss.Ten.TimeFrequency
#check Strauss.Ten.mixed_eFreqNorm_two
#print axioms Strauss.Ten.mixed_eFreqNorm_two
#check Strauss.Ten.eFreqNorm_mixed_one
#print axioms Strauss.Ten.eFreqNorm_mixed_one
#check Strauss.Ten.eFreqNorm_mono
#print axioms Strauss.Ten.eFreqNorm_mono
#check Strauss.Ten.eFreqNorm_mul
#print axioms Strauss.Ten.eFreqNorm_mul
#check Strauss.Ten.eFreqNorm_add_le
#print axioms Strauss.Ten.eFreqNorm_add_le

-- Strauss.Ten.BlockWave
#check Strauss.Ten.piece_mem_top
#print axioms Strauss.Ten.piece_mem_top
#check Strauss.Ten.blockTwoCLM
#print axioms Strauss.Ten.blockTwoCLM
#check Strauss.Ten.blockTwo_eq
#print axioms Strauss.Ten.blockTwo_eq
#check Strauss.Ten.continuous_blockTwo
#print axioms Strauss.Ten.continuous_blockTwo
#check Strauss.Ten.blockTwo_integrable
#print axioms Strauss.Ten.blockTwo_integrable
#check Strauss.Ten.blockTwo_wave
#print axioms Strauss.Ten.blockTwo_wave
#check Strauss.Ten.blockTwo_duhamel
#print axioms Strauss.Ten.blockTwo_duhamel
#check Strauss.Ten.blockTwo_duhamel_ae
#print axioms Strauss.Ten.blockTwo_duhamel_ae

-- Strauss.Ten.BlockGradient
#check Strauss.Ten.gradient_blockTwo
#print axioms Strauss.Ten.gradient_blockTwo
#check Strauss.Ten.dataFreqSq
#print axioms Strauss.Ten.dataFreqSq
#check Strauss.Ten.dataFreqSq_eq
#print axioms Strauss.Ten.dataFreqSq_eq
#check Strauss.Ten.exists_blockCost
#print axioms Strauss.Ten.exists_blockCost
#check Strauss.Ten.dataFreqSq_bound
#print axioms Strauss.Ten.dataFreqSq_bound

-- Strauss.Ten.WaveBesov
#check Strauss.Ten.waveBesov
#print axioms Strauss.Ten.waveBesov
#check Strauss.Ten.waveBesov_le
#print axioms Strauss.Ten.waveBesov_le
#check Strauss.Ten.waveBesov_two
#print axioms Strauss.Ten.waveBesov_two
#check Strauss.Ten.waveBesov_free_blocks
#print axioms Strauss.Ten.waveBesov_free_blocks
#check Strauss.Ten.waveBesov_duhamel_blocks
#print axioms Strauss.Ten.waveBesov_duhamel_blocks
#check Strauss.Ten.waveBesov_source_blocks
#print axioms Strauss.Ten.waveBesov_source_blocks

-- Strauss.Ten.WaveData
#check Strauss.Ten.block_data_sq
#print axioms Strauss.Ten.block_data_sq
#check Strauss.Ten.wave_block_sq
#print axioms Strauss.Ten.wave_block_sq
#check Strauss.Ten.wave_data_sq
#print axioms Strauss.Ten.wave_data_sq
#check Strauss.Ten.free_besov
#print axioms Strauss.Ten.free_besov

-- Strauss.Ten.TimeLift
#check Strauss.Ten.hsValue
#print axioms Strauss.Ten.hsValue
#check Strauss.Ten.hsValue_eq
#print axioms Strauss.Ten.hsValue_eq
#check Strauss.Ten.hsValue_ae
#print axioms Strauss.Ten.hsValue_ae
#check Strauss.Ten.hsValue_enorm
#print axioms Strauss.Ten.hsValue_enorm
#check Strauss.Ten.negWeight_mem_top
#print axioms Strauss.Ten.negWeight_mem_top
#check Strauss.Ten.hsDown
#print axioms Strauss.Ten.hsDown
#check Strauss.Ten.hsDown_fourier
#print axioms Strauss.Ten.hsDown_fourier
#check Strauss.Ten.hsDown_hsValue
#print axioms Strauss.Ten.hsDown_hsValue
#check Strauss.Ten.hsDown_scaled
#print axioms Strauss.Ten.hsDown_scaled
#check Strauss.Ten.memHs_hsDown
#print axioms Strauss.Ten.memHs_hsDown
#check Strauss.Ten.hsValue_hsDown
#print axioms Strauss.Ten.hsValue_hsDown

-- Strauss.Ten.TimeHs
#check Strauss.Ten.lowerSemicontinuous_eHsNorm
#print axioms Strauss.Ten.lowerSemicontinuous_eHsNorm
#check Strauss.Ten.measurable_time_hs
#print axioms Strauss.Ten.measurable_time_hs
#check Strauss.Ten.timeHs
#print axioms Strauss.Ten.timeHs
#check Strauss.Ten.IntegrableHs
#print axioms Strauss.Ten.IntegrableHs
#check Strauss.Ten.timeHs_eq
#print axioms Strauss.Ten.timeHs_eq
#check Strauss.Ten.timeHs_ne_top
#print axioms Strauss.Ten.timeHs_ne_top
#check Strauss.Ten.integrable_of_integrableHs
#print axioms Strauss.Ten.integrable_of_integrableHs
#check Strauss.Ten.integrableHs_mono
#print axioms Strauss.Ten.integrableHs_mono
#check Strauss.Ten.ae_memHs_of_timeHs
#print axioms Strauss.Ten.ae_memHs_of_timeHs
#check Strauss.Ten.integrableHs_of_timeHs
#print axioms Strauss.Ten.integrableHs_of_timeHs

-- Strauss.Ten.WaveForce
#check Strauss.Ten.measurable_block_square
#print axioms Strauss.Ten.measurable_block_square
#check Strauss.Ten.block_source_le
#print axioms Strauss.Ten.block_source_le
#check Strauss.Ten.duhamel_besov_blocks
#print axioms Strauss.Ten.duhamel_besov_blocks
#check Strauss.Ten.duhamel_besov
#print axioms Strauss.Ten.duhamel_besov

-- Strauss.Ten.TenLinear
#check Strauss.Ten.ten_s_pos
#print axioms Strauss.Ten.ten_s_pos
#check Strauss.Ten.tenLinear
#print axioms Strauss.Ten.tenLinear
#check Strauss.Ten.s_bounds

-- Strauss.Ten.HsPartial
#check Strauss.Ten.weighted_piece_mem_top
#print axioms Strauss.Ten.weighted_piece_mem_top
#check Strauss.Ten.weightedBlock
#print axioms Strauss.Ten.weightedBlock
#check Strauss.Ten.weightedBlock_ae
#print axioms Strauss.Ten.weightedBlock_ae
#check Strauss.Ten.partialTwo
#print axioms Strauss.Ten.partialTwo
#check Strauss.Ten.partialTwo_scaled
#print axioms Strauss.Ten.partialTwo_scaled
#check Strauss.Ten.memHs_partialTwo
#print axioms Strauss.Ten.memHs_partialTwo
#check Strauss.Ten.hsValue_partialTwo
#print axioms Strauss.Ten.hsValue_partialTwo
#check Strauss.Ten.continuous_hsValue_partialTwo
#print axioms Strauss.Ten.continuous_hsValue_partialTwo

-- Strauss.Ten.HsSource
#check Strauss.Ten.partialTwo_tendsto
#print axioms Strauss.Ten.partialTwo_tendsto
#check Strauss.Ten.weightedBlock_eq
#print axioms Strauss.Ten.weightedBlock_eq
#check Strauss.Ten.hsValue_partialTwo_tendsto
#print axioms Strauss.Ten.hsValue_partialTwo_tendsto
#check Strauss.Ten.hs_partial_meas
#print axioms Strauss.Ten.hs_partial_meas
#check Strauss.Ten.hsValue_meas
#print axioms Strauss.Ten.hsValue_meas
#check Strauss.Ten.integrableHs_iff
#print axioms Strauss.Ten.integrableHs_iff

-- Strauss.Ten.JointLp
#check Strauss.Ten.joint_spatial
#print axioms Strauss.Ten.joint_spatial
#check Strauss.Ten.measurable_spatial_section
#print axioms Strauss.Ten.measurable_spatial_section
#check Strauss.Ten.spatialValue
#print axioms Strauss.Ten.spatialValue
#check Strauss.Ten.spatialValue_eq
#print axioms Strauss.Ten.spatialValue_eq
#check Strauss.Ten.spatialValue_ae
#print axioms Strauss.Ten.spatialValue_ae
#check Strauss.Ten.spatialValue_eNorm
#print axioms Strauss.Ten.spatialValue_eNorm
#check Strauss.Ten.spatialValue_congr
#print axioms Strauss.Ten.spatialValue_congr

-- Strauss.Ten.SpatialCast
#check Strauss.Ten.measurable_spatial_dist
#print axioms Strauss.Ten.measurable_spatial_dist
#check Strauss.Ten.stronglyMeasurable_spatialValue
#print axioms Strauss.Ten.stronglyMeasurable_spatialValue
#check Strauss.Ten.spatialValue_comp_meas
#print axioms Strauss.Ten.spatialValue_comp_meas
#check Strauss.Ten.spatialValue_meas
#print axioms Strauss.Ten.spatialValue_meas

-- Strauss.Ten.FieldBlock
#check Strauss.Ten.fieldBesov
#print axioms Strauss.Ten.fieldBesov
#check Strauss.Ten.fieldBesov_block_mem
#print axioms Strauss.Ten.fieldBesov_block_mem
#check Strauss.Ten.fieldBesov_mem
#print axioms Strauss.Ten.fieldBesov_mem
#check Strauss.Ten.fieldBesov_memLp
#print axioms Strauss.Ten.fieldBesov_memLp
#check Strauss.Ten.fieldBesov_eq
#print axioms Strauss.Ten.fieldBesov_eq
#check Strauss.Ten.fieldBesov_cast
#print axioms Strauss.Ten.fieldBesov_cast
#check Strauss.Ten.lpBesov_base
#print axioms Strauss.Ten.lpBesov_base

-- Strauss.Ten.TimeBesov
#check Strauss.Ten.timeBesov
#print axioms Strauss.Ten.timeBesov
#check Strauss.Ten.MemTimeBesov
#print axioms Strauss.Ten.MemTimeBesov
#check Strauss.Ten.aemeasurable_lpBesov
#print axioms Strauss.Ten.aemeasurable_lpBesov
#check Strauss.Ten.timeBesov_congr
#print axioms Strauss.Ten.timeBesov_congr
#check Strauss.Ten.timeBesov_ae_lt_top
#print axioms Strauss.Ten.timeBesov_ae_lt_top
#check Strauss.Ten.timeBesov_mono
#print axioms Strauss.Ten.timeBesov_mono
#check Strauss.Ten.memTimeBesov_mono
#print axioms Strauss.Ten.memTimeBesov_mono
#check Strauss.Ten.timeBesov_add
#print axioms Strauss.Ten.timeBesov_add
#check Strauss.Ten.timeBesov_embed
#print axioms Strauss.Ten.timeBesov_embed
#check Strauss.Ten.memLp_of_timeBesov
#print axioms Strauss.Ten.memLp_of_timeBesov

-- Strauss.Ten.WaveCast
#check Strauss.Ten.waveCast
#print axioms Strauss.Ten.waveCast
#check Strauss.Ten.Represents
#print axioms Strauss.Ten.Represents
#check Strauss.Ten.represents_add
#print axioms Strauss.Ten.represents_add
#check Strauss.Ten.represents_sub
#print axioms Strauss.Ten.represents_sub
#check Strauss.Ten.waveCast_meas
#print axioms Strauss.Ten.waveCast_meas
#check Strauss.Ten.represents_eLpNorm
#print axioms Strauss.Ten.represents_eLpNorm
#check Strauss.Ten.represents_timeBesov
#print axioms Strauss.Ten.represents_timeBesov
#check Strauss.Ten.waveCast_represents
#print axioms Strauss.Ten.waveCast_represents
#check Strauss.Ten.waveCast_besov
#print axioms Strauss.Ten.waveCast_besov

-- Strauss.Ten.TenPaths
#check Strauss.Ten.TenPoint
#print axioms Strauss.Ten.TenPoint
#check Strauss.Ten.TenPath
#print axioms Strauss.Ten.TenPath
#check Strauss.Ten.spaceSize
#print axioms Strauss.Ten.spaceSize
#check Strauss.Ten.pathSize
#print axioms Strauss.Ten.pathSize
#check Strauss.Ten.InTenBesov
#print axioms Strauss.Ten.InTenBesov
#check Strauss.Ten.realPath
#print axioms Strauss.Ten.realPath
#check Strauss.Ten.higherValue
#print axioms Strauss.Ten.higherValue
#check Strauss.Ten.higherSize
#print axioms Strauss.Ten.higherSize
#check Strauss.Ten.higher_embed
#print axioms Strauss.Ten.higher_embed
#check Strauss.Ten.timeExponent_pos
#print axioms Strauss.Ten.timeExponent_pos
#check Strauss.Ten.ten_ae_point
#print axioms Strauss.Ten.ten_ae_point
#check Strauss.Ten.ten_path_memLp
#print axioms Strauss.Ten.ten_path_memLp
#check Strauss.Ten.higher_meas
#print axioms Strauss.Ten.higher_meas
#check Strauss.Ten.higher_size_meas
#print axioms Strauss.Ten.higher_size_meas

-- Strauss.Ten.TimeEmbed
#check Strauss.Ten.higher_bounds
#print axioms Strauss.Ten.higher_bounds
#check Strauss.Ten.higher_point
#print axioms Strauss.Ten.higher_point
#check Strauss.Ten.time_embed
#print axioms Strauss.Ten.time_embed
#check Strauss.Ten.higher_time_mem
#print axioms Strauss.Ten.higher_time_mem

-- Strauss.Ten.PathForce
#check Strauss.Ten.pointForce
#print axioms Strauss.Ten.pointForce
#check Strauss.Ten.pathForce
#print axioms Strauss.Ten.pathForce
#check Strauss.Ten.pointForce_ae
#print axioms Strauss.Ten.pointForce_ae
#check Strauss.Ten.pointForce_real
#print axioms Strauss.Ten.pointForce_real
#check Strauss.Ten.pathForce_meas
#print axioms Strauss.Ten.pathForce_meas
#check Strauss.Ten.pathForce_real
#print axioms Strauss.Ten.pathForce_real
#check Strauss.Ten.pathForce_ae
#print axioms Strauss.Ten.pathForce_ae
#check Strauss.Ten.pointForce_bound
#print axioms Strauss.Ten.pointForce_bound

-- Strauss.Ten.TimePower
#check Strauss.Ten.pathSize_pow
#print axioms Strauss.Ten.pathSize_pow
#check Strauss.Ten.power_product_integral
#print axioms Strauss.Ten.power_product_integral

-- Strauss.Ten.TenForce
#check Strauss.Ten.force_integral
#print axioms Strauss.Ten.force_integral
#check Strauss.Ten.tenForce
#print axioms Strauss.Ten.tenForce

-- Strauss.Ten.TimeHolder
#check Strauss.Ten.time_conjugate
#print axioms Strauss.Ten.time_conjugate
#check Strauss.Ten.time_holder
#print axioms Strauss.Ten.time_holder

-- Strauss.Ten.ForceDiff
#check Strauss.Ten.pointForce_sub
#print axioms Strauss.Ten.pointForce_sub
#check Strauss.Ten.force_sub_integral
#print axioms Strauss.Ten.force_sub_integral

-- Strauss.Ten.TenDiff
#check Strauss.Ten.force_sub_holder
#print axioms Strauss.Ten.force_sub_holder
#check Strauss.Ten.tenDiff
#print axioms Strauss.Ten.tenDiff

-- Strauss.Ten.LinearPath
#check Strauss.Ten.freePath
#print axioms Strauss.Ten.freePath
#check Strauss.Ten.duhamelPath
#print axioms Strauss.Ten.duhamelPath
#check Strauss.Ten.linearSize
#print axioms Strauss.Ten.linearSize
#check Strauss.Ten.HighBound
#print axioms Strauss.Ten.HighBound
#check Strauss.Ten.LowBound
#print axioms Strauss.Ten.LowBound
#check Strauss.Ten.linear_bounds
#print axioms Strauss.Ten.linear_bounds

-- Strauss.Ten.LinearSum
#check Strauss.Ten.linearField
#print axioms Strauss.Ten.linearField
#check Strauss.Ten.linearField_eq
#print axioms Strauss.Ten.linearField_eq
#check Strauss.Ten.linearPath
#print axioms Strauss.Ten.linearPath
#check Strauss.Ten.linear_path_bound
#print axioms Strauss.Ten.linear_path_bound

-- Strauss.Ten.PaddedBlocks
#check Strauss.Ten.paddedBlocks
#print axioms Strauss.Ten.paddedBlocks
#check Strauss.Ten.paddedBlocks_apply
#print axioms Strauss.Ten.paddedBlocks_apply
#check Strauss.Ten.finiteBesov
#print axioms Strauss.Ten.finiteBesov
#check Strauss.Ten.finiteBesov_sq
#print axioms Strauss.Ten.finiteBesov_sq
#check Strauss.Ten.finiteBesov_formula
#print axioms Strauss.Ten.finiteBesov_formula
#check Strauss.Ten.continuous_finiteBesov
#print axioms Strauss.Ten.continuous_finiteBesov

-- Strauss.Ten.FiniteBound
#check Strauss.Ten.finiteCost
#print axioms Strauss.Ten.finiteCost
#check Strauss.Ten.finiteCost_nonneg
#print axioms Strauss.Ten.finiteCost_nonneg
#check Strauss.Ten.finiteBesov_nonneg
#print axioms Strauss.Ten.finiteBesov_nonneg
#check Strauss.Ten.finiteBesov_sub
#print axioms Strauss.Ten.finiteBesov_sub
#check Strauss.Ten.finiteBesov_le
#print axioms Strauss.Ten.finiteBesov_le

-- Strauss.Ten.FiniteLimit
#check Strauss.Ten.finiteBesov_enorm_sq
#print axioms Strauss.Ten.finiteBesov_enorm_sq
#check Strauss.Ten.finiteBesov_mono
#print axioms Strauss.Ten.finiteBesov_mono
#check Strauss.Ten.lpBesov_iSup
#print axioms Strauss.Ten.lpBesov_iSup
#check Strauss.Ten.finiteBesov_ite
#print axioms Strauss.Ten.finiteBesov_ite

-- Strauss.Ten.FiniteTime
#check Strauss.Ten.finiteBesov_zero
#print axioms Strauss.Ten.finiteBesov_zero
#check Strauss.Ten.finiteBesov_lipschitz
#print axioms Strauss.Ten.finiteBesov_lipschitz
#check Strauss.Ten.finiteTime
#print axioms Strauss.Ten.finiteTime
#check Strauss.Ten.finiteTime_ae
#print axioms Strauss.Ten.finiteTime_ae
#check Strauss.Ten.finiteTime_enorm
#print axioms Strauss.Ten.finiteTime_enorm
#check Strauss.Ten.finiteTime_sub
#print axioms Strauss.Ten.finiteTime_sub
#check Strauss.Ten.finiteTime_le
#print axioms Strauss.Ten.finiteTime_le
#check Strauss.Ten.continuous_finiteTime
#print axioms Strauss.Ten.continuous_finiteTime

-- Strauss.Ten.MonotoneTime
#check Strauss.Ten.finiteTime_le_full
#print axioms Strauss.Ten.finiteTime_le_full
#check Strauss.Ten.timeBesov_integral_iSup
#print axioms Strauss.Ten.timeBesov_integral_iSup
#check Strauss.Ten.timeBesov_le_of_finiteTime
#print axioms Strauss.Ten.timeBesov_le_of_finiteTime

-- Strauss.Ten.FiniteClosed
#check Strauss.Ten.finiteTime_tendsto
#print axioms Strauss.Ten.finiteTime_tendsto
#check Strauss.Ten.finiteTime_limit_le
#print axioms Strauss.Ten.finiteTime_limit_le
#check Strauss.Ten.timeBesov_limit_le
#print axioms Strauss.Ten.timeBesov_limit_le
#check Strauss.Ten.isClosed_timeBesov_le
#print axioms Strauss.Ten.isClosed_timeBesov_le
#check Strauss.Ten.timeBesov_limit_ae
#print axioms Strauss.Ten.timeBesov_limit_ae

-- Strauss.Ten.RealClosed
#check Strauss.Ten.isClosed_AEReal
#print axioms Strauss.Ten.isClosed_AEReal
#check Strauss.Ten.isClosed_realPath
#print axioms Strauss.Ten.isClosed_realPath
#check Strauss.Ten.AEReal_add
#print axioms Strauss.Ten.AEReal_add
#check Strauss.Ten.AEReal_zero
#print axioms Strauss.Ten.AEReal_zero
#check Strauss.Ten.realPath_congr
#print axioms Strauss.Ten.realPath_congr
#check Strauss.Ten.realPath_mono
#print axioms Strauss.Ten.realPath_mono
#check Strauss.Ten.realPath_zero
#print axioms Strauss.Ten.realPath_zero
#check Strauss.Ten.represents_real
#print axioms Strauss.Ten.represents_real

-- Strauss.Ten.BlockSeries
#check Strauss.Ten.mem_square_blocks
#print axioms Strauss.Ten.mem_square_blocks
#check Strauss.Ten.blockSeries
#print axioms Strauss.Ten.blockSeries
#check Strauss.Ten.blockSeries_apply
#print axioms Strauss.Ten.blockSeries_apply
#check Strauss.Ten.blockSeries_enorm
#print axioms Strauss.Ten.blockSeries_enorm
#check Strauss.Ten.paddedBlocks_tendsto
#print axioms Strauss.Ten.paddedBlocks_tendsto
#check Strauss.Ten.synthesize_blockSeries
#print axioms Strauss.Ten.synthesize_blockSeries

-- Strauss.Ten.BlockRange
#check Strauss.Ten.blockRange
#print axioms Strauss.Ten.blockRange
#check Strauss.Ten.blockSeries_mem
#print axioms Strauss.Ten.blockSeries_mem
#check Strauss.Ten.blockRange_closed
#print axioms Strauss.Ten.blockRange_closed
#check Strauss.Ten.StrongBesov
#print axioms Strauss.Ten.StrongBesov
#check Strauss.Ten.blockInclusion
#print axioms Strauss.Ten.blockInclusion
#check Strauss.Ten.blockInclusion_apply
#print axioms Strauss.Ten.blockInclusion_apply
#check Strauss.Ten.completeStrongBesov
#print axioms Strauss.Ten.completeStrongBesov

-- Strauss.Ten.BlockValue
#check Strauss.Ten.strongDown
#print axioms Strauss.Ten.strongDown
#check Strauss.Ten.strongDown_le
#print axioms Strauss.Ten.strongDown_le
#check Strauss.Ten.blockInclusion_isometry
#print axioms Strauss.Ten.blockInclusion_isometry
#check Strauss.Ten.strongDown_blocks
#print axioms Strauss.Ten.strongDown_blocks
#check Strauss.Ten.strongDown_mem
#print axioms Strauss.Ten.strongDown_mem
#check Strauss.Ten.strongDown_series
#print axioms Strauss.Ten.strongDown_series
#check Strauss.Ten.strongDown_enorm
#print axioms Strauss.Ten.strongDown_enorm
#check Strauss.Ten.strongDown_injective
#print axioms Strauss.Ten.strongDown_injective
#check Strauss.Ten.toStrong
#print axioms Strauss.Ten.toStrong
#check Strauss.Ten.strongDown_toStrong
#print axioms Strauss.Ten.strongDown_toStrong
#check Strauss.Ten.toStrong_enorm
#print axioms Strauss.Ten.toStrong_enorm
#check Strauss.Ten.toStrong_strongDown
#print axioms Strauss.Ten.toStrong_strongDown

-- Strauss.Ten.StrongMeas
#check Strauss.Ten.strongValue
#print axioms Strauss.Ten.strongValue
#check Strauss.Ten.strongValue_eq
#print axioms Strauss.Ten.strongValue_eq
#check Strauss.Ten.strongValue_top
#print axioms Strauss.Ten.strongValue_top
#check Strauss.Ten.strongValue_recover
#print axioms Strauss.Ten.strongValue_recover
#check Strauss.Ten.paddedBlocks_ae
#print axioms Strauss.Ten.paddedBlocks_ae
#check Strauss.Ten.strongValue_meas
#print axioms Strauss.Ten.strongValue_meas

-- Strauss.Ten.StrongTime
#check Strauss.Ten.timeBesov_eq_strong
#print axioms Strauss.Ten.timeBesov_eq_strong
#check Strauss.Ten.timeBesov_strong
#print axioms Strauss.Ten.timeBesov_strong
#check Strauss.Ten.memTimeBesov_of_strong
#print axioms Strauss.Ten.memTimeBesov_of_strong
#check Strauss.Ten.memTimeBesov_iff_strong
#print axioms Strauss.Ten.memTimeBesov_iff_strong
#check Strauss.Ten.strong_path_unique
#print axioms Strauss.Ten.strong_path_unique

-- Strauss.Ten.StrongBall
#check Strauss.Ten.timeDown
#print axioms Strauss.Ten.timeDown
#check Strauss.Ten.timeDown_ae
#print axioms Strauss.Ten.timeDown_ae
#check Strauss.Ten.timeDown_injective
#print axioms Strauss.Ten.timeDown_injective
#check Strauss.Ten.timeDown_size
#print axioms Strauss.Ten.timeDown_size
#check Strauss.Ten.strongBall
#print axioms Strauss.Ten.strongBall
#check Strauss.Ten.mem_strongBall
#print axioms Strauss.Ten.mem_strongBall
#check Strauss.Ten.strongBall_closed
#print axioms Strauss.Ten.strongBall_closed

-- Strauss.Ten.TenBall
#check Strauss.Ten.tenTime
#print axioms Strauss.Ten.tenTime
#check Strauss.Ten.tenTime_ne_top
#print axioms Strauss.Ten.tenTime_ne_top
#check Strauss.Ten.LowerPath
#print axioms Strauss.Ten.LowerPath
#check Strauss.Ten.iterBall
#print axioms Strauss.Ten.iterBall
#check Strauss.Ten.TenBall
#print axioms Strauss.Ten.TenBall
#check Strauss.Ten.tenBall_closed
#print axioms Strauss.Ten.tenBall_closed
#check Strauss.Ten.completeTenBall
#print axioms Strauss.Ten.completeTenBall
#check Strauss.Ten.mem_iterBall
#print axioms Strauss.Ten.mem_iterBall
#check Strauss.Ten.zero_mem_iterBall
#print axioms Strauss.Ten.zero_mem_iterBall
#check Strauss.Ten.ballZero
#print axioms Strauss.Ten.ballZero
#check Strauss.Ten.ball_real
#print axioms Strauss.Ten.ball_real
#check Strauss.Ten.ball_size
#print axioms Strauss.Ten.ball_size
#check Strauss.Ten.ball_besov
#print axioms Strauss.Ten.ball_besov
#check Strauss.Ten.ball_edist
#print axioms Strauss.Ten.ball_edist
#check Strauss.Ten.ball_dist
#print axioms Strauss.Ten.ball_dist
#check Strauss.Ten.ball_radius_zero
#print axioms Strauss.Ten.ball_radius_zero
#check Strauss.Ten.fact_tenTime
#print axioms Strauss.Ten.fact_tenTime

-- Strauss.Ten.SmallRadius
#check Strauss.Ten.ballRadius
#print axioms Strauss.Ten.ballRadius
#check Strauss.Ten.radiusLimit
#print axioms Strauss.Ten.radiusLimit
#check Strauss.Ten.epsilonLimit
#print axioms Strauss.Ten.epsilonLimit
#check Strauss.Ten.radiusLimit_pos
#print axioms Strauss.Ten.radiusLimit_pos
#check Strauss.Ten.epsilonLimit_pos
#print axioms Strauss.Ten.epsilonLimit_pos
#check Strauss.Ten.ballRadius_le
#print axioms Strauss.Ten.ballRadius_le
#check Strauss.Ten.radius_power_le
#print axioms Strauss.Ten.radius_power_le
#check Strauss.Ten.contraction_radius_bounds
#print axioms Strauss.Ten.contraction_radius_bounds
#check Strauss.Ten.radius_invariant
#print axioms Strauss.Ten.radius_invariant

-- Strauss.Ten.WaveReal
#check Strauss.Ten.embed_aeReal
#print axioms Strauss.Ten.embed_aeReal
#check Strauss.Ten.embed_project_eq
#print axioms Strauss.Ten.embed_project_eq
#check Strauss.Ten.wave_aeReal
#print axioms Strauss.Ten.wave_aeReal
#check Strauss.Ten.integral_aeReal
#print axioms Strauss.Ten.integral_aeReal
#check Strauss.Ten.duhamel_aeReal
#print axioms Strauss.Ten.duhamel_aeReal
#check Strauss.Ten.linearField_real
#print axioms Strauss.Ten.linearField_real

-- Strauss.Ten.DuhamelSub
#check Strauss.Ten.duhamel_sub
#print axioms Strauss.Ten.duhamel_sub
#check Strauss.Ten.linearField_sub
#print axioms Strauss.Ten.linearField_sub
#check Strauss.Ten.response_sub_le
#print axioms Strauss.Ten.response_sub_le
#check Strauss.Ten.linear_response_sub
#print axioms Strauss.Ten.linear_response_sub

-- Strauss.Ten.TenCosts
#check Strauss.Ten.tenC₀
#print axioms Strauss.Ten.tenC₀
#check Strauss.Ten.tenC₁
#print axioms Strauss.Ten.tenC₁
#check Strauss.Ten.tenC₂
#print axioms Strauss.Ten.tenC₂
#check Strauss.Ten.tenC₀_ge
#print axioms Strauss.Ten.tenC₀_ge
#check Strauss.Ten.tenC₁_ge
#print axioms Strauss.Ten.tenC₁_ge
#check Strauss.Ten.tenC₂_ge
#print axioms Strauss.Ten.tenC₂_ge
#check Strauss.Ten.tenC₀_pos
#print axioms Strauss.Ten.tenC₀_pos
#check Strauss.Ten.tenC₁_pos
#print axioms Strauss.Ten.tenC₁_pos
#check Strauss.Ten.tenC₂_pos
#print axioms Strauss.Ten.tenC₂_pos
#check Strauss.Ten.ten_high
#print axioms Strauss.Ten.ten_high
#check Strauss.Ten.ten_low
#print axioms Strauss.Ten.ten_low
#check Strauss.Ten.ten_force
#print axioms Strauss.Ten.ten_force
#check Strauss.Ten.ten_diff
#print axioms Strauss.Ten.ten_diff

-- Strauss.Ten.DataScale
#check Strauss.Ten.memHs_real_smul
#print axioms Strauss.Ten.memHs_real_smul
#check Strauss.Ten.eHsNorm_of_mem
#print axioms Strauss.Ten.eHsNorm_of_mem
#check Strauss.Ten.AEReal_smul
#print axioms Strauss.Ten.AEReal_smul
#check Strauss.Ten.dataSize
#print axioms Strauss.Ten.dataSize
#check Strauss.Ten.dataSize_nonneg
#print axioms Strauss.Ten.dataSize_nonneg
#check Strauss.Ten.scaled_size
#print axioms Strauss.Ten.scaled_size
#check Strauss.Ten.tenRadius
#print axioms Strauss.Ten.tenRadius
#check Strauss.Ten.tenLimit
#print axioms Strauss.Ten.tenLimit
#check Strauss.Ten.tenEpsilon
#print axioms Strauss.Ten.tenEpsilon
#check Strauss.Ten.tenEpsilon_pos
#print axioms Strauss.Ten.tenEpsilon_pos
#check Strauss.Ten.tenRadius_le
#print axioms Strauss.Ten.tenRadius_le
#check Strauss.Ten.scaled_half
#print axioms Strauss.Ten.scaled_half

-- Strauss.Ten.Iteration
#check Strauss.Ten.iteratePath
#print axioms Strauss.Ten.iteratePath
#check Strauss.Ten.iterateField
#print axioms Strauss.Ten.iterateField
#check Strauss.Ten.iteration_result
#print axioms Strauss.Ten.iteration_result
#check Strauss.Ten.iteration_estimate
#print axioms Strauss.Ten.iteration_estimate

-- Strauss.Ten.BallDiff
#check Strauss.Ten.response_factor
#print axioms Strauss.Ten.response_factor
#check Strauss.Ten.iteration_difference
#print axioms Strauss.Ten.iteration_difference

-- Strauss.Ten.BallMap
#check Strauss.Ten.ten_radius_bounds
#print axioms Strauss.Ten.ten_radius_bounds
#check Strauss.Ten.ball_of_path
#print axioms Strauss.Ten.ball_of_path
#check Strauss.Ten.IsBallMap
#print axioms Strauss.Ten.IsBallMap
#check Strauss.Ten.exists_ballMap
#print axioms Strauss.Ten.exists_ballMap

-- Strauss.Ten.TenFixed
#check Strauss.Ten.half_coercion
#print axioms Strauss.Ten.half_coercion
#check Strauss.Ten.ball_contraction
#print axioms Strauss.Ten.ball_contraction
#check Strauss.Ten.ten_fixedPoint
#print axioms Strauss.Ten.ten_fixedPoint

-- Strauss.Ten.TenNorm
#check Strauss.Ten.tenEmbedCost
#print axioms Strauss.Ten.tenEmbedCost
#check Strauss.Ten.tenEmbedCost_pos
#print axioms Strauss.Ten.tenEmbedCost_pos
#check Strauss.Ten.tenCp
#print axioms Strauss.Ten.tenCp
#check Strauss.Ten.tenCp_pos
#print axioms Strauss.Ten.tenCp_pos
#check Strauss.Ten.spacetimeSize
#print axioms Strauss.Ten.spacetimeSize
#check Strauss.Ten.higher_represents
#print axioms Strauss.Ten.higher_represents
#check Strauss.Ten.spacetime_estimate
#print axioms Strauss.Ten.spacetime_estimate
#check Strauss.Ten.ten_bound
#print axioms Strauss.Ten.ten_bound

-- Strauss.Ten.ZeroData
#check Strauss.Ten.hsNorm_zero_data
#print axioms Strauss.Ten.hsNorm_zero_data
#check Strauss.Ten.duhamel_ae_zero
#print axioms Strauss.Ten.duhamel_ae_zero
#check Strauss.Ten.tenRadius_zero
#print axioms Strauss.Ten.tenRadius_zero
#check Strauss.Ten.force_zero_ball
#print axioms Strauss.Ten.force_zero_ball
#check Strauss.Ten.zero_data_field
#print axioms Strauss.Ten.zero_data_field

-- Strauss.Ten.IntegralPath
#check Strauss.Ten.PowerOf
#print axioms Strauss.Ten.PowerOf
#check Strauss.Ten.IsIntegralPath
#print axioms Strauss.Ten.IsIntegralPath
#check Strauss.Ten.represents_force
#print axioms Strauss.Ten.represents_force
#check Strauss.Ten.integral_forcing
#print axioms Strauss.Ten.integral_forcing
#check Strauss.Ten.integral_field_real
#print axioms Strauss.Ten.integral_field_real
#check Strauss.Ten.integral_equation
#print axioms Strauss.Ten.integral_equation

-- Strauss.Ten.TenMild
#check Strauss.Ten.IsPicardLimit
#print axioms Strauss.Ten.IsPicardLimit
#check Strauss.Ten.ten_mild
#print axioms Strauss.Ten.ten_mild

-- Strauss.Ten.PairMass
#check Strauss.Ten.higherNorm
#print axioms Strauss.Ten.higherNorm
#check Strauss.Ten.pairMass
#print axioms Strauss.Ten.pairMass
#check Strauss.Ten.higherNorm_power
#print axioms Strauss.Ten.higherNorm_power
#check Strauss.Ten.pairMass_integral
#print axioms Strauss.Ten.pairMass_integral
#check Strauss.Ten.pairMass_integrable
#print axioms Strauss.Ten.pairMass_integrable
#check Strauss.Ten.pairMass_small
#print axioms Strauss.Ten.pairMass_small

-- Strauss.Ten.ShortTime
#check Strauss.Ten.closedTime
#print axioms Strauss.Ten.closedTime
#check Strauss.Ten.closedTime_forward
#print axioms Strauss.Ten.closedTime_forward
#check Strauss.Ten.closedTime_mono
#print axioms Strauss.Ten.closedTime_mono
#check Strauss.Ten.integral_path_mono
#print axioms Strauss.Ten.integral_path_mono
#check Strauss.Ten.exists_mass_threshold
#print axioms Strauss.Ten.exists_mass_threshold
#check Strauss.Ten.exists_short_length
#print axioms Strauss.Ten.exists_short_length

-- Strauss.Ten.CancelPast
#check Strauss.Ten.closedTime_source
#print axioms Strauss.Ten.closedTime_source
#check Strauss.Ten.extendSource_integrable
#print axioms Strauss.Ten.extendSource_integrable
#check Strauss.Ten.extendSource_size
#print axioms Strauss.Ten.extendSource_size
#check Strauss.Ten.cancel_past
#print axioms Strauss.Ten.cancel_past
#check Strauss.Ten.cancel_linear
#print axioms Strauss.Ten.cancel_linear

-- Strauss.Ten.ShortUnique
#check Strauss.Ten.integral_path_source
#print axioms Strauss.Ten.integral_path_source
#check Strauss.Ten.short_response
#print axioms Strauss.Ten.short_response
#check Strauss.Ten.short_difference
#print axioms Strauss.Ten.short_difference
#check Strauss.Ten.eq_zero_of_half
#print axioms Strauss.Ten.eq_zero_of_half
#check Strauss.Ten.short_unique
#print axioms Strauss.Ten.short_unique

-- Strauss.Ten.TimeGrid
#check Strauss.Ten.gridTime
#print axioms Strauss.Ten.gridTime
#check Strauss.Ten.exists_time_grid
#print axioms Strauss.Ten.exists_time_grid
#check Strauss.Ten.time_grid_induction
#print axioms Strauss.Ten.time_grid_induction

-- Strauss.Ten.LocalUnique
#check Strauss.Ten.finite_unique
#print axioms Strauss.Ten.finite_unique
#check Strauss.Ten.pathForce_congr
#print axioms Strauss.Ten.pathForce_congr
#check Strauss.Ten.field_eq_of_ae
#print axioms Strauss.Ten.field_eq_of_ae
#check Strauss.Ten.LocalIntegralPath
#print axioms Strauss.Ten.LocalIntegralPath
#check Strauss.Ten.local_of_global
#print axioms Strauss.Ten.local_of_global
#check Strauss.Ten.ae_forward_of_finite
#print axioms Strauss.Ten.ae_forward_of_finite
#check Strauss.Ten.local_unique
#print axioms Strauss.Ten.local_unique

-- Strauss.Ten.SameCurve
#check Strauss.Ten.same_curve
#print axioms Strauss.Ten.same_curve
#check Strauss.Ten.same_curve_product
#print axioms Strauss.Ten.same_curve_product
#check Strauss.Ten.integral_curve_unique
#print axioms Strauss.Ten.integral_curve_unique
#check Strauss.Ten.local_curve_unique
#print axioms Strauss.Ten.local_curve_unique

-- Strauss.Ten.GainBound
#check Strauss.Ten.weight_one_sqrt
#print axioms Strauss.Ten.weight_one_sqrt
#check Strauss.Ten.weight_one_low
#print axioms Strauss.Ten.weight_one_low
#check Strauss.Ten.weight_one_high
#print axioms Strauss.Ten.weight_one_high
#check Strauss.Ten.freq_sine_le_one
#print axioms Strauss.Ten.freq_sine_le_one
#check Strauss.Ten.high_sine_norm
#print axioms Strauss.Ten.high_sine_norm
#check Strauss.Ten.gainSymbol
#print axioms Strauss.Ten.gainSymbol
#check Strauss.Ten.gainBound
#print axioms Strauss.Ten.gainBound
#check Strauss.Ten.gainBound_nonneg
#print axioms Strauss.Ten.gainBound_nonneg
#check Strauss.Ten.gainSymbol_bound
#print axioms Strauss.Ten.gainSymbol_bound

-- Strauss.Ten.SymbolOp
#check Strauss.Ten.symbolOp
#print axioms Strauss.Ten.symbolOp
#check Strauss.Ten.symbolOp_ae
#print axioms Strauss.Ten.symbolOp_ae
#check Strauss.Ten.symbolOp_bound
#print axioms Strauss.Ten.symbolOp_bound
#check Strauss.Ten.symbolOp_continuous
#print axioms Strauss.Ten.symbolOp_continuous
#check Strauss.Ten.symbolOp_joint
#print axioms Strauss.Ten.symbolOp_joint

-- Strauss.Ten.TraceOp
#check Strauss.Ten.continuous_gainSymbol
#print axioms Strauss.Ten.continuous_gainSymbol
#check Strauss.Ten.gainSymbol_mem
#print axioms Strauss.Ten.gainSymbol_mem
#check Strauss.Ten.gainOp
#print axioms Strauss.Ten.gainOp
#check Strauss.Ten.cosOp
#print axioms Strauss.Ten.cosOp
#check Strauss.Ten.sinOp
#print axioms Strauss.Ten.sinOp
#check Strauss.Ten.gainOp_ae
#print axioms Strauss.Ten.gainOp_ae
#check Strauss.Ten.cosOp_ae
#print axioms Strauss.Ten.cosOp_ae
#check Strauss.Ten.sinOp_ae
#print axioms Strauss.Ten.sinOp_ae
#check Strauss.Ten.gainOp_bound
#print axioms Strauss.Ten.gainOp_bound
#check Strauss.Ten.cosOp_bound
#print axioms Strauss.Ten.cosOp_bound
#check Strauss.Ten.sinOp_bound
#print axioms Strauss.Ten.sinOp_bound
#check Strauss.Ten.continuous_sinOp
#print axioms Strauss.Ten.continuous_sinOp
#check Strauss.Ten.continuous_cosOp
#print axioms Strauss.Ten.continuous_cosOp
#check Strauss.Ten.continuous_gainOp
#print axioms Strauss.Ten.continuous_gainOp

-- Strauss.Ten.TraceHs
#check Strauss.Ten.hsValue_norm
#print axioms Strauss.Ten.hsValue_norm
#check Strauss.Ten.hsValue_of_ae
#print axioms Strauss.Ten.hsValue_of_ae
#check Strauss.Ten.waveCos_hs
#print axioms Strauss.Ten.waveCos_hs
#check Strauss.Ten.waveSin_hs
#print axioms Strauss.Ten.waveSin_hs
#check Strauss.Ten.waveSin_gain
#print axioms Strauss.Ten.waveSin_gain
#check Strauss.Ten.waveSin_hs_bound
#print axioms Strauss.Ten.waveSin_hs_bound
#check Strauss.Ten.waveCos_hs_bound
#print axioms Strauss.Ten.waveCos_hs_bound
#check Strauss.Ten.continuous_hs_gain
#print axioms Strauss.Ten.continuous_hs_gain
#check Strauss.Ten.continuous_hs_cos
#print axioms Strauss.Ten.continuous_hs_cos

-- Strauss.Ten.Delayed
#check Strauss.Ten.delayed
#print axioms Strauss.Ten.delayed
#check Strauss.Ten.opIntegral
#print axioms Strauss.Ten.opIntegral
#check Strauss.Ten.delayed_eq
#print axioms Strauss.Ten.delayed_eq
#check Strauss.Ten.opIntegral_fixed
#print axioms Strauss.Ten.opIntegral_fixed
#check Strauss.Ten.delayed_bound
#print axioms Strauss.Ten.delayed_bound
#check Strauss.Ten.delayed_meas
#print axioms Strauss.Ten.delayed_meas
#check Strauss.Ten.delayed_integrable
#print axioms Strauss.Ten.delayed_integrable
#check Strauss.Ten.delayed_continuousAt
#print axioms Strauss.Ten.delayed_continuousAt
#check Strauss.Ten.continuousOn_opIntegral
#print axioms Strauss.Ten.continuousOn_opIntegral

-- Strauss.Ten.OpIntegral
#check Strauss.Ten.time_difference_mem
#print axioms Strauss.Ten.time_difference_mem
#check Strauss.Ten.opInterval_integrable
#print axioms Strauss.Ten.opInterval_integrable
#check Strauss.Ten.opIntegral_bound
#print axioms Strauss.Ten.opIntegral_bound
#check Strauss.Ten.opIntegral_hs
#print axioms Strauss.Ten.opIntegral_hs

-- Strauss.Ten.TraceForcing
#check Strauss.Ten.duhamelVelocity
#print axioms Strauss.Ten.duhamelVelocity
#check Strauss.Ten.duhamelVelocity_eq
#print axioms Strauss.Ten.duhamelVelocity_eq
#check Strauss.Ten.duhamelVelocity_zero
#print axioms Strauss.Ten.duhamelVelocity_zero
#check Strauss.Ten.duhamel_opIntegral
#print axioms Strauss.Ten.duhamel_opIntegral
#check Strauss.Ten.gain_bound_on
#print axioms Strauss.Ten.gain_bound_on
#check Strauss.Ten.sin_bound_on
#print axioms Strauss.Ten.sin_bound_on
#check Strauss.Ten.cos_bound_on
#print axioms Strauss.Ten.cos_bound_on
#check Strauss.Ten.duhamel_gain
#print axioms Strauss.Ten.duhamel_gain
#check Strauss.Ten.duhamel_hs
#print axioms Strauss.Ten.duhamel_hs
#check Strauss.Ten.duhamelVelocity_hs
#print axioms Strauss.Ten.duhamelVelocity_hs
#check Strauss.Ten.continuousOn_duhamel_gain
#print axioms Strauss.Ten.continuousOn_duhamel_gain
#check Strauss.Ten.continuousOn_duhamelVelocity_hs
#print axioms Strauss.Ten.continuousOn_duhamelVelocity_hs

-- Strauss.Ten.CosPrimitive
#check Strauss.Ten.integral_waveCos
#print axioms Strauss.Ten.integral_waveCos
#check Strauss.Ten.cosOp_fourier
#print axioms Strauss.Ten.cosOp_fourier
#check Strauss.Ten.sinOp_fourier
#print axioms Strauss.Ten.sinOp_fourier
#check Strauss.Ten.integral_cosOp
#print axioms Strauss.Ten.integral_cosOp

-- Strauss.Ten.Triangle
#check Strauss.Ten.closedTime_finite
#print axioms Strauss.Ten.closedTime_finite
#check Strauss.Ten.closedTime_length
#print axioms Strauss.Ten.closedTime_length
#check Strauss.Ten.triangle_meas
#print axioms Strauss.Ten.triangle_meas
#check Strauss.Ten.triangle_bound
#print axioms Strauss.Ten.triangle_bound
#check Strauss.Ten.triangle_integrable
#print axioms Strauss.Ten.triangle_integrable
#check Strauss.Ten.triangle_norm
#print axioms Strauss.Ten.triangle_norm

-- Strauss.Ten.TraceFubini
#check Strauss.Ten.interval_eq_closed
#print axioms Strauss.Ten.interval_eq_closed
#check Strauss.Ten.triangle_column
#print axioms Strauss.Ten.triangle_column
#check Strauss.Ten.triangle_fubini
#print axioms Strauss.Ten.triangle_fubini
#check Strauss.Ten.duhamel_velocity_primitive
#print axioms Strauss.Ten.duhamel_velocity_primitive

-- Strauss.Ten.TimeTrace
#check Strauss.Ten.HasTimeTrace.c1
#print axioms Strauss.Ten.HasTimeTrace.c1
#check Strauss.Ten.duhamel_derivative
#print axioms Strauss.Ten.duhamel_derivative
#check Strauss.Ten.duhamel_timeTrace
#print axioms Strauss.Ten.duhamel_timeTrace
#check Strauss.Ten.duhamel_c1
#print axioms Strauss.Ten.duhamel_c1
#check Strauss.Ten.duhamel_initial
#print axioms Strauss.Ten.duhamel_initial
#check Strauss.Ten.HasTimeTrace
#print axioms Strauss.Ten.HasTimeTrace
#check Strauss.Ten.HasTimeTrace.mk
#print axioms Strauss.Ten.HasTimeTrace.mk
#check Strauss.Ten.HasTimeTrace.high
#print axioms Strauss.Ten.HasTimeTrace.high
#check Strauss.Ten.HasTimeTrace.low
#print axioms Strauss.Ten.HasTimeTrace.low
#check Strauss.Ten.HasTimeTrace.velocity
#print axioms Strauss.Ten.HasTimeTrace.velocity
#check Strauss.Ten.HasTimeTrace.continuous_high
#print axioms Strauss.Ten.HasTimeTrace.continuous_high
#check Strauss.Ten.HasTimeTrace.continuous_velocity
#print axioms Strauss.Ten.HasTimeTrace.continuous_velocity
#check Strauss.Ten.HasTimeTrace.derivative
#print axioms Strauss.Ten.HasTimeTrace.derivative

-- Strauss.Ten.PhysicalTrace
#check Strauss.Ten.hs_continuousOn
#print axioms Strauss.Ten.hs_continuousOn
#check Strauss.Ten.HasTimeTrace.space_continuous
#print axioms Strauss.Ten.HasTimeTrace.space_continuous
#check Strauss.Ten.HasTimeTrace.velocity_continuous
#print axioms Strauss.Ten.HasTimeTrace.velocity_continuous
#check Strauss.Ten.HasTimeTrace.physical_deriv
#print axioms Strauss.Ten.HasTimeTrace.physical_deriv
#check Strauss.Ten.trace_unique
#print axioms Strauss.Ten.trace_unique
#check Strauss.Ten.duhamel_trace_unique
#print axioms Strauss.Ten.duhamel_trace_unique

-- Strauss.Ten.TraceBound
#check Strauss.Ten.timeHs_real
#print axioms Strauss.Ten.timeHs_real
#check Strauss.Ten.integral_hsValue_norm
#print axioms Strauss.Ten.integral_hsValue_norm
#check Strauss.Ten.integral_hsNorm_le
#print axioms Strauss.Ten.integral_hsNorm_le
#check Strauss.Ten.duhamel_trace_bound
#print axioms Strauss.Ten.duhamel_trace_bound
#check Strauss.Ten.duhamel_l2_bound
#print axioms Strauss.Ten.duhamel_l2_bound

-- Strauss.Ten.StrongTrace
#check Strauss.Ten.HasLap
#print axioms Strauss.Ten.HasLap
#check Strauss.Ten.hasLap_zero
#print axioms Strauss.Ten.hasLap_zero
#check Strauss.Ten.hasLap_schwartz
#print axioms Strauss.Ten.hasLap_schwartz
#check Strauss.Ten.HasLap.symmetry
#print axioms Strauss.Ten.HasLap.symmetry
#check Strauss.Ten.velocity_derivative
#print axioms Strauss.Ten.velocity_derivative
#check Strauss.Ten.duhamel_laplacian
#print axioms Strauss.Ten.duhamel_laplacian
#check Strauss.Ten.duhamel_strong
#print axioms Strauss.Ten.duhamel_strong

-- Strauss.Ten.DenseTensor
#check Strauss.Ten.compactHsValues
#print axioms Strauss.Ten.compactHsValues
#check Strauss.Ten.dense_compactHsValues
#print axioms Strauss.Ten.dense_compactHsValues
#check Strauss.Ten.compactTimeValues
#print axioms Strauss.Ten.compactTimeValues
#check Strauss.Ten.dense_compactTimeValues
#print axioms Strauss.Ten.dense_compactTimeValues
#check Strauss.Ten.compactTensorValues
#print axioms Strauss.Ten.compactTensorValues
#check Strauss.Ten.dense_compactTensorValues
#print axioms Strauss.Ten.dense_compactTensorValues

-- Strauss.Ten.CompactSource
#check Strauss.Ten.CompactSource
#print axioms Strauss.Ten.CompactSource
#check Strauss.Ten.compactSource_zero
#print axioms Strauss.Ten.compactSource_zero
#check Strauss.Ten.CompactSource.add
#print axioms Strauss.Ten.CompactSource.add
#check Strauss.Ten.CompactSource.smul
#print axioms Strauss.Ten.CompactSource.smul
#check Strauss.Ten.compactSource_tensor
#print axioms Strauss.Ten.compactSource_tensor

-- Strauss.Ten.TensorSource
#check Strauss.Ten.sourceCurve
#print axioms Strauss.Ten.sourceCurve
#check Strauss.Ten.compactTensor_realize
#print axioms Strauss.Ten.compactTensor_realize
#check Strauss.Ten.compactTensor_weighted
#print axioms Strauss.Ten.compactTensor_weighted

-- Strauss.Ten.SourceDense
#check Strauss.Ten.hsValue_sub
#print axioms Strauss.Ten.hsValue_sub
#check Strauss.Ten.IntegrableHs.sub
#print axioms Strauss.Ten.IntegrableHs.sub
#check Strauss.Ten.sourceCurve_integrableHs
#print axioms Strauss.Ten.sourceCurve_integrableHs
#check Strauss.Ten.timeHs_sub_eq
#print axioms Strauss.Ten.timeHs_sub_eq
#check Strauss.Ten.compact_source_dense
#print axioms Strauss.Ten.compact_source_dense

-- Strauss.Ten.SourceStrong
#check Strauss.Ten.sourceLap
#print axioms Strauss.Ten.sourceLap
#check Strauss.Ten.sourceCurve_laplacian
#print axioms Strauss.Ten.sourceCurve_laplacian
#check Strauss.Ten.CompactSource.continuous_curve
#print axioms Strauss.Ten.CompactSource.continuous_curve
#check Strauss.Ten.CompactSource.continuous_lap
#print axioms Strauss.Ten.CompactSource.continuous_lap
#check Strauss.Ten.CompactSource.continuous_duhamel
#print axioms Strauss.Ten.CompactSource.continuous_duhamel
#check Strauss.Ten.CompactSource.continuous_acceleration
#print axioms Strauss.Ten.CompactSource.continuous_acceleration
#check Strauss.Ten.CompactSource.strong
#print axioms Strauss.Ten.CompactSource.strong

-- Strauss.Ten.WaveGreen
#check Strauss.Ten.wave_boundary_deriv
#print axioms Strauss.Ten.wave_boundary_deriv
#check Strauss.Ten.wave_green
#print axioms Strauss.Ten.wave_green
#check Strauss.Ten.wave_initial_green
#print axioms Strauss.Ten.wave_initial_green
#check Strauss.Ten.CompactSource.duhamel_green
#print axioms Strauss.Ten.CompactSource.duhamel_green

-- Strauss.Ten.TimePairing
#check Strauss.Ten.continuousOn_mem_top
#print axioms Strauss.Ten.continuousOn_mem_top
#check Strauss.Ten.time_inner_integrable
#print axioms Strauss.Ten.time_inner_integrable
#check Strauss.Ten.time_inner_bound
#print axioms Strauss.Ten.time_inner_bound
#check Strauss.Ten.time_inner_tendsto
#print axioms Strauss.Ten.time_inner_tendsto

-- Strauss.Ten.TraceDifference
#check Strauss.Ten.source_l1_bound
#print axioms Strauss.Ten.source_l1_bound
#check Strauss.Ten.interval_of_closed
#print axioms Strauss.Ten.interval_of_closed
#check Strauss.Ten.cos_interval
#print axioms Strauss.Ten.cos_interval
#check Strauss.Ten.duhamelVelocity_sub
#print axioms Strauss.Ten.duhamelVelocity_sub
#check Strauss.Ten.trace_difference
#print axioms Strauss.Ten.trace_difference
#check Strauss.Ten.duhamel_time_integrable
#print axioms Strauss.Ten.duhamel_time_integrable
#check Strauss.Ten.trace_l1_difference
#print axioms Strauss.Ten.trace_l1_difference

-- Strauss.Ten.TraceLimit
#check Strauss.Ten.source_l1_limit
#print axioms Strauss.Ten.source_l1_limit
#check Strauss.Ten.duhamel_l1_limit
#print axioms Strauss.Ten.duhamel_l1_limit
#check Strauss.Ten.trace_limit
#print axioms Strauss.Ten.trace_limit

-- Strauss.Ten.DuhamelGreen
#check Strauss.Ten.duhamel_green
#print axioms Strauss.Ten.duhamel_green
#check Strauss.Ten.duhamel_green_zero
#print axioms Strauss.Ten.duhamel_green_zero

-- Strauss.Ten.TestDerivative
#check Strauss.Ten.testSlice_derivative
#print axioms Strauss.Ten.testSlice_derivative

-- Strauss.Ten.TestOperators
#check Strauss.Ten.testDt
#print axioms Strauss.Ten.testDt
#check Strauss.Ten.testLap
#print axioms Strauss.Ten.testLap
#check Strauss.Ten.testBox
#print axioms Strauss.Ten.testBox
#check Strauss.Ten.testDt_point
#print axioms Strauss.Ten.testDt_point
#check Strauss.Ten.testDt_smooth
#print axioms Strauss.Ten.testDt_smooth
#check Strauss.Ten.testLap_smooth
#print axioms Strauss.Ten.testLap_smooth
#check Strauss.Ten.testBox_smooth
#print axioms Strauss.Ten.testBox_smooth
#check Strauss.Ten.testDt_compact
#print axioms Strauss.Ten.testDt_compact
#check Strauss.Ten.testLap_compact
#print axioms Strauss.Ten.testLap_compact
#check Strauss.Ten.testBox_compact
#print axioms Strauss.Ten.testBox_compact

-- Strauss.Ten.TestEquation
#check Strauss.Ten.testCurve
#print axioms Strauss.Ten.testCurve
#check Strauss.Ten.testCurve_ae
#print axioms Strauss.Ten.testCurve_ae
#check Strauss.Ten.testCurve_continuous
#print axioms Strauss.Ten.testCurve_continuous
#check Strauss.Ten.testCurve_compact
#print axioms Strauss.Ten.testCurve_compact
#check Strauss.Ten.testCurve_derivative
#print axioms Strauss.Ten.testCurve_derivative
#check Strauss.Ten.testCurve_lap
#print axioms Strauss.Ten.testCurve_lap
#check Strauss.Ten.testCurve_equation
#print axioms Strauss.Ten.testCurve_equation

-- Strauss.Ten.FreeGreen
#check Strauss.Ten.free_green_zero
#print axioms Strauss.Ten.free_green_zero
#check Strauss.Ten.mild_green_zero
#print axioms Strauss.Ten.mild_green_zero

-- Strauss.Ten.TestTerminal
#check Strauss.Ten.testCurve_eventually
#print axioms Strauss.Ten.testCurve_eventually
#check Strauss.Ten.testCurve_terminal
#print axioms Strauss.Ten.testCurve_terminal
#check Strauss.Ten.IntegrableHs.restrict_time
#print axioms Strauss.Ten.IntegrableHs.restrict_time
#check Strauss.Ten.forward_after_zero
#print axioms Strauss.Ten.forward_after_zero

-- Strauss.Ten.TestWeak
#check Strauss.Ten.testPairing
#print axioms Strauss.Ten.testPairing
#check Strauss.Ten.testPairing_integrable
#print axioms Strauss.Ten.testPairing_integrable
#check Strauss.Ten.testPairing_forward
#print axioms Strauss.Ten.testPairing_forward

-- Strauss.Ten.RealTest
#check Strauss.Ten.complexTest
#print axioms Strauss.Ten.complexTest
#check Strauss.Ten.complexTest_smooth
#print axioms Strauss.Ten.complexTest_smooth
#check Strauss.Ten.complexTest_compact
#print axioms Strauss.Ten.complexTest_compact
#check Strauss.Ten.complexTest_dt
#print axioms Strauss.Ten.complexTest_dt
#check Strauss.Ten.complexTest_lap
#print axioms Strauss.Ten.complexTest_lap
#check Strauss.Ten.complexTest_box
#print axioms Strauss.Ten.complexTest_box
#check Strauss.Ten.complexTest_dt_ae
#print axioms Strauss.Ten.complexTest_dt_ae
#check Strauss.Ten.complexTest_box_ae
#print axioms Strauss.Ten.complexTest_box_ae

-- Strauss.Ten.TestInner
#check Strauss.Ten.integral_real_of_ae
#print axioms Strauss.Ten.integral_real_of_ae
#check Strauss.Ten.test_inner_real
#print axioms Strauss.Ten.test_inner_real
#check Strauss.Ten.test_inner_diff
#print axioms Strauss.Ten.test_inner_diff

-- Strauss.Ten.RealWeak
#check Strauss.Ten.complexTest_ae
#print axioms Strauss.Ten.complexTest_ae
#check Strauss.Ten.testPairing_real
#print axioms Strauss.Ten.testPairing_real
#check Strauss.Ten.test_initial_real
#print axioms Strauss.Ten.test_initial_real
#check Strauss.Ten.real_weak_integral
#print axioms Strauss.Ten.real_weak_integral

-- Strauss.Ten.Exterior
#check Strauss.Ten.InRadius
#print axioms Strauss.Ten.InRadius
#check Strauss.Ten.InRadius.congr
#print axioms Strauss.Ten.InRadius.congr
#check Strauss.Ten.measurable_exterior
#print axioms Strauss.Ten.measurable_exterior
#check Strauss.Ten.exterior
#print axioms Strauss.Ten.exterior
#check Strauss.Ten.norm_exterior_le
#print axioms Strauss.Ten.norm_exterior_le
#check Strauss.Ten.exterior_eq_zero
#print axioms Strauss.Ten.exterior_eq_zero
#check Strauss.Ten.radius_zero
#print axioms Strauss.Ten.radius_zero
#check Strauss.Ten.InRadius.add
#print axioms Strauss.Ten.InRadius.add
#check Strauss.Ten.InRadius.smul
#print axioms Strauss.Ten.InRadius.smul

-- Strauss.Ten.RadiusWave
#check Strauss.Ten.realPartLp
#print axioms Strauss.Ten.realPartLp
#check Strauss.Ten.InRadius.realPart
#print axioms Strauss.Ten.InRadius.realPart
#check Strauss.Ten.split_L2
#print axioms Strauss.Ten.split_L2
#check Strauss.Ten.split_wave
#print axioms Strauss.Ten.split_wave
#check Strauss.Ten.wave_radius
#print axioms Strauss.Ten.wave_radius

-- Strauss.Ten.DuhamelCone
#check Strauss.Ten.wave_lag_radius
#print axioms Strauss.Ten.wave_lag_radius
#check Strauss.Ten.duhamel_radius_of_integrable
#print axioms Strauss.Ten.duhamel_radius_of_integrable
#check Strauss.Ten.duhamel_radius
#print axioms Strauss.Ten.duhamel_radius

-- Strauss.Ten.DuhamelTrace
#check Strauss.Ten.duhamel_test
#print axioms Strauss.Ten.duhamel_test
#check Strauss.Ten.duhamelTrace
#print axioms Strauss.Ten.duhamelTrace

-- Strauss.Ten.PicardCone
#check Strauss.Ten.InCone
#print axioms Strauss.Ten.InCone
#check Strauss.Ten.force_cone
#print axioms Strauss.Ten.force_cone
#check Strauss.Ten.iterate_radius
#print axioms Strauss.Ten.iterate_radius
#check Strauss.Ten.zero_cone
#print axioms Strauss.Ten.zero_cone
#check Strauss.Ten.picard_cone
#print axioms Strauss.Ten.picard_cone

-- Strauss.Ten.ConeLimit
#check Strauss.Ten.radius_limit
#print axioms Strauss.Ten.radius_limit
#check Strauss.Ten.cone_limit
#print axioms Strauss.Ten.cone_limit
#check Strauss.Ten.picard_limit_cone
#print axioms Strauss.Ten.picard_limit_cone

-- Strauss.Ten.ConeTest
#check Strauss.Ten.exterior_test_slab
#print axioms Strauss.Ten.exterior_test_slab
#check Strauss.Ten.spatial_test_eq
#print axioms Strauss.Ten.spatial_test_eq
#check Strauss.Ten.spatial_test_continuous
#print axioms Strauss.Ten.spatial_test_continuous
#check Strauss.Ten.spatial_test_zero
#print axioms Strauss.Ten.spatial_test_zero

-- Strauss.Ten.ConeTime
#check Strauss.Ten.cone_every_time
#print axioms Strauss.Ten.cone_every_time
#check Strauss.Ten.picard_radius
#print axioms Strauss.Ten.picard_radius

-- Strauss.Ten.TraceSum
#check Strauss.Ten.memHs_lower
#print axioms Strauss.Ten.memHs_lower
#check Strauss.Ten.hsValue_add
#print axioms Strauss.Ten.hsValue_add
#check Strauss.Ten.HasTimeTrace.add
#print axioms Strauss.Ten.HasTimeTrace.add

-- Strauss.Ten.FreeCoordinates
#check Strauss.Ten.weightedData
#print axioms Strauss.Ten.weightedData
#check Strauss.Ten.weighted_lap
#print axioms Strauss.Ten.weighted_lap
#check Strauss.Ten.wave_hs
#print axioms Strauss.Ten.wave_hs
#check Strauss.Ten.wave_hs_continuous
#print axioms Strauss.Ten.wave_hs_continuous
#check Strauss.Ten.wave_hs_high
#print axioms Strauss.Ten.wave_hs_high
#check Strauss.Ten.wave_hs_high_continuous
#print axioms Strauss.Ten.wave_hs_high_continuous

-- Strauss.Ten.FreeTime
#check Strauss.Ten.wave_initial
#print axioms Strauss.Ten.wave_initial
#check Strauss.Ten.wave_derivative
#print axioms Strauss.Ten.wave_derivative
#check Strauss.Ten.wave_hs_derivative
#print axioms Strauss.Ten.wave_hs_derivative
#check Strauss.Ten.free_timeTrace
#print axioms Strauss.Ten.free_timeTrace

-- Strauss.Ten.LinearTrace
#check Strauss.Ten.linearVelocity
#print axioms Strauss.Ten.linearVelocity
#check Strauss.Ten.linearVelocity_eq
#print axioms Strauss.Ten.linearVelocity_eq
#check Strauss.Ten.linear_timeTrace
#print axioms Strauss.Ten.linear_timeTrace
#check Strauss.Ten.linear_initial
#print axioms Strauss.Ten.linear_initial
#check Strauss.Ten.integral_timeTrace
#print axioms Strauss.Ten.integral_timeTrace

-- Strauss.Ten.RealVelocity
#check Strauss.Ten.waveCos_real
#print axioms Strauss.Ten.waveCos_real
#check Strauss.Ten.duhamelVelocity_real
#print axioms Strauss.Ten.duhamelVelocity_real
#check Strauss.Ten.integral_velocity_real
#print axioms Strauss.Ten.integral_velocity_real

-- Strauss.Ten.GradientValue
#check Strauss.Ten.gradRatio
#print axioms Strauss.Ten.gradRatio
#check Strauss.Ten.gradRatio_cancel
#print axioms Strauss.Ten.gradRatio_cancel
#check Strauss.Ten.gradRatio_bound
#print axioms Strauss.Ten.gradRatio_bound
#check Strauss.Ten.gradRatio_mem
#print axioms Strauss.Ten.gradRatio_mem
#check Strauss.Ten.gradOp
#print axioms Strauss.Ten.gradOp
#check Strauss.Ten.gradOp_bound
#print axioms Strauss.Ten.gradOp_bound
#check Strauss.Ten.gradOp_ae
#print axioms Strauss.Ten.gradOp_ae
#check Strauss.Ten.gradValue
#print axioms Strauss.Ten.gradValue
#check Strauss.Ten.hsGradNorm
#print axioms Strauss.Ten.hsGradNorm
#check Strauss.Ten.gradValue_ae
#print axioms Strauss.Ten.gradValue_ae
#check Strauss.Ten.hsGradNorm_le
#print axioms Strauss.Ten.hsGradNorm_le
#check Strauss.Ten.hsGradNorm_add_le
#print axioms Strauss.Ten.hsGradNorm_add_le

-- Strauss.Ten.GradientCoordinates
#check Strauss.Ten.high_mem_one
#print axioms Strauss.Ten.high_mem_one
#check Strauss.Ten.weighted_mem_one
#print axioms Strauss.Ten.weighted_mem_one
#check Strauss.Ten.weighted_partial
#print axioms Strauss.Ten.weighted_partial
#check Strauss.Ten.gradValue_sq
#print axioms Strauss.Ten.gradValue_sq
#check Strauss.Ten.hsGradNorm_sq
#print axioms Strauss.Ten.hsGradNorm_sq

-- Strauss.Ten.SineEnergy
#check Strauss.Ten.sine_factor_bound
#print axioms Strauss.Ten.sine_factor_bound
#check Strauss.Ten.grad_gain_le
#print axioms Strauss.Ten.grad_gain_le
#check Strauss.Ten.grad_gain_bound
#print axioms Strauss.Ten.grad_gain_bound
#check Strauss.Ten.lap_symbol_angular
#print axioms Strauss.Ten.lap_symbol_angular
#check Strauss.Ten.sin_lap_le
#print axioms Strauss.Ten.sin_lap_le

-- Strauss.Ten.FreeEnergy
#check Strauss.Ten.waveSin_gradient
#print axioms Strauss.Ten.waveSin_gradient
#check Strauss.Ten.free_gradient_le
#print axioms Strauss.Ten.free_gradient_le
#check Strauss.Ten.free_velocity_le
#print axioms Strauss.Ten.free_velocity_le

-- Strauss.Ten.SourceEnergy
#check Strauss.Ten.duhamel_gradValue
#print axioms Strauss.Ten.duhamel_gradValue
#check Strauss.Ten.energy_integral_bound
#print axioms Strauss.Ten.energy_integral_bound
#check Strauss.Ten.duhamel_energy
#print axioms Strauss.Ten.duhamel_energy

-- Strauss.Ten.LinearEnergy
#check Strauss.Ten.timeEnergy
#print axioms Strauss.Ten.timeEnergy
#check Strauss.Ten.linear_energy_at
#print axioms Strauss.Ten.linear_energy_at
#check Strauss.Ten.linear_energy
#print axioms Strauss.Ten.linear_energy

-- Strauss.Ten.BallEnergy
#check Strauss.Ten.force_real_bound
#print axioms Strauss.Ten.force_real_bound
#check Strauss.Ten.data_le_radius
#print axioms Strauss.Ten.data_le_radius
#check Strauss.Ten.ten_energy
#print axioms Strauss.Ten.ten_energy

-- Strauss.Ten.CurveGrid
#check Strauss.Ten.gridPoint
#print axioms Strauss.Ten.gridPoint
#check Strauss.Ten.measurable_gridPoint
#print axioms Strauss.Ten.measurable_gridPoint
#check Strauss.Ten.gridPoint_end
#print axioms Strauss.Ten.gridPoint_end
#check Strauss.Ten.gridPoint_cell
#print axioms Strauss.Ten.gridPoint_cell
#check Strauss.Ten.gridPoint_finite
#print axioms Strauss.Ten.gridPoint_finite
#check Strauss.Ten.curve_mesh
#print axioms Strauss.Ten.curve_mesh

-- Strauss.Ten.CurveSteps
#check Strauss.Ten.curveStep
#print axioms Strauss.Ten.curveStep
#check Strauss.Ten.curveStep_end
#print axioms Strauss.Ten.curveStep_end
#check Strauss.Ten.curveStep_zero
#print axioms Strauss.Ten.curveStep_zero
#check Strauss.Ten.curveSteps
#print axioms Strauss.Ten.curveSteps

-- Strauss.Ten.CurveTail
#check Strauss.Ten.curve_geometric
#print axioms Strauss.Ten.curve_geometric
#check Strauss.Ten.curveDiff
#print axioms Strauss.Ten.curveDiff
#check Strauss.Ten.curve_diff_bound
#print axioms Strauss.Ten.curve_diff_bound
#check Strauss.Ten.curve_partial_bound
#print axioms Strauss.Ten.curve_partial_bound
#check Strauss.Ten.curve_tail_bound
#print axioms Strauss.Ten.curve_tail_bound
#check Strauss.Ten.curve_summable
#print axioms Strauss.Ten.curve_summable

-- Strauss.Ten.CurveLimit
#check Strauss.Ten.curveLimit
#print axioms Strauss.Ten.curveLimit
#check Strauss.Ten.curveLimit_meas
#print axioms Strauss.Ten.curveLimit_meas
#check Strauss.Ten.curveLimit_tail
#print axioms Strauss.Ten.curveLimit_tail

-- Strauss.Ten.CurveRep
#check Strauss.Ten.curveLimit_error
#print axioms Strauss.Ten.curveLimit_error
#check Strauss.Ten.curveRep
#print axioms Strauss.Ten.curveRep

-- Strauss.Ten.RealSections
#check Strauss.Ten.RealSections
#print axioms Strauss.Ten.RealSections
#check Strauss.Ten.real_sections
#print axioms Strauss.Ten.real_sections
#check Strauss.Ten.integral_sections
#print axioms Strauss.Ten.integral_sections

-- Strauss.Ten.SpatialCylinder
#check Strauss.Ten.spatial_cylinder
#print axioms Strauss.Ten.spatial_cylinder

-- Strauss.Ten.PowerCylinder
#check Strauss.Ten.RealSections.power_ae
#print axioms Strauss.Ten.RealSections.power_ae
#check Strauss.Ten.power_enorm
#print axioms Strauss.Ten.power_enorm
#check Strauss.Ten.cylinderMass
#print axioms Strauss.Ten.cylinderMass
#check Strauss.Ten.cylinder_bound
#print axioms Strauss.Ten.cylinder_bound

-- Strauss.Ten.CylinderLp
#check Strauss.Ten.cylinderMeasure
#print axioms Strauss.Ten.cylinderMeasure
#check Strauss.Ten.cylinderMeasure_eq
#print axioms Strauss.Ten.cylinderMeasure_eq
#check Strauss.Ten.cylinder_lp
#print axioms Strauss.Ten.cylinder_lp

-- Strauss.Ten.CylinderLocal
#check Strauss.Ten.cylinder_restrict
#print axioms Strauss.Ten.cylinder_restrict
#check Strauss.Ten.compact_cylinder
#print axioms Strauss.Ten.compact_cylinder
#check Strauss.Ten.cylinder_local
#print axioms Strauss.Ten.cylinder_local

-- Strauss.Ten.WeakTerm
#check Strauss.Ten.weakTerm
#print axioms Strauss.Ten.weakTerm
#check Strauss.Ten.weakTerm_integrable
#print axioms Strauss.Ten.weakTerm_integrable
#check Strauss.Ten.integral_cylinder
#print axioms Strauss.Ten.integral_cylinder
#check Strauss.Ten.integral_weak
#print axioms Strauss.Ten.integral_weak
#check Strauss.Ten.weakTerm_fubini
#print axioms Strauss.Ten.weakTerm_fubini

-- Strauss.Ten.SmoothInitial
#check Strauss.Ten.smoothInitial
#print axioms Strauss.Ten.smoothInitial
#check Strauss.Ten.initialLap
#print axioms Strauss.Ten.initialLap
#check Strauss.Ten.smoothInitial_ae
#print axioms Strauss.Ten.smoothInitial_ae
#check Strauss.Ten.smoothInitial_scaled
#print axioms Strauss.Ten.smoothInitial_scaled
#check Strauss.Ten.smoothInitial_real
#print axioms Strauss.Ten.smoothInitial_real
#check Strauss.Ten.initialLap_real
#print axioms Strauss.Ten.initialLap_real
#check Strauss.Ten.smoothInitial_mem
#print axioms Strauss.Ten.smoothInitial_mem
#check Strauss.Ten.initialLap_mem
#print axioms Strauss.Ten.initialLap_mem
#check Strauss.Ten.HasLap.smul
#print axioms Strauss.Ten.HasLap.smul
#check Strauss.Ten.smoothInitial_lap
#print axioms Strauss.Ten.smoothInitial_lap

-- Strauss.Ten.InitialValues
#check Strauss.Ten.smoothInitial_radius
#print axioms Strauss.Ten.smoothInitial_radius
#check Strauss.Ten.RealSections.radius
#print axioms Strauss.Ten.RealSections.radius
#check Strauss.Ten.trace_right
#print axioms Strauss.Ten.trace_right
#check Strauss.Ten.initial_section
#print axioms Strauss.Ten.initial_section

-- Strauss.Ten.VelocityUnique
#check Strauss.Ten.finite_velocity_unique
#print axioms Strauss.Ten.finite_velocity_unique
#check Strauss.Ten.local_velocity_unique
#print axioms Strauss.Ten.local_velocity_unique

-- Strauss.Ten.RealDuhamel
#check Strauss.Ten.sectionForce
#print axioms Strauss.Ten.sectionForce
#check Strauss.Ten.PathSections
#print axioms Strauss.Ten.PathSections
#check Strauss.Ten.LocalDuhamel
#print axioms Strauss.Ten.LocalDuhamel
#check Strauss.Ten.sectionForce_eq
#print axioms Strauss.Ten.sectionForce_eq
#check Strauss.Ten.sectionForce_ae
#print axioms Strauss.Ten.sectionForce_ae
#check Strauss.Ten.section_duhamel
#print axioms Strauss.Ten.section_duhamel
#check Strauss.Ten.localDuhamel_path
#print axioms Strauss.Ten.localDuhamel_path

-- Strauss.Ten.RealUnique
#check Strauss.Ten.integral_path_sections
#print axioms Strauss.Ten.integral_path_sections
#check Strauss.Ten.integral_section_equation
#print axioms Strauss.Ten.integral_section_equation
#check Strauss.Ten.integral_localDuhamel
#print axioms Strauss.Ten.integral_localDuhamel
#check Strauss.Ten.localDuhamel_unique
#print axioms Strauss.Ten.localDuhamel_unique
#check Strauss.Ten.localDuhamel_same
#print axioms Strauss.Ten.localDuhamel_same

-- Strauss.Ten.BoundedEnergy
#check Strauss.Ten.linear_energy_bdd
#print axioms Strauss.Ten.linear_energy_bdd
#check Strauss.Ten.energy_le_sup
#print axioms Strauss.Ten.energy_le_sup

-- Strauss.Ten.ForwardSolution
#check Strauss.Ten.ForwardSolution
#print axioms Strauss.Ten.ForwardSolution
#check Strauss.Ten.ForwardSolution.mk
#print axioms Strauss.Ten.ForwardSolution.mk
#check Strauss.Ten.ForwardSolution.sections
#print axioms Strauss.Ten.ForwardSolution.sections
#check Strauss.Ten.ForwardSolution.real_velocity
#print axioms Strauss.Ten.ForwardSolution.real_velocity
#check Strauss.Ten.ForwardSolution.trace
#print axioms Strauss.Ten.ForwardSolution.trace
#check Strauss.Ten.ForwardSolution.position
#print axioms Strauss.Ten.ForwardSolution.position
#check Strauss.Ten.ForwardSolution.speed
#print axioms Strauss.Ten.ForwardSolution.speed
#check Strauss.Ten.ForwardSolution.cylinder
#print axioms Strauss.Ten.ForwardSolution.cylinder
#check Strauss.Ten.ForwardSolution.tests
#print axioms Strauss.Ten.ForwardSolution.tests
#check Strauss.Ten.ForwardSolution.path
#print axioms Strauss.Ten.ForwardSolution.path
#check Strauss.Ten.ForwardSolution.equation
#print axioms Strauss.Ten.ForwardSolution.equation
#check Strauss.Ten.ForwardSolution.bound
#print axioms Strauss.Ten.ForwardSolution.bound
#check Strauss.Ten.ForwardSolution.energy
#print axioms Strauss.Ten.ForwardSolution.energy
#check Strauss.Ten.ForwardSolution.support
#print axioms Strauss.Ten.ForwardSolution.support

-- Strauss.Ten.ForwardFacts
#check Strauss.Ten.ForwardSolution.regularity
#print axioms Strauss.Ten.ForwardSolution.regularity
#check Strauss.Ten.ForwardSolution.data
#print axioms Strauss.Ten.ForwardSolution.data
#check Strauss.Ten.ForwardSolution.radius
#print axioms Strauss.Ten.ForwardSolution.radius
#check Strauss.Ten.ForwardSolution.forcing
#print axioms Strauss.Ten.ForwardSolution.forcing

-- Strauss.Ten.ForwardUnique
#check Strauss.Ten.ForwardSolution.continuous
#print axioms Strauss.Ten.ForwardSolution.continuous
#check Strauss.Ten.ForwardSolution.mild
#print axioms Strauss.Ten.ForwardSolution.mild
#check Strauss.Ten.ForwardSolution.unique
#print axioms Strauss.Ten.ForwardSolution.unique

-- Strauss.Ten.TenForward
#check Strauss.Ten.tenForward
#print axioms Strauss.Ten.tenForward

-- Strauss.Ten.ReverseData
#check Strauss.Ten.smoothInitial_neg
#print axioms Strauss.Ten.smoothInitial_neg
#check Strauss.Ten.hsNorm_neg
#print axioms Strauss.Ten.hsNorm_neg
#check Strauss.Ten.reverse_size
#print axioms Strauss.Ten.reverse_size
#check Strauss.Ten.reverse_radius
#print axioms Strauss.Ten.reverse_radius
#check Strauss.Ten.reverse_threshold
#print axioms Strauss.Ten.reverse_threshold
#check Strauss.Ten.tenReverse
#print axioms Strauss.Ten.tenReverse

-- Strauss.Ten.ReverseTest
#check Strauss.Ten.reflectTime
#print axioms Strauss.Ten.reflectTime
#check Strauss.Ten.reflectTime_involutive
#print axioms Strauss.Ten.reflectTime_involutive
#check Strauss.Ten.reflectTime_smooth
#print axioms Strauss.Ten.reflectTime_smooth
#check Strauss.Ten.reverseTest
#print axioms Strauss.Ten.reverseTest
#check Strauss.Ten.reverseTest_smooth
#print axioms Strauss.Ten.reverseTest_smooth
#check Strauss.Ten.reverseTest_compact
#print axioms Strauss.Ten.reverseTest_compact
#check Strauss.Ten.testDt_reverse
#print axioms Strauss.Ten.testDt_reverse
#check Strauss.Ten.testDt_neg
#print axioms Strauss.Ten.testDt_neg
#check Strauss.Ten.testBox_reverse
#print axioms Strauss.Ten.testBox_reverse
#check Strauss.Ten.reverse_boundary
#print axioms Strauss.Ten.reverse_boundary

-- Strauss.Ten.ReverseMeasure
#check Strauss.Ten.pastMeasure
#print axioms Strauss.Ten.pastMeasure
#check Strauss.Ten.reflectTime_embedding
#print axioms Strauss.Ten.reflectTime_embedding
#check Strauss.Ten.reflectTime_preserving
#print axioms Strauss.Ten.reflectTime_preserving
#check Strauss.Ten.future_nonneg
#print axioms Strauss.Ten.future_nonneg
#check Strauss.Ten.past_neg
#print axioms Strauss.Ten.past_neg
#check Strauss.Ten.time_measure_split
#print axioms Strauss.Ten.time_measure_split
#check Strauss.Ten.integral_reflectTime
#print axioms Strauss.Ten.integral_reflectTime

-- Strauss.Ten.ExtendField
#check Strauss.Ten.extendField
#print axioms Strauss.Ten.extendField
#check Strauss.Ten.extendField_meas
#print axioms Strauss.Ten.extendField_meas
#check Strauss.Ten.extendField_future
#print axioms Strauss.Ten.extendField_future
#check Strauss.Ten.extendField_past
#print axioms Strauss.Ten.extendField_past
#check Strauss.Ten.weakTerm_future
#print axioms Strauss.Ten.weakTerm_future
#check Strauss.Ten.weakTerm_past
#print axioms Strauss.Ten.weakTerm_past
#check Strauss.Ten.extendField_split
#print axioms Strauss.Ten.extendField_split

-- Strauss.Ten.ExtendLp
#check Strauss.Ten.ForwardSolution.compact_memLp
#print axioms Strauss.Ten.ForwardSolution.compact_memLp
#check Strauss.Ten.extendField_memLp
#print axioms Strauss.Ten.extendField_memLp

-- Strauss.Ten.ExtendWeak
#check Strauss.Ten.extendField_weak
#print axioms Strauss.Ten.extendField_weak
#check Strauss.Ten.extendField_weak_iterated
#print axioms Strauss.Ten.extendField_weak_iterated

-- Strauss.Ten.JoinCurve
#check Strauss.Ten.extendCurve
#print axioms Strauss.Ten.extendCurve
#check Strauss.Ten.extendCurve_future
#print axioms Strauss.Ten.extendCurve_future
#check Strauss.Ten.extendCurve_past
#print axioms Strauss.Ten.extendCurve_past
#check Strauss.Ten.continuous_extendCurve
#print axioms Strauss.Ten.continuous_extendCurve
#check Strauss.Ten.hasDerivAt_extendCurve
#print axioms Strauss.Ten.hasDerivAt_extendCurve

-- Strauss.Ten.VelocitySign
#check Strauss.Ten.memHs_neg
#print axioms Strauss.Ten.memHs_neg
#check Strauss.Ten.AEReal_neg
#print axioms Strauss.Ten.AEReal_neg
#check Strauss.Ten.hsValue_neg
#print axioms Strauss.Ten.hsValue_neg

-- Strauss.Ten.HalfLineTrace
#check Strauss.Ten.halfLineTrace
#print axioms Strauss.Ten.halfLineTrace

-- Strauss.Ten.TraceJoin
#check Strauss.Ten.extendCurve_memHs
#print axioms Strauss.Ten.extendCurve_memHs
#check Strauss.Ten.extendCurve_hsValue
#print axioms Strauss.Ten.extendCurve_hsValue
#check Strauss.Ten.extendCurve_velocityValue
#print axioms Strauss.Ten.extendCurve_velocityValue
#check Strauss.Ten.trace_extendCurve
#print axioms Strauss.Ten.trace_extendCurve

-- Strauss.Ten.ExtendTrace
#check Strauss.Ten.matching_traces
#print axioms Strauss.Ten.matching_traces
#check Strauss.Ten.extend_trace
#print axioms Strauss.Ten.extend_trace
#check Strauss.Ten.extend_regularity
#print axioms Strauss.Ten.extend_regularity
#check Strauss.Ten.extend_initial
#print axioms Strauss.Ten.extend_initial

-- Strauss.Ten.ExtendSections
#check Strauss.Ten.extend_sections
#print axioms Strauss.Ten.extend_sections
#check Strauss.Ten.extend_real_velocity
#print axioms Strauss.Ten.extend_real_velocity
#check Strauss.Ten.extend_radius
#print axioms Strauss.Ten.extend_radius

-- Strauss.Ten.TimeExtension
#check Strauss.Ten.timeExtension
#print axioms Strauss.Ten.timeExtension
#check Strauss.Ten.TimeExtension
#print axioms Strauss.Ten.TimeExtension
#check Strauss.Ten.TimeExtension.reverse
#print axioms Strauss.Ten.TimeExtension.reverse
#check Strauss.Ten.TimeExtension.matching
#print axioms Strauss.Ten.TimeExtension.matching
#check Strauss.Ten.TimeExtension.measurable
#print axioms Strauss.Ten.TimeExtension.measurable
#check Strauss.Ten.TimeExtension.sections
#print axioms Strauss.Ten.TimeExtension.sections
#check Strauss.Ten.TimeExtension.velocity
#print axioms Strauss.Ten.TimeExtension.velocity
#check Strauss.Ten.TimeExtension.traces
#print axioms Strauss.Ten.TimeExtension.traces
#check Strauss.Ten.TimeExtension.regularity
#print axioms Strauss.Ten.TimeExtension.regularity
#check Strauss.Ten.TimeExtension.data
#print axioms Strauss.Ten.TimeExtension.data
#check Strauss.Ten.TimeExtension.compact
#print axioms Strauss.Ten.TimeExtension.compact
#check Strauss.Ten.TimeExtension.support
#print axioms Strauss.Ten.TimeExtension.support
#check Strauss.Ten.TimeExtension.tests
#print axioms Strauss.Ten.TimeExtension.tests

-- Strauss.Ten.ForwardPath
#check Strauss.Ten.ForwardSolution.globalPath
#print axioms Strauss.Ten.ForwardSolution.globalPath

-- Strauss.Ten.PathComparison
#check Strauss.Ten.ForwardSolution.comparePath
#print axioms Strauss.Ten.ForwardSolution.comparePath

-- Strauss.Ten.RealComparison
#check Strauss.Ten.sectionVelocity_eq
#print axioms Strauss.Ten.sectionVelocity_eq
#check Strauss.Ten.ForwardSolution.compareReal
#print axioms Strauss.Ten.ForwardSolution.compareReal

-- Strauss.Ten.ZeroField
#check Strauss.Ten.smoothInitial_zero
#print axioms Strauss.Ten.smoothInitial_zero
#check Strauss.Ten.ForwardSolution.zero_ae
#print axioms Strauss.Ten.ForwardSolution.zero_ae
#check Strauss.Ten.ForwardSolution.zero
#print axioms Strauss.Ten.ForwardSolution.zero

-- Strauss.Ten.WeakIdentity
#check Strauss.Ten.ForwardSolution.test_integrals
#print axioms Strauss.Ten.ForwardSolution.test_integrals
#check Strauss.Ten.ForwardSolution.weak
#print axioms Strauss.Ten.ForwardSolution.weak

-- Strauss.Ten.BochnerPath
#check Strauss.Ten.bochner_represents
#print axioms Strauss.Ten.bochner_represents

-- Strauss.Ten.SolutionSpaces
#check Strauss.Ten.ForwardSolution.bochner
#print axioms Strauss.Ten.ForwardSolution.bochner

-- Strauss.Ten.LocalSpaces
#check Strauss.Ten.localIntegralPath_iff
#print axioms Strauss.Ten.localIntegralPath_iff

-- Strauss.Ten.TenGlobal
#check Strauss.Ten.tenGlobal
#print axioms Strauss.Ten.tenGlobal
