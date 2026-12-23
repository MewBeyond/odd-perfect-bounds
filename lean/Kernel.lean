import Lean.Replay
import Lean.Util.FoldConsts
import Lean.Util.CollectAxioms

/-! Replay the project declarations in a fresh environment with only library imports.
The command takes the empty-start build directory as its sole argument. -/

open Lean

private def localModule (n : Name) : Bool :=
  (`Odd).isPrefixOf n || n == `Conventions

/- The two Boolean columns below record permitted and required dependencies
on the numerical and joint radical inequalities for every named result.
Check both the theorem type and the transitive project dependencies. -/
private def dependencies (decls : Std.HashMap Name ConstantInfo)
    (n : Name) : IO NameSet := do
  let mut todo := [n]
  let mut reached : NameSet := {}
  while !todo.isEmpty do
    let k := todo.head!
    todo := todo.tail
    if reached.contains k then continue
    let some c := decls[k]? | throw <| IO.userError s!"unknown declaration {k}"
    reached := reached.insert k
    for dep in c.getUsedConstantsAsSet.toList do
      if decls.contains dep && !(reached.contains dep) then
        todo := dep :: todo
  return reached

private def scope (decls : Std.HashMap Name ConstantInfo)
    (n : Name) (b v : Bool) : IO Unit := do
  let some (.thmInfo info) := decls[n]? | throw <| IO.userError s!"not a theorem {n}"
  let seen ← dependencies decls n
  let ty := info.type.getUsedConstantsAsSet
  for (port, rule, status) in
      [(`OPN.BInput, `OPN.BInput.bound, b), (`OPN.VInput, `OPN.VInput.bound, v)] do
    unless ty.contains port == status && seen.contains port == status &&
        seen.contains rule == status do
      throw <| IO.userError s!"unexpected dependency of {n} at {port}"
    if !status then
      for dep in seen.toList do
        if port.isPrefixOf dep then
          throw <| IO.userError s!"unexpected dependency of {n} at {dep}"

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected a build directory"
  initSearchPath (← findSysroot)
  let mut libs : Array Import := #[]
  let mut modules : NameSet := {}
  let mut required : NameSet := {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut proofs := 0
  let mut repeats := 0
  let root := System.FilePath.mk dir
  let files ← (root / "Odd").readDir
  let mut entries : Array (Name × System.FilePath) := #[]
  for fn in (files.qsort fun a b => a.fileName < b.fileName) do
    unless fn.path.extension == some "olean" do continue
    let mod := ("Odd." ++ fn.fileName.dropRight 6).toName
    entries := entries.push (mod, fn.path)
  entries := entries.push (`Conventions, root / "Conventions.olean")
  for (mod, path) in entries do
    if modules.contains mod then throw <| IO.userError s!"repeated module {mod}"
    modules := modules.insert mod
    let (data, _) ← readModuleData path
    for dep in data.imports do
      if localModule dep.module then
        required := required.insert dep.module
      else if !libs.any (fun i => i.module == dep.module) then
        libs := libs.push dep
    for c in data.constants do
      match c with
      | .thmInfo _ => proofs := proofs+1
      | .defnInfo a =>
        unless a.safety == .safe do throw <| IO.userError s!"unexpected safety flag {c.name}"
      | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throw <| IO.userError s!"unexpected declaration {c.name}"
      if let some prev := decls[c.name]? then
        let .thmInfo a := c | throw <| IO.userError s!"repeated non-theorem {c.name}"
        let .thmInfo b := prev | throw <| IO.userError s!"type conflict for {c.name}"
        unless a.type.equal b.type && a.levelParams == b.levelParams && a.value.equal b.value do
          throw <| IO.userError s!"inconsistent theorems {c.name}"
        repeats := repeats+1
        continue
      decls := decls.insert c.name c
  for m in required do
    unless modules.contains m do throw <| IO.userError s!"missing dependency {m}"
  let base ← importModules libs {} (trustLevel := 0)
  for name in base.header.moduleNames do
    if localModule name then throw <| IO.userError s!"library contains {name}"
  for (name, _) in decls do
    if base.contains name then throw <| IO.userError s!"name already present {name}"
  let verified ← Lean.Environment.replay decls base
  for (name, _) in decls do
    unless verified.contains name do throw <| IO.userError s!"missing declaration {name}"
  unless modules.toList.length == 113 do throw <| IO.userError "module count mismatch"
  for key in [`OPN.geom_mul, `OPN.geom_pos, `OPN.pow_lt_geom,
      `OPN.geom_lt_pow, `OPN.geom_lt_twice, `OPN.geom_congr,
      `OPN.geom_coprime, `OPN.sigma_factor, `OPN.row_factor,
      `OPN.row_pos, `OPN.row_prime, `OPN.row_dvd,
      `OPN.row_geom_dvd, `OPN.Exchange.increasing, `OPN.Exchange.carry,
      `OPN.Carry.small, `OPN.Carry.exact_residue, `OPN.Carry.forces_one,
      `OPN.L_one, `OPN.L_nn, `OPN.L_lt_iff,
      `OPN.L_le, `OPN.L_mul, `OPN.L_pow,
      `OPN.L_prod, `OPN.L_exp, `OPN.L_le_self,
      `OPN.L_two, `OPN.L_le_of_dvd, `OPN.Chain.segment_pos,
      `OPN.odd_product, `OPN.Table.pos, `OPN.Table.a_pos,
      `OPN.Table.subpos, `OPN.Table.s_pos, `OPN.Table.y_pos,
      `OPN.Table.h_pos, `OPN.Table.value_pos, `OPN.Table.value_odd,
      `OPN.Table.size_pos, `OPN.Table.s_mul, `OPN.Table.s_lt,
      `OPN.Table.s_gt, `OPN.Table.q_le_close, `OPN.Table.s_dvd,
      `OPN.Table.h_le, `OPN.Table.ofNumber_value, `OPN.buffer_pos,
      `OPN.buffer_ge, `OPN.cost_none, `OPN.cost_many,
      `OPN.amortize, `OPN.log_tangent, `OPN.Chain.mark_iff,
      `OPN.Chain.mark_mul, `OPN.Chain.mark_sq, `OPN.Chain.mark_one,
      `OPN.Chain.mark_trivial, `OPN.Chain.classes_support, `OPN.Chain.Classes.pos,
      `OPN.Chain.Classes.omit, `OPN.Chain.Classes.half] do
    scope decls key false false
  for key in [`OPN.Table.top_pos, `OPN.Table.bot_pos, `OPN.Table.bot_le_cost,
      `OPN.Table.cost_pos, `OPN.Table.A_pos, `OPN.Table.B_pos,
      `OPN.Table.mass_pos, `OPN.Table.paid_pos, `OPN.Table.denom_le,
      `OPN.Table.numer_lt, `OPN.Table.numer_dvd, `OPN.Table.difference_ne,
      `OPN.Table.B_le, `OPN.Table.A_lt, `OPN.Table.gap_ne,
      `OPN.Forest.aggregate, `OPN.Forest.contract, `OPN.Forest.approx_step,
      `OPN.Forest.stable, `OPN.Forest.influence_eq, `OPN.primorial_pos,
      `OPN.rad_pos, `OPN.rad_dvd, `OPN.mem_rad,
      `OPN.rad_cover, `OPN.rad_factors, `OPN.L_rad,
      `OPN.dvd_rad_of_dvd, `OPN.prime_eq_of_pow, `OPN.sum_weight,
      `OPN.pair_weight, `OPN.block_charge, `OPN.reciprocal_sum,
      `OPN.find_block, `OPN.tower_step, `OPN.tower_one,
      `OPN.threshold_one, `OPN.budget_nn, `OPN.count_cases,
      `OPN.count_sum, `OPN.count_uniform, `OPN.count_small,
      `OPN.count_one, `OPN.pool_sum, `OPN.power_pos,
      `OPN.power_dvd, `OPN.decompose, `OPN.rest_pos,
      `OPN.rest_product, `OPN.prime_avoids, `OPN.rest_sigma,
      `OPN.rest_sums, `OPN.opn.index_divides, `OPN.opn.pay,
      `OPN.opn.returns, `OPN.opn.index_pos, `OPN.opn.index_avoids,
      `OPN.opn.index_support, `OPN.opn.index_count, `OPN.Forest.influence_nn,
      `OPN.Forest.from_child, `OPN.Forest.source_cost] do
    scope decls key false false
  for key in [`OPN.Forest.total_influence, `OPN.Forest.zone_bound, `OPN.Forest.residue_bound,
      `OPN.Table.loss_mem, `OPN.Table.tail_cap, `OPN.Table.loss_ineq,
      `OPN.bin_ratio, `OPN.bin_max, `OPN.bin_top,
      `OPN.bin_lower, `OPN.bin25, `OPN.bin45,
      `OPN.Forest.pass_residue, `OPN.Forest.toll_pos, `OPN.Forest.discounted,
      `OPN.Forest.count_nodes, `OPN.Table.one_sub_sum_le, `OPN.Table.transfer,
      `OPN.Table.transfer_rows, `OPN.Table.larger_pos, `OPN.Table.larger_le,
      `OPN.Table.difference_pos, `OPN.Table.difference_bound, `OPN.Table.lossSum_lower,
      `OPN.Table.peak_pos, `OPN.Table.peak_le, `OPN.Table.gap_pos,
      `OPN.Table.gap_bound, `OPN.Table.gap_cap, `OPN.mask_count,
      `OPN.masks_size, `OPN.mask_mean, `OPN.mask_lower,
      `OPN.geom_sub_length, `OPN.geom_modeq, `OPN.geom_parity,
      `OPN.geom_one, `OPN.geom_three, `OPN.opn.row_odd,
      `OPN.opn.no_four, `OPN.opn.special_exists, `OPN.opn.even_others,
      `OPN.opn.special_unique, `OPN.opn.special_mod, `OPN.opn.many_powers,
      `OPN.opn.square, `OPN.opn.euler, `OPN.at_most_roots,
      `OPN.pattern_count, `OPN.pattern_at, `OPN.pattern_dvd,
      `OPN.small_pattern, `OPN.grid_degree, `OPN.trim_capacity,
      `OPN.layer_mem, `OPN.layer_mean, `OPN.large_layer,
      `OPN.shared_word, `OPN.L_nonneg, `OPN.weight_nn,
      `OPN.weight_le, `OPN.weight_union] do
    scope decls key false false
  for key in [`OPN.touch_le, `OPN.contact_pos, `OPN.touch_height,
      `OPN.tally, `OPN.erase_free, `OPN.out_union,
      `OPN.union_count, `OPN.flip_unique, `OPN.necessary_loss,
      `OPN.sphere, `OPN.Chain.top_corner, `OPN.Chain.mon_pos,
      `OPN.Chain.mon_log, `OPN.Chain.mon_dominance, `OPN.Table.label_pos,
      `OPN.Table.weight_min, `OPN.Table.extra_log, `OPN.Table.waiting_log,
      `OPN.Table.tail_le_waiting, `OPN.Table.initial_cost, `OPN.Table.initial_factor,
      `OPN.prime_length, `OPN.split_count, `OPN.sender_divides,
      `OPN.sender_payment, `OPN.mass_sum, `OPN.mass_sparse,
      `OPN.height_sum, `OPN.pool_large_nonempty, `OPN.mass_unit,
      `OPN.high_capacity, `OPN.common_mass, `OPN.Table.roots_pos,
      `OPN.Table.shifts_pos, `OPN.Table.shifts_le, `OPN.Table.S_nn,
      `OPN.Table.H_nn, `OPN.Table.dvd_roots, `OPN.Table.dvd_shifts,
      `OPN.Table.Lq_le, `OPN.Table.prime_s_le_close, `OPN.Table.Genuine.supply,
      `OPN.Table.Genuine.closed, `OPN.Table.Genuine.front, `OPN.sphere_rate,
      `OPN.easy_rate, `OPN.hard_rate, `OPN.Chain.ratio_nonneg,
      `OPN.Chain.vanish_real, `OPN.Chain.on_corner, `OPN.frequent,
      `OPN.joint_bound, `OPN.tall_budget, `OPN.tall_count,
      `OPN.opn.sender_count, `OPN.opn.sink_count, `OPN.opn.common_pool,
      `OPN.thick_covered, `OPN.remaining_covered, `OPN.Table.h_log,
      `OPN.Table.U_bounds, `OPN.Table.U_reserve] do
    scope decls key false false
  for key in [`OPN.Table.U_min, `OPN.Table.U_pos, `OPN.Table.S_le_U,
      `OPN.Table.gap_log, `OPN.Table.peak_log, `OPN.Table.open_height,
      `OPN.Table.at_q, `OPN.price_log, `OPN.cardinal_price,
      `OPN.radical_gain, `OPN.Table.reserve_min, `OPN.Table.reserve_gap,
      `OPN.Table.wait_anti, `OPN.Table.reserve_step, `OPN.Table.profile_at,
      `OPN.Table.profile, `OPN.Table.profile_number, `OPN.mass_nn,
      `OPN.mass_all, `OPN.on_inter, `OPN.off_sum,
      `OPN.off_nn, `OPN.off_zero, `OPN.off_mul,
      `OPN.off_prod, `OPN.radical_split, `OPN.cutoff_pos,
      `OPN.Table.prepay_cost, `OPN.Table.prepay_factor, `OPN.Table.deletion,
      `OPN.Table.deletion_number, `OPN.Table.deletion_four, `OPN.desc_value,
      `OPN.desc_composite, `OPN.desc_cost, `OPN.desc_example,
      `OPN.stripped_pos, `OPN.stripped_log, `OPN.off_insert,
      `OPN.opn.exact_flow, `OPN.opn.limited_flow, `OPN.Table.rank_lt,
      `OPN.Table.rank_strict, `OPN.Table.finish_gt, `OPN.Table.last_mass,
      `OPN.Table.Genuine.rank_idx, `OPN.Table.Genuine.stamp_q, `OPN.Table.Genuine.stamp_end,
      `OPN.Table.Genuine.stamp_pos, `OPN.Table.Genuine.stamp_pending, `OPN.Table.Genuine.before,
      `OPN.Table.Genuine.stamp_lt, `OPN.Table.Genuine.only_new, `OPN.Table.Genuine.stamp_le,
      `OPN.Table.Genuine.start, `OPN.Table.Genuine.start_S, `OPN.Table.Genuine.start_H,
      `OPN.peeled, `OPN.base_room, `OPN.absorb_price,
      `OPN.Table.w_nn, `OPN.Table.H_split] do
    scope decls key false false
  for key in [`OPN.Table.Genuine.closed_mem, `OPN.Table.Genuine.done_step, `OPN.Table.Genuine.done_disjoint,
      `OPN.Table.Genuine.sum_count, `OPN.Table.Genuine.S_step, `OPN.Table.Genuine.H_step,
      `OPN.upper_slice, `OPN.moderate_power, `OPN.weight_support,
      `OPN.power_leak, `OPN.power_ge, `OPN.sparse_power,
      `OPN.sparse_full, `OPN.surplus_spec, `OPN.surplus_dvd,
      `OPN.surplus_pos, `OPN.quadratic, `OPN.no_nine,
      `OPN.no_branch, `OPN.rad_one, `OPN.agree_power,
      `OPN.base_injection, `OPN.Chain.F_pos, `OPN.Chain.F_geom,
      `OPN.Chain.F_gap, `OPN.Chain.F_mul, `OPN.Chain.F_log,
      `OPN.Chain.Near.top, `OPN.Chain.Near.src, `OPN.Chain.Near.dst,
      `OPN.Chain.Near.row, `OPN.Chain.Near.nz, `OPN.Chain.Near.price,
      `OPN.Chain.Near.positive, `OPN.Chain.Near.joint, `OPN.Chain.Near.joint_log,
      `OPN.residue_bits, `OPN.common_agreement, `OPN.pack_rows,
      `OPN.Table.Genuine.closing_before, `OPN.Chain.Near.bounded_away, `OPN.Chain.Near.cap,
      `OPN.Table.Genuine.speed_nn, `OPN.Table.Genuine.height_nn, `OPN.Table.Genuine.count_nn,
      `OPN.Table.Genuine.speed_mul, `OPN.Table.Genuine.height_mul, `OPN.Table.Genuine.speed_he,
      `OPN.Table.Genuine.step_l, `OPN.Table.Genuine.regular_speed, `OPN.Table.Genuine.regular_height,
      `OPN.Table.Genuine.regular_lo, `OPN.Table.Genuine.regular_next, `OPN.transfer_degree,
      `OPN.prime_injection, `OPN.Table.Genuine.regular_one, `OPN.Table.Genuine.single_change,
      `OPN.Table.Genuine.preceding, `OPN.Chain.Near.error_bound, `OPN.Chain.drift_start,
      `OPN.Chain.offset_succ, `OPN.Chain.drift_step] do
    scope decls key false false
  for key in [`OPN.Chain.drift_bound, `OPN.every_subset, `OPN.prime_pairs_inj,
      `OPN.signatures_subset, `OPN.transfer_pairs, `OPN.Estimates.euler,
      `OPN.derive_estimates, `OPN.effective_mono, `OPN.Table.Genuine.change_one,
      `OPN.Table.Genuine.change_A, `OPN.Table.Genuine.change_B, `OPN.Chain.Near.label_three,
      `OPN.Chain.Near.separated, `OPN.Chain.Near.surd_step, `OPN.Chain.offset_bound,
      `OPN.survive, `OPN.leak_le_off, `OPN.Chain.Surds.nn,
      `OPN.Chain.Surds.whole, `OPN.Chain.Surds.nat, `OPN.Chain.Surds.product,
      `OPN.Chain.Surds.separate, `OPN.Chain.Surds.mul, `OPN.Chain.Surds.even,
      `OPN.amp_pos, `OPN.no_more, `OPN.transfer_removal,
      `OPN.Table.Genuine.jump_pos, `OPN.Table.Genuine.jump_log, `OPN.lengths_spec,
      `OPN.assign_lengths, `OPN.length_divides, `OPN.all_lengths,
      `OPN.rest_lengths, `OPN.Chain.integral_gap, `OPN.Chain.paired_product,
      `OPN.Chain.paired_upper, `OPN.Chain.root_gap, `OPN.Chain.Classes.stay,
      `OPN.Chain.class_repeat, `OPN.Chain.offset_surds, `OPN.opn.kpos,
      `OPN.opn.universal, `OPN.opn.of_k_bound, `OPN.Estimates.low,
      `OPN.bounded_set, `OPN.perfect_iff, `OPN.identify_index,
      `OPN.explicit_euler_bound, `OPN.absorb_linear, `OPN.factor_pos,
      `OPN.explicit_pos, `OPN.variable_budget, `OPN.size_in_band,
      `OPN.factor_of_length, `OPN.volume_cover, `OPN.opn.target_card,
      `OPN.opn.selected_support, `OPN.opn.log_ge, `OPN.power_after_removal,
      `OPN.small_remnant, `OPN.loss_pos] do
    scope decls key false false
  for key in [`OPN.loss_le, `OPN.small_band, `OPN.stripped_support,
      `OPN.W_eq, `OPN.W_nonneg, `OPN.receiver_prime,
      `OPN.receiver_le, `OPN.opn.heavy_mem, `OPN.opn.env_leak,
      `OPN.opn.return_dvd, `OPN.opn.residual_cost, `OPN.Table.Genuine.half_cap,
      `OPN.Chain.surd_drift, `OPN.Table.Genuine.mark_nn, `OPN.Table.Genuine.mark_bound,
      `OPN.Chain.falling, `OPN.Chain.contract_return, `OPN.Chain.contract,
      `OPN.volume_le, `OPN.covered_size, `OPN.highCut_pos,
      `OPN.radical_account, `OPN.opn.level_change, `OPN.Meet.row_gt,
      `OPN.Meet.max_pos, `OPN.Meet.max_dvd, `OPN.Meet.overlap_eq,
      `OPN.Meet.overlap_pos, `OPN.Meet.max_val, `OPN.Meet.column_sum,
      `OPN.Meet.absent, `OPN.Meet.one_owner, `OPN.Meet.single_out,
      `OPN.Meet.suppliers_subset, `OPN.Meet.degree_max, `OPN.Meet.shared_iff,
      `OPN.Meet.full_value, `OPN.Meet.unique_supply, `OPN.Meet.row_leaves,
      `OPN.Table.Genuine.capital_pos, `OPN.Table.Genuine.scale_zero, `OPN.Table.Genuine.end_lower,
      `OPN.Chain.Near.stride, `OPN.Chain.travel, `OPN.Chain.strong_drop,
      `OPN.amp_mono, `OPN.combine_cost, `OPN.radial_from,
      `OPN.Chain.Step.one, `OPN.Chain.Near.free, `OPN.Chain.speed_pos,
      `OPN.Chain.block, `OPN.Chain.all_marks, `OPN.Table.capital_budget,
      `OPN.Meet.bill_nn, `OPN.Meet.bill_zero, `OPN.Meet.degree_real,
      `OPN.Meet.cost_nn, `OPN.Meet.cost_le, `OPN.Meet.sum_bill,
      `OPN.Meet.total_bill, `OPN.Meet.direct_mem] do
    scope decls key false false
  for key in [`OPN.Meet.direct_unique, `OPN.linear_case, `OPN.quadratic_case,
      `OPN.Chain.head_control, `OPN.Chain.endpoint, `OPN.Chain.decreasing,
      `OPN.Chain.bounded_prefix, `OPN.Meet.critical_size, `OPN.Meet.direct_row,
      `OPN.Meet.direct_value, `OPN.Meet.direct_divides, `OPN.Meet.child_lower,
      `OPN.Meet.child_upper, `OPN.Meet.ordinary_target, `OPN.Meet.allocation,
      `OPN.Meet.log_lower, `OPN.Meet.base_mass, `OPN.Meet.child_power,
      `OPN.Meet.descent, `OPN.Chain.Near.relax, `OPN.Chain.runs_nil,
      `OPN.Chain.extend, `OPN.Chain.realizes, `OPN.Chain.runs.le,
      `OPN.Chain.descend, `OPN.Chain.level_bound, `OPN.Chain.level_step,
      `OPN.Meet.row_marks, `OPN.Meet.quotient_marks, `OPN.Meet.square_run,
      `OPN.Meet.equal_class_example, `OPN.Rate.pos, `OPN.Rate.loss_pos,
      `OPN.Rate.loss_small, `OPN.Rate.min_pos, `OPN.Rate.bounds,
      `OPN.Rate.near_price, `OPN.Rate.far_price, `OPN.Rate.edge_cost,
      `OPN.Rate.propagate, `OPN.Meet.paid_subset, `OPN.Meet.paid_empty,
      `OPN.Meet.paid_mass, `OPN.Meet.ordinary, `OPN.Meet.open_row,
      `OPN.Meet.anchor, `OPN.Meet.forced, `OPN.Meet.delivery,
      `OPN.Meet.falling, `OPN.Meet.consecutive, `OPN.Meet.send,
      `OPN.Meet.outgoing_mem, `OPN.Meet.moving, `OPN.Meet.monotone,
      `OPN.Meet.node_bound, `OPN.Meet.protected_size, `OPN.Meet.protected_rest,
      `OPN.Meet.squash, `OPN.Meet.compress, `OPN.Meet.compress_cost,
      `OPN.Meet.base_gt, `OPN.Meet.power_cap] do
    scope decls key false false
  for key in [`OPN.Meet.half_bound, `OPN.Meet.many_large, `OPN.Meet.small_cost,
      `OPN.Meet.damped, `OPN.Article.one, `OPN.Article.values_eq,
      `OPN.Article.window_eq, `OPN.Article.contribution_eq, `OPN.Article.times_eq,
      `OPN.Article.repeated_eq, `OPN.Article.two_suppliers, `OPN.Article.quotient_eq,
      `OPN.Article.repeat_log_eq, `OPN.Article.costly_eq, `OPN.Article.class_block,
      `OPN.Article.slow_rows] do
    scope decls key false false
  for key in [`OPN.BInput.primitive, `OPN.BInput.sum, `OPN.Table.Genuine.peak_abc,
      `OPN.Table.Genuine.open_abc, `OPN.geom_abc, `OPN.geom_log,
      `OPN.kept_price, `OPN.small_base, `OPN.kept_rich,
      `OPN.rich_bound, `OPN.level_two, `OPN.level_between,
      `OPN.level_high, `OPN.build_high, `OPN.High.no_less,
      `OPN.high_unique, `OPN.high_count, `OPN.moderate_count,
      `OPN.small_length, `OPN.small_pool, `OPN.Table.Genuine.close_bound,
      `OPN.Table.Genuine.close_raw, `OPN.Table.Genuine.close_missing, `OPN.Table.Genuine.open_upper,
      `OPN.Table.Genuine.close_upper, `OPN.Table.Genuine.w_upper, `OPN.quadratic_count,
      `OPN.Table.Genuine.deficit_nn, `OPN.Table.Genuine.step_w, `OPN.Table.Genuine.step_u,
      `OPN.Table.Genuine.height_step, `OPN.Table.Genuine.step_log, `OPN.Table.Genuine.regular_hi,
      `OPN.large_pool, `OPN.large_values, `OPN.large_count,
      `OPN.small_mass, `OPN.count_values, `OPN.count_robust,
      `OPN.count_effective, `OPN.Table.Genuine.middle_length, `OPN.Table.Genuine.closing_earlier,
      `OPN.Table.Genuine.previous_logs, `OPN.Table.Genuine.previous_cap, `OPN.Table.Genuine.feeds,
      `OPN.all_powers, `OPN.effective_signatures, `OPN.effective_estimates,
      `OPN.effective_removal, `OPN.effective_spread, `OPN.Table.Genuine.jump_small,
      `OPN.Table.Genuine.linkage, `OPN.Table.Genuine.cofactor, `OPN.Table.Genuine.sign_at,
      `OPN.effective_lengths, `OPN.effective_index_lengths, `OPN.effective_size,
      `OPN.effective_finite, `OPN.bounded_euler, `OPN.no_exclusions,
      `OPN.effective_budget, `OPN.effective_log_size] do
    scope decls key true false
  for key in [`OPN.effective_log_finite, `OPN.Table.Genuine.signed_gap, `OPN.Table.Genuine.short_carry,
      `OPN.Table.Genuine.rigid, `OPN.Table.Genuine.double_rigid, `OPN.Table.Genuine.no_six,
      `OPN.Table.Genuine.six_charge, `OPN.Table.Genuine.mark_many, `OPN.Table.Genuine.loss_ge,
      `OPN.Table.Genuine.cost, `OPN.effective_volume, `OPN.effective_covered_size,
      `OPN.effective_covered_finite, `OPN.high_lift, `OPN.high_bound,
      `OPN.effective_peeled, `OPN.effective_thin_size, `OPN.effective_thin_finite,
      `OPN.Table.Genuine.loss_shift, `OPN.Table.Genuine.sum_loss, `OPN.Table.Genuine.log_step,
      `OPN.Table.Genuine.saved, `OPN.Table.Genuine.end_upper, `OPN.effective_radical,
      `OPN.Table.growth, `OPN.Table.growth_number, `OPN.Article.read_B,
      `OPN.Article.two, `OPN.Article.three_B, `OPN.Article.prime_pairs_B,
      `OPN.Article.uniform_index, `OPN.Article.all_indices_B] do
    scope decls key true false
  for key in [`OPN.count_window, `OPN.count_outside, `OPN.count_leaky,
      `OPN.count_subexp, `OPN.Chain.bounded_labels, `OPN.all_sparse,
      `OPN.subexp_signatures, `OPN.subexp_estimates, `OPN.subexp_removal,
      `OPN.subexp_spread, `OPN.subexp_lengths, `OPN.all_windows,
      `OPN.window_rows, `OPN.bounded_euler_V, `OPN.subexp_log_finite,
      `OPN.subexp_volume, `OPN.subexp_covered_finite, `OPN.sparse_bound,
      `OPN.moderate_count_rows, `OPN.subexp_peeled, `OPN.subexp_thin_finite,
      `OPN.subexp_radical, `OPN.layered_bound, `OPN.arbitrary_weight,
      `OPN.index_divergence, `OPN.Chain.finite_slope, `OPN.Rate.exists_of_V,
      `OPN.Meet.stop_count, `OPN.Meet.repeated_budget, `OPN.Meet.overlap_size,
      `OPN.Meet.overlap_finite, `OPN.Meet.log_many, `OPN.Meet.diffuse,
      `OPN.Article.read_V, `OPN.Article.three_V, `OPN.Article.prime_pairs_V,
      `OPN.Article.four, `OPN.Article.four_mass, `OPN.Article.four_general,
      `OPN.Article.four_finite, `OPN.Article.four_diffuse, `OPN.Article.uniform_radical,
      `OPN.Article.all_indices_V] do
    scope decls key false true
  let task : Lean.CollectAxioms.M Unit := do
    for (name, _) in decls do
      Lean.CollectAxioms.collect name
  let (_, s) := (task.run verified).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  unless s.axioms.size == allowed.size && allowed.all s.axioms.contains do
    throw <| IO.userError s!"unexpected foundation list {s.axioms}"
  IO.println s!"Kernel replay OK for {modules.toList.length} modules, {decls.size} distinct declarations and {proofs} theorem entries. Exact repeats = {repeats}."
  IO.println "All replayed declarations together use [propext, Classical.choice, Quot.sound]."
  IO.println "Dependency profiles checked for 711 named proofs (574 without B or V, 94 with B, 43 with V)."
