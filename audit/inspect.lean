import Realization
import Lean

/- Audit the kernel environment of the rebuilt import closure. Collect all axiom
   dependencies in one graph walk, including private and generated theorems.
   Count by defining module. Count separately under the YM194 name filter. -/
open Lean Meta Elab Command
set_option maxHeartbeats 0
#eval show CommandElabM Unit from do
  let env ← getEnv
  let parents := env.header.moduleNames
  let mut all : Array Name := #[]
  let mut nine : Array Name := #[]
  let mut count := 0
  let mut inRoot := 0
  let mut nModules := 0
  for m in parents do
    if m.getRoot == `Realization then nModules := nModules + 1
  let owners := env.constants.fold (init := (#[] : Array (Name × Name × ConstantInfo))) fun acc n ci =>
    match env.getModuleIdxFor? n with
    | none => acc
    | some i =>
      let m := parents[i.toNat]!
      if m.getRoot == `Realization then acc.push (m,n,ci) else acc
  for (m,n,ci) in owners do
    let s := n.toString
    match ci with
    | .thmInfo _ =>
      all := all.push n
      if n.getRoot == `Realization then
        inRoot := inRoot + 1
        if !(s.endsWith "._simp_1" || s.containsSubstr "._eq_" || s.containsSubstr ".match_" || s.containsSubstr "._proof_") then
          count := count + 1
          IO.println s!"FILTERED|{m}|{n}"
      if m == `Realization.Tenet.NineOctahedron then nine := nine.push n
      IO.println s!"THEOREM|{m}|{n}"
    | .axiomInfo _ => IO.println s!"ISSUE|AXIOM_DECLARATION|{m}|{n}"
    | _ => pure ()
  let axUnion (decls : Array Name) : Array Name :=
    let act : CollectAxioms.M Unit := decls.forM CollectAxioms.collect
    let (_, st) := (act.run env).run {}
    st.axioms
  IO.println s!"TOTAL|modules={nModules}|all_thmInfo={all.size}|Realization_root={inRoot}|YM194_filter={count}|Nine_module_all={nine.size}"
  IO.println s!"DEPENDS|all_thmInfo|{axUnion all}"
  IO.println s!"DEPENDS|Nine_module_all|{axUnion nine}"
  let targets := ["Hsel_det_one", "Hsel_frame", "Hsel_multi_force_dilution", "Hsel_topological_blind", "Tower.unitZ_mul", "Y_anomaly_free", "Y_spectrum", "abundance_G_cancels_at_horizon_seal", "associator_law", "blind_iff", "block0_left", "block1_right", "block2_right", "block3_minus_right", "characters_are_the_units", "count_at_sixth", "count_blind_to_doublets_iff", "cube_is_inversion", "doubling_is_the_corner_map", "down_lepton_steps", "eig_joint", "equation_is_stress_in_metric", "fierzPauli_ratio_unique", "fierzPauli_transverse_invariant", "gluons_form_basis_of_derivations_fixing_e7", "hypercharge_singlet_direction_unique", "israel_horizon_le_one", "israel_horizon_on_wall_iff", "israel_seal_halves_mass", "k1_stasis_tones_4_and_6", "k2_binary_collision_exact_polynomial", "k3_L_triad_crosses_resonance", "left_ne_right", "machine_all", "modes_of_the_cell", "null_ray_deflects_twice_static", "octonion_anomalous", "omega_commutes_so13_so10", "one_sphere_closes", "opposite_sum_nine", "planes_A6_actual", "reed_muller_15_from_whole_spheres", "riemannScalar_eq_curv", "rung32_single_wire_anticommutes", "rung64_two_readings_commute", "rung64_wedge_is_Jwedge", "sedenion_tear", "seeleyDeWittOneLoop", "selection_exists_unique", "shares", "slices", "so13_closes", "so13_commutes_so10", "so4_transverse_comoving_forces_pure_einstein", "sphere_law", "spheres_from_cube", "steane_7_from_octonion", "stiff_regime_fails_to_seal", "su3_closes", "torn_iff_associates", "torn_iff_closed_above", "torn_iff_commutes", "torn_iff_zero_divisor", "torn_len", "up_steps", "vacuum_scalar", "weinberg_angle", "zdCount_eq_formula"]
  for (m,n,ci) in owners do
    let s := n.toString
    if targets.any (fun suffix => suffix != "" && (s == suffix || s.endsWith ("." ++ suffix))) then
      let ty ← liftTermElabM do
        let fmt ← ppExpr ci.type
        pure (fmt.pretty.replace "\n" " ")
      IO.println s!"NAMED|{m}|{n}|{axUnion #[n]}|{ty}"
