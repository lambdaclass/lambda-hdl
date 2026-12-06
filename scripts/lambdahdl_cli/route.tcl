# Controlled combinational block comparison on the ORFS Nangate45 platform.
set p $::env(ROUTE_PLATFORM)
read_liberty ../../cells.lib
read_lef $p/lef/NangateOpenCellLibrary.tech.lef
read_lef $p/lef/NangateOpenCellLibrary.macro.mod.lef
read_verilog mapped.v
link_design ExploreTop
initialize_floorplan -die_area {0 0 60 60} -core_area {4 4 56 56} -site FreePDK45_38x28_10R_NP_162NW_34O
source $p/make_tracks.tcl
create_clock -name io -period 10
set_input_delay 0 -clock io [all_inputs]
set_output_delay 0 -clock io [all_outputs]
set_input_transition 0.02 [all_inputs]
set_load 2 [all_outputs]
# Fix inputs on the west edge and outputs on the east, including unused ports.
foreach {ports x} [list [all_inputs] 0 [all_outputs] 60] {
  set names {}
  foreach port $ports {lappend names [get_full_name $port]}
  set i 0
  foreach name [lsort -dictionary $names] {
    set y [expr {60.0 * [incr i] / (1 + [llength $names])}]
    place_pin -pin_name $name -layer metal5 -location [list $x $y] -force_to_die_boundary
  }
}
write_pin_placement pins.tcl
global_placement -density 0.40
detailed_placement
check_placement
set_routing_layers -signal metal2-metal6
global_route
detailed_route -output_drc drc.rpt
if {![design_is_routed] || [detailed_route_num_drvs] != 0} {error "incomplete or violating detailed route"}
write_def routed.def
extract_parasitics -ext_model_file $p/rcx_patterns.rules
write_spef routed.spef
read_spef routed.spef
report_parasitic_annotation > annotation.rpt
report_checks -from [all_inputs] -to [all_outputs] -path_delay max -format json > timing.json
# A GUI-enabled build can render offscreen. Routing and timing also run on headless builds.
if {[catch {save_image layout.png -resolution 0.09} message]} {
  puts "Layout preview unavailable: $message"
}

# Geometry for the report's interactive view, in the same DB units as routed.def.
set cells [open layout-cells.tsv w]
foreach inst [[ord::get_db_block] getInsts] {
  set box [$inst getBBox]
  puts $cells [join [list [$inst getName] [[$inst getMaster] getName] [$box xMin] [$box yMin] [$box xMax] [$box yMax]] "\t"]
}
close $cells
