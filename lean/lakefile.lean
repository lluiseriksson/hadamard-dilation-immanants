import Lake
open Lake DSL

package hadamard_dilation where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib HadamardDilation where
  roots := #[`HadamardDilation]

lean_lib AuditAxioms where
  roots := #[`AuditAxioms]
