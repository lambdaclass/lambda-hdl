import Lake
open Lake DSL

package «lambda-hdl» where
  version := v!"0.18.0"

@[default_target]
lean_lib «LambdaHDL» where
  roots := #[`LambdaHDL]

lean_exe «lambda-hdl-gen» where
  root := `LambdaHDL.Main

lean_exe «lambda-hdl-difftest» where
  root := `LambdaHDL.DiffTest
