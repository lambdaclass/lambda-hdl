import Lake
open Lake DSL

package «lambda-hdl» where
  version := v!"0.18.0"

require optisat from git "https://github.com/lambdaclass/truth_research.git" @ "f34ebd15084ec5ffaaad3b28a489bca0b8032406"

@[default_target]
lean_lib «LambdaHDL» where
  roots := #[`LambdaHDL]

lean_exe «lambda-hdl-gen» where
  root := `LambdaHDL.Main

lean_exe «lambda-hdl-difftest» where
  root := `LambdaHDL.DiffTest
