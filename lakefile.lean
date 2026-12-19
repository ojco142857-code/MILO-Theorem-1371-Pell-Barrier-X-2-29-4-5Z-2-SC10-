import Lake
open Lake DSL

package Teorema1371BarreraPellSC10 where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib Teorema1371BarreraPellSC10 where
  roots := #[`Teorema1371BarreraPellSC10]

lean_lib Teorema1371BarreraPellSC10Verificado where
  roots := #[`Teorema1371BarreraPellSC10Verificado]
