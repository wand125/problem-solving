import Lake
open Lake DSL
package disk7 where
  leanOptions := #[⟨`pp.unicode.fun, true⟩, ⟨`relaxedAutoImplicit, false⟩]
require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.33.1"
@[default_target] lean_lib Disk7
