import Lake
open Lake DSL
package «VLBMConjecture» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]
@[default_target]
lean_lib «VLBMConjecture» where
  roots := #[`VLBMConjecture]