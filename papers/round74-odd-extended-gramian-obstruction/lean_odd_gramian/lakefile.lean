import Lake
open Lake DSL

package odd_gramian where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib OddGramian where
  roots := #[`OddGramian]
