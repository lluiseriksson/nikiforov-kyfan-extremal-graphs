import Lake
open Lake DSL

package nikiforovKyFan where
  leanOptions := #[
    ⟨`warningAsError, true⟩
  ]

@[default_target]
lean_lib NikiforovKyFan where
  roots := #[`NikiforovKyFan.Main, `NikiforovKyFan.AuditAxioms]
