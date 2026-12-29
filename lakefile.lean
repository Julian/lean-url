import Lake
open Lake DSL

def strictWarnings : Bool :=
  get_config? wfail == some "true"

package url where
  leanOptions :=
    #[⟨`autoImplicit, false⟩,
      ⟨`relaxedAutoImplicit, false⟩,
      ⟨`linter.unusedVariables, true⟩,
      ⟨`doc.verso, true⟩,
      ⟨`doc.verso.module, true⟩] ++
    (if strictWarnings then #[⟨`warningAsError, true⟩] else #[])

@[default_target]
lean_lib «Url» where
  roots := #[
    `Url,
    `Url.Error,
    `Url.Percent,
    `Url.IpAddr,
    `Url.Punycode,
    `Url.Host,
    `Url.Origin,
    `Url.Query,
    `Url.Basic,
    `Url.Proofs,
    `Url.RFC3986,
    `Url.RFC3986.Basic,
    `Url.RFC3986.Normalize,
    `Url.RFC3986.Resolve,
    `Url.RFC3986.Proofs
  ]

lean_lib «Test» where
  roots := #[`Test.WptRunner, `Test.Rfc3986Runner]

lean_lib «ProofTests» where
  srcDir := "Test"
  roots := #[`ProofTests, `ModuleProofTests]

@[test_driver]
lean_exe «url-test» where
  root := `Test.Main
  extraDepTargets := #[`ProofTests]

lean_exe «url-bench» where
  root := `Bench.Main
