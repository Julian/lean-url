import VersoManual
import UrlManual

open Verso.Genre.Manual

def config : RenderConfig := {
  emitTeX := false,
  emitHtmlSingle := .no,
  emitHtmlMulti := .immediately,
  htmlDepth := 2,
  sourceLink := some "https://github.com/Julian/lean-url",
  issueLink := some "https://github.com/Julian/lean-url/issues"
}

def main (args : List String) : IO UInt32 :=
  manualMain (%doc UrlManual) (options := args) (config := config)
