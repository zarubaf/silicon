-- SPDX-License-Identifier: Apache-2.0
import Silicon.Core.Main
import Silicon.Source.Cli
import Silicon.Source.Certify
import Silicon.Source.Serve

/-!
The root of `silicon-check`. It dispatches each command to the core IR or to the front end,
so the `Core` modules import nothing from `Source`. It imports no proof module.
-/
namespace Silicon

def usage : IO UInt32 :=
  Core.Cli.usageError
    ("usage: silicon-check {check|run|lower [--models]} FILE\n" ++
      "       silicon-check serve\n" ++ Source.Cli.usage)

/-! A front-end command. -/
def source (cmd : String) (rest : List String) : IO UInt32 := do
  match ← Source.Cli.execute cmd rest with
  | .ok code => pure code
  | .error msg => Core.Cli.usageError msg

def main (args : List String) : IO UInt32 := do
  try
    let code ← match args with
      | ["check", file] => Core.Cli.execute .check file
      | ["run", file] => Core.Cli.execute .run file
      | ["lower", file] => Core.Cli.execute .lower file
      | ["lower", "--models", file] => Core.Cli.execute .models file
      | "parse" :: rest => source "parse" rest
      | "eval" :: rest => source "eval" rest
      | "cost" :: rest => source "cost" rest
      | "elab" :: rest => source "elab" rest
      | "observe" :: rest => source "observe" rest
      | "names" :: rest => source "names" rest
      | "contract" :: rest => source "contract" rest
      | "schema" :: rest => source "schema" rest
      | "run" :: rest => source "run" rest
      | "validate" :: rest => source "validate" rest
      | "certify" :: rest => do
        match ← Source.Certify.execute rest with
        | .ok code => pure code
        | .error msg => Core.Cli.usageError msg
      | "serve" :: rest => do
        match ← Source.Serve.execute rest with
        | .ok code => pure code
        | .error msg => Core.Cli.usageError msg
      | _ => usage
    (← IO.getStdout).flush
    return code
  catch e => Core.Cli.usageError e.toString

end Silicon

def main (args : List String) : IO UInt32 := Silicon.main args
