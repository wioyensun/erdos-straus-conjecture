import VerifiedChecker.Kernel

open VerifiedChecker

private def parseEq? (s : String) : Option SalezEq :=
  match s with
  | "1a" => some .eq1a
  | "1b" => some .eq1b
  | "1c" => some .eq1c
  | "2a" => some .eq2a
  | "2b" => some .eq2b
  | "2c" => some .eq2c
  | "2d" => some .eq2d
  | _    => none

private def eqIdx : SalezEq → Nat
  | .eq1a => 0 | .eq1b => 1 | .eq1c => 2 | .eq2a => 3
  | .eq2b => 4 | .eq2c => 5 | .eq2d => 6

private def trimLine (s : String) : String :=
  if s.endsWith "\r" then (s.dropEnd 1).toString else s

private def N_MAX_1E19 : Nat := 10000000000000000000

private def runCerts (path : System.FilePath) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let content ← IO.FS.readFile path
  let lines := content.splitOn "\n"
  let mut first := true
  let mut passCnt : Nat := 0
  let mut failCnt : Nat := 0
  let mut eqPass : Array Nat := #[0, 0, 0, 0, 0, 0, 0]
  let mut eqFail : Array Nat := #[0, 0, 0, 0, 0, 0, 0]
  let mut distinctD : Array Nat := #[]
  for raw in lines do
    let line := trimLine raw
    if line.isEmpty then continue
    if first then
      first := false
      if line != "d\trem\teq\tt\tp1\tp2\tp3\tp4" then
        IO.eprintln s!"Unexpected certs header: {line}"
        return 2
      continue
    let cols := line.splitOn "\t"
    if cols.length != 8 then
      failCnt := failCnt + 1
      IO.eprintln s!"Bad column count: {line}"
      continue
    match cols[0]!.toNat?, cols[1]!.toNat?, parseEq? cols[2]!,
          cols[4]!.toNat?, cols[5]!.toNat?, cols[6]!.toNat?, cols[7]!.toNat? with
    | some d, some rem, some eq, some p1, some p2, some p3, some p4 =>
      if !distinctD.contains d then
        distinctD := distinctD.push d
      let i := eqIdx eq
      if checkCert eq d rem p1 p2 p3 p4 then
        passCnt := passCnt + 1
        eqPass := eqPass.modify i (· + 1)
      else
        failCnt := failCnt + 1
        eqFail := eqFail.modify i (· + 1)
        if failCnt ≤ 5 then
          IO.eprintln s!"CERT FAIL: {line}"
    | _, _, _, _, _, _, _ =>
      failCnt := failCnt + 1
      if failCnt ≤ 5 then
        IO.eprintln s!"CERT PARSE FAIL: {line}"
  let t1 ← IO.monoMsNow
  let elapsedMs := t1 - t0
  IO.println s!"\{\"mode\":\"certs\",\"distinct_d\":{distinctD.size},\"passed\":{passCnt},\"failed\":{failCnt},\"elapsed_ms\":{elapsedMs},\"per_eq_pass\":\{\"1a\":{eqPass[0]!},\"1b\":{eqPass[1]!},\"1c\":{eqPass[2]!},\"2a\":{eqPass[3]!},\"2b\":{eqPass[4]!},\"2c\":{eqPass[5]!},\"2d\":{eqPass[6]!}},\"per_eq_fail\":\{\"1a\":{eqFail[0]!},\"1b\":{eqFail[1]!},\"1c\":{eqFail[2]!},\"2a\":{eqFail[3]!},\"2b\":{eqFail[4]!},\"2c\":{eqFail[5]!},\"2d\":{eqFail[6]!}}}"
  return if failCnt == 0 && passCnt > 0 then 0 else 1

private structure WitStats where
  passCnt : Nat := 0
  failCnt : Nat := 0
  t1Cnt   : Nat := 0
  t2Cnt   : Nat := 0
  maxE    : Nat := 0
  minP    : Nat := 0
  maxP    : Nat := 0

private def checkWitnessFile (path : System.FilePath) (maxN : Nat) (st : WitStats) : IO WitStats := do
  let content ← IO.FS.readFile path
  let lines := content.splitOn "\n"
  let mut first := true
  let mut s := st
  for raw in lines do
    let line := trimLine raw
    if line.isEmpty then continue
    if first then
      first := false
      if line != "p\te\ttype\ta\tb\tc\td" then
        IO.eprintln s!"Unexpected witness header in {path}: {line}"
        return { s with failCnt := s.failCnt + 1 }
      continue
    let cols := line.splitOn "\t"
    if cols.length != 7 then
      s := { s with failCnt := s.failCnt + 1 }
      continue
    match cols[0]!.toNat?, cols[1]!.toNat?, cols[2]!,
          cols[3]!.toNat?, cols[4]!.toNat?, cols[5]!.toNat?, cols[6]!.toNat? with
    | some p, some e, typ, some a, some b, some c, some d =>
      let ok :=
        (p ≤ maxN) &&
        (if typ == "I" then checkTypeI p e a b c d
         else if typ == "II" then checkTypeII p e a b c d
         else false)
      if ok then
        let t1 := if typ == "I" then s.t1Cnt + 1 else s.t1Cnt
        let t2 := if typ == "II" then s.t2Cnt + 1 else s.t2Cnt
        let me := if e > s.maxE then e else s.maxE
        let mnp := if s.minP == 0 || p < s.minP then p else s.minP
        let mxp := if p > s.maxP then p else s.maxP
        s := { passCnt := s.passCnt + 1, failCnt := s.failCnt,
               t1Cnt := t1, t2Cnt := t2, maxE := me, minP := mnp, maxP := mxp }
      else
        s := { s with failCnt := s.failCnt + 1 }
        if s.failCnt ≤ 5 then
          IO.eprintln s!"WITNESS FAIL in {path}: {line}"
    | _, _, _, _, _, _, _ =>
      s := { s with failCnt := s.failCnt + 1 }
      if s.failCnt ≤ 5 then
        IO.eprintln s!"WITNESS PARSE FAIL in {path}: {line}"
  return s

private def runWitnessFile (path : System.FilePath) (maxN : Nat := N_MAX_1E19) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let st ← checkWitnessFile path maxN {}
  let t1 ← IO.monoMsNow
  IO.println s!"\{\"mode\":\"witness_file\",\"files\":1,\"passed\":{st.passCnt},\"failed\":{st.failCnt},\"type_I\":{st.t1Cnt},\"type_II\":{st.t2Cnt},\"max_e\":{st.maxE},\"min_p\":{st.minP},\"max_p\":{st.maxP},\"elapsed_ms\":{t1 - t0}}"
  return if st.failCnt == 0 && st.passCnt > 0 then 0 else 1

private def runWitnessDir (dir : System.FilePath) (maxN : Nat := N_MAX_1E19) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let entries ← dir.readDir
  let mut tsvs : Array System.FilePath := #[]
  for entry in entries do
    if entry.fileName.startsWith "witnesses_" && entry.fileName.endsWith ".tsv" then
      tsvs := tsvs.push entry.path
  tsvs := tsvs.qsort (fun a b => a.toString < b.toString)
  let mut st : WitStats := {}
  for p in tsvs do
    st ← checkWitnessFile p maxN st
  let t1 ← IO.monoMsNow
  IO.println s!"\{\"mode\":\"witnesses_dir\",\"files\":{tsvs.size},\"passed\":{st.passCnt},\"failed\":{st.failCnt},\"type_I\":{st.t1Cnt},\"type_II\":{st.t2Cnt},\"max_e\":{st.maxE},\"min_p\":{st.minP},\"max_p\":{st.maxP},\"elapsed_ms\":{t1 - t0}}"
  return if st.failCnt == 0 && st.passCnt > 0 && tsvs.size > 0 then 0 else 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--certs", p]                         => runCerts ⟨p⟩
  | ["--witness-file", p]                  => runWitnessFile ⟨p⟩
  | ["--witness-file", p, "--max-n", nStr] =>
    match nStr.toNat? with
    | some n => runWitnessFile ⟨p⟩ n
    | none   => IO.eprintln s!"Invalid --max-n: {nStr}"; return 2
  | ["--witnesses-dir", p]                 => runWitnessDir ⟨p⟩
  | ["--witnesses-dir", p, "--max-n", nStr] =>
    match nStr.toNat? with
    | some n => runWitnessDir ⟨p⟩ n
    | none   => IO.eprintln s!"Invalid --max-n: {nStr}"; return 2
  | _ =>
    IO.eprintln "Usage: es_verified_checker [--certs <file> | --witness-file <file> [--max-n <N>] | --witnesses-dir <dir> [--max-n <N>]]"
    return 2
