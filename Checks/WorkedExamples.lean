import Checks.Core

namespace TableChecks

theorem optimal_105 : checkRow 94 4 69 105 77
    ["100011201233210211000030000001001201003213011331231123232012032233222222322232330333332311111113112122322", "010010321310131230100003132223110321300003232212013113132133010022332021310213223131002320112011101101110", "001032131013123010010200232232313301233122031021313000331213202001010131223232322200013121233132110202031", "000112012332102110001332210101313230021323202003121120020333231311011223200302321112233000321133122210110"] = true := by native_decide

/-- Example 3.1, in the hull basis displayed in the manuscript. -/
def example31Rows : List String :=
  ["100232322122000011", "010231032033011100",
   "001013330322100101", "121103213132000000"]

theorem example31_parameters : checkRow 12 4 7 18 11 example31Rows = true := by
  native_decide

/-- Each normalized column on the first three rows is indexed by its
base-four digits. Its fourth entry is zero to preserve the last row. -/
def example31Columns : List Nat :=
  (List.range 3).flatMap fun p => rowChoices 3 (2^p) p

def example31Constraints : List (Nat × Nat) := Id.run do
  let parent := example31Rows.map fun s => pack (String.ofList (s.toList.take 12))
  let words := values parent
  let gains := example31Columns.map fun q =>
    values ((List.range 4).map fun j =>
      let a := (q >>> (2*j)) % 4
      (a % 2, a / 2))
  let mut constraints := []
  for i in [1:words.size] do
    let need := 11 - wt words[i]!
    if need > 0 then
      let mask := gains.foldr (fun col bits =>
        2*bits + (if col[i]! != (0,0) then 1 else 0)) 0
      constraints := (need, mask) :: constraints
  return constraints

/-- Enumerate multisets in nondecreasing order, allowing repeated columns. -/
def example31Feasible (constraints : List (Nat × Nat)) (first : Nat)
    (chosen : List Nat) : Nat → Bool
  | 0 => constraints.all fun (need,mask) => need ≤ (chosen.filter mask.testBit).length
  | s+1 => ((List.range (21-first)).any fun offset =>
      let j := first + offset
      example31Feasible constraints j (j::chosen) s)

/-- No five columns suffice even for the distance condition alone. A
shorter feasible list could be padded to five without decreasing weights. -/
theorem example31_five_columns_insufficient :
    example31Columns.length = 21 ∧ example31Feasible example31Constraints 0 [] 5 = false := by
  native_decide

theorem five_column_example : checkRow 35 5 23 40 27
    ["1131311313122101322032121330222122222222", "0132221011123202312003310011111113100011", "2012101230011002100103121221113121112301", "0212321223002222320231001323320212100000", "3010131012331223032321213011000332100000"] = true := by native_decide

/-- Exhaust all two-row echelon bases in the worked five-dimensional parent.
Within each coset, its smallest integer label identifies the coset uniquely. -/
def exampleDeficits (rows : List String) : List Nat := Id.run do
  let gs := rows.map (fun s => pack (String.ofList (s.toList.take 35)))
  let ws := (values gs).map wt
  let hs := values (gs.map (gramRow gs))
  let mut totals := []
  for mask in List.range 32 do
    let piv := (List.range 5).filter (fun i => mask.testBit i)
    if let [p,q] := piv then
      for v in rowChoices 5 mask p do
        for w in rowChoices 5 mask q do
          let orbit := fun u => [0,u,scaleCoeffs 5 u,u ^^^ scaleCoeffs 5 u]
          let space := (orbit v).flatMap (fun x => (orbit w).map (fun y => x ^^^ y))
          if space.all (fun x => x == 0 || (ws[x]! ≥ 27 && hs[x]! != (0,0))) then
            let mut mins := Array.replicate 1024 36
            for u in List.range 1024 do
              let c := space.foldl (fun a b => min a (u ^^^ b)) u
              if c != 0 then mins := mins.modify c (min ws[u]!)
            totals := ((mins.foldl (fun a b => a + (27-b)) 0)/3)::totals
  return totals

def exampleTotals := exampleDeficits ["1131311313122101322032121330222122222222", "0132221011123202312003310011111113100011", "2012101230011002100103121221113121112301", "0212321223002222320231001323320212100000", "3010131012331223032321213011000332100000"]

theorem minimum_five_columns : exampleTotals.length = 21 ∧ exampleTotals.min? = some 73 ∧
    (73+15)/16 = 5 := by native_decide

/-- The nonzero suffixes fall in triples of scalar multiples. -/
def exampleProfile (rows : List String) : List Nat := Id.run do
  let parent := rows.map (fun s => pack (String.ofList (s.toList.take 35)))
  let added := rows.map (fun s => pack (String.ofList (s.toList.drop 35)))
  let mut mins : Std.HashMap Word Nat := {}
  for (w,x) in (values parent).zip (values added) do
    if x != (0,0) then mins := mins.insert x (min (mins.getD x 36) (wt w))
  let ws := mins.toList.map Prod.snd
  return [ws.length,ws.count 23,ws.count 24,ws.count 25]

theorem displayed_subcode_profile :
    exampleProfile ["1131311313122101322032121330222122222222", "0132221011123202312003310011111113100011", "2012101230011002100103121221113121112301", "0212321223002222320231001323320212100000", "3010131012331223032321213011000332100000"] =
      [3*21,3*11,3*9,3*1] := by native_decide

end TableChecks
