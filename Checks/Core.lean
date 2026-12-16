import PackedWeight

/-! Explicit finite checks of the generator matrices in Tables 1 and 2.
Digits 0,1,2,3 denote 0,1,ω,1+ω, with ω²=ω+1.
Coordinate zero is the least significant bit of each coefficient plane. -/
namespace TableChecks

abbrev Word := Nat × Nat

def add (x y : Word) : Word := (x.1 ^^^ y.1, x.2 ^^^ y.2)
def omegaMul (x : Word) : Word := (x.2, x.1 ^^^ x.2)

def pack (s : String) : Word :=
  s.toList.foldr (fun c tail =>
    let a := c.toNat - '0'.toNat
    (2*tail.1 + a%2, 2*tail.2 + a/2)) (0,0)

abbrev countBits := PackedWeight.wt

def wt (x : Word) : Nat := countBits (x.1 ||| x.2)

/-- Sum of coordinatewise products of x and conjugate(y). -/
def hermitian (x y : Word) : Word :=
  let a := y.1 ^^^ y.2
  let b := y.2
  (countBits ((x.1 &&& a) ^^^ (x.2 &&& b)) % 2,
   countBits ((x.1 &&& b) ^^^ (x.2 &&& a) ^^^ (x.2 &&& b)) % 2)

def gramRow (g : List Word) (x : Word) : Word :=
  g.foldr (fun y rest =>
    let z := hermitian x y
    (2*rest.1 + z.1, 2*rest.2 + z.2)) (0,0)

structure Stats where
  parent : Nat
  output : Nat
  protectedDist : Nat
  kernelSize : Nat
  lcd : Bool

/-- Traverse all coefficient vectors. The Boolean records whether a nonzero
coefficient has been chosen, including when the resulting word is zero. -/
def survey (n : Nat) (mask : Nat) (rs : List (Word × Word)) (x h : Word)
    (used : Bool) (s : Stats) : Stats :=
  match rs with
  | [] =>
    let protectedWord := (x.1 >>> n == 0 && x.2 >>> n == 0)
    if !used then {s with kernelSize := s.kernelSize+1} else
      let d := wt x
      { parent := min s.parent (countBits ((x.1 ||| x.2) &&& mask))
        output := min s.output d
        protectedDist := if protectedWord then min s.protectedDist d else s.protectedDist
        kernelSize := s.kernelSize + (if protectedWord then 1 else 0)
        lcd := s.lcd && h != (0,0) }
  | (g,b)::rest =>
    let go := fun y v u acc => survey n mask rest y v u acc
    let s := go x h used s
    let s := go (add x g) (add h b) true s
    let s := go (add x (omegaMul g)) (add h (omegaMul b)) true s
    go (add (add x g) (omegaMul g)) (add (add h b) (omegaMul b)) true s

/-- Pack a coefficient vector in base four. Scaling by ω acts independently
on each pair of bits. -/
def scaleCoeffs (k v : Nat) : Nat :=
  let lo := (4^k-1)/3
  let a := v &&& lo
  let b := (v >>> 1) &&& lo
  b ||| ((a ^^^ b) <<< 1)

def values (rows : List Word) : Array Word :=
  rows.foldl (fun words g =>
    let h := omegaMul g
    words ++ words.map (add g) ++ words.map (add h) ++ words.map (add (add g h)))
    #[(0,0)]

def rowChoices (k mask p : Nat) : List Nat :=
  ((List.range k).filter (fun j => p < j && !mask.testBit j)).foldl
    (fun vs j => vs.flatMap (fun v => (List.range 4).map (fun a => v ||| (a <<< (2*j)))))
    [1 <<< (2*p)]

/-- Process pivots from right to left. For a new normalized row v, every new
projective point has a representative in v + span. -/
def betterBasis (k mask : Nat) (good : Array Bool) (span : List Nat) : List Nat → Bool
  | [] => true
  | p::ps => (rowChoices k mask p).any fun v =>
    span.all (fun u => good[v ^^^ u]!) &&
      (ps.isEmpty || (let w := scaleCoeffs k v
                      betterBasis k mask good (span ++ span.map (· ^^^ v) ++
                        span.map (· ^^^ w) ++ span.map (· ^^^ (v ^^^ w))) ps))

def maximalProtected (n k D : Nat) (g : List Word) : Bool :=
  let mask := 2^n-1
  let parent := g.map (fun x => (x.1 &&& mask,x.2 &&& mask))
  let ys := values parent
  let hullImages := values (parent.map (gramRow parent))
  let good := ys.mapIdx fun i x => wt x > D && hullImages[i]! != (0,0)
  !(List.range (2^k)).any fun pivots =>
    let ps := (List.range k).filter (fun p => pivots.testBit p)
    ps.length == k-3 && betterBasis k pivots good [0] ps.reverse

def checkDistances (n k d N D : Nat) (rows : List String) : Bool :=
  let valid := rows.length == k && n < N && k ≥ 3 &&
    rows.all (fun s => s.length == N && s.toList.all (fun c => "0123".toList.contains c))
  let g := rows.map pack
  let s := survey n (2^n-1) (g.zip (g.map (gramRow g))) (0,0) (0,0) false
    ⟨N+1,N+1,N+1,0,true⟩
  valid && s.parent == d && s.output == D && s.protectedDist == D &&
    s.kernelSize == 4^(k-3) && s.lcd

def checkRow (n k d N D : Nat) (rows : List String) : Bool :=
  checkDistances n k d N D rows && maximalProtected n k D (rows.map pack)

end TableChecks
