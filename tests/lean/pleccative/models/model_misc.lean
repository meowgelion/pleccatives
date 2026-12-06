/-
  the rest of the compendium's provisional material

  * multivalued product H(s,t): only H(−,|) = {+} and H(|,−) = {+,−} are given.
    if + acts as 1, there are 49 ways to fill in the remaining entries; NONE is
    strictly (hyper)associative, and exactly 16 are weakly associative (the two
    bracketings always share an answer). checked by the kernel (`completions`).
    (a python search over all 823 543 fillings without assuming a 1: 49 strictly
    associative ones exist, none with + as 1.)
  * orderings: no transitive irreflexive relation contains the cyclic dominance
    |1 < −1 < +1 < |1, and no asymmetric relation contains both the intermediate
    order's |1 < +1 and the cycle's +1 < |1.
  * the spiral model and model L define no operations yet; L's one concrete claim
    (with α + β + γ = 0, exponents only see ℝ³/(1,1,1)) is `to_plane_triple`, and
    concrete models of it are the plane and the circulant matrices.
  * the sign-system no-go (even number of signs) in its precise small forms:
    `minus_collapses`, `no_group_with_minus`, and model V shows six signs work.
-/
import pleccative.models.model_i

namespace pleccative.model_misc

/-- a subset of {+, −, |} -/
structure sset where
  p : Bool
  n : Bool
  q : Bool
  deriving DecidableEq, Repr

def mem (s : sign) (A : sset) : Bool := match s with | .pos => A.p | .neg => A.n | .plec => A.q
def single : sign → sset | .pos => ⟨true, false, false⟩ | .neg => ⟨false, true, false⟩ | .plec => ⟨false, false, true⟩
def union (A B : sset) : sset := ⟨A.p || B.p, A.n || B.n, A.q || B.q⟩
def empty : sset := ⟨false, false, false⟩
def nonempty (A : sset) : Bool := A.p || A.n || A.q
def inter (A B : sset) : sset := ⟨A.p && B.p, A.n && B.n, A.q && B.q⟩

def nonempties : List sset :=
  [⟨true,false,false⟩, ⟨false,true,false⟩, ⟨false,false,true⟩, ⟨true,true,false⟩,
   ⟨true,false,true⟩, ⟨false,true,true⟩, ⟨true,true,true⟩]

/-- the table with + as 1, the two given entries, and (−,−), (|,|) free -/
def table (nn qq : sset) : sign → sign → sset
  | .pos, s => single s
  | s, .pos => single s
  | .neg, .plec => single .pos
  | .plec, .neg => ⟨true, true, false⟩
  | .neg, .neg => nn
  | .plec, .plec => qq

def signs : List sign := [.pos, .neg, .plec]

def ext (h : sign → sign → sset) (A B : sset) : sset :=
  signs.foldl (fun acc a => signs.foldl (fun acc b =>
    if mem a A && mem b B then union acc (h a b) else acc) acc) empty

def strict_b (h : sign → sign → sset) : Bool :=
  signs.all fun a => signs.all fun b => signs.all fun c =>
    ext h (h a b) (single c) == ext h (single a) (h b c)

def weak_b (h : sign → sign → sset) : Bool :=
  signs.all fun a => signs.all fun b => signs.all fun c =>
    nonempty (inter (ext h (h a b) (single c)) (ext h (single a) (h b c)))

def all_tables : List (sign → sign → sset) :=
  nonempties.flatMap fun nn => nonempties.map fun qq => table nn qq

theorem completions :
    all_tables.length = 49 ∧
    (all_tables.filter strict_b).length = 0 ∧
    (all_tables.filter weak_b).length = 16 := by
  decide

/-! ### orderings -/

theorem cyclic_dominance_not_transitive (lt : arms → arms → Prop)
    (irr : ∀ x, ¬ lt x x) (tr : ∀ x y z, lt x y → lt y z → lt x z)
    (h1 : lt (arms.plec 1) (arms.minus 1)) (h2 : lt (arms.minus 1) (arms.plus 1))
    (h3 : lt (arms.plus 1) (arms.plec 1)) : False :=
  irr _ (tr _ _ _ (tr _ _ _ h1 h2) h3)

theorem orders_conflict (lt : arms → arms → Prop) (asym : ∀ x y, lt x y → ¬ lt y x)
    (inter_order : lt (arms.plec 1) (arms.plus 1)) (cycle : lt (arms.plus 1) (arms.plec 1)) : False :=
  asym _ _ inter_order cycle

end pleccative.model_misc
