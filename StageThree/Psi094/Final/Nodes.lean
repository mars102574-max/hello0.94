import Psi094.Final.Cover

/- Dyadic logarithmic endpoints with a margin of at least 512 grid steps.
All twelve real intervals are checked against the rounded exponential bounds. -/
namespace Psi094.Final.Nodes
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 131072
set_option Elab.async false

def left11 : Eval.Lattice := ⟨6329297708712, 457896633808⟩

theorem left11_covers : left11.check 10000000000 52900000000 = true := by decide +kernel

def right11 : Eval.Lattice := ⟨6787194341488, 175033139176⟩

theorem right11_covers : right11.check 52900000000 100000000000 = true := by decide +kernel

def left12 : Eval.Lattice := ⟨6962227479632, 352100415408⟩

theorem left12_covers : left12.check 100000000000 360000000000 = true := by decide +kernel

def right12 : Eval.Lattice := ⟨7314327894008, 280829357576⟩

theorem right12_covers : right12.check 360000000000 1000000000000 = true := by decide +kernel

def left13 : Eval.Lattice := ⟨7595157250552, 503736158096⟩

theorem left13_covers : left13.check 1000000000000 6250000000000 = true := by decide +kernel

def right13 : Eval.Lattice := ⟨8098893407616, 129193614896⟩

theorem right13_covers : right13.check 6250000000000 10000000000000 = true := by decide +kernel

def row14 : Eval.Lattice := ⟨8228087021480, 632929771952⟩

theorem row14_covers : row14.check 10000000000000 100000000000000 = true := by decide +kernel

def row15 : Eval.Lattice := ⟨8861016792400, 632929771952⟩

theorem row15_covers : row15.check 100000000000000 1000000000000000 = true := by decide +kernel

def row16 : Eval.Lattice := ⟨9493946563320, 632929771960⟩

theorem row16_covers : row16.check 1000000000000000 10000000000000000 = true := by decide +kernel

def row17 : Eval.Lattice := ⟨10126876334248, 632929771952⟩

theorem row17_covers : row17.check 10000000000000000 100000000000000000 = true := by decide +kernel

def row18 : Eval.Lattice := ⟨10759806105168, 632929771952⟩

theorem row18_covers : row18.check 100000000000000000 1000000000000000000 = true := by decide +kernel

def row19 : Eval.Lattice := ⟨11392735876088, 632929771960⟩

theorem row19_covers : row19.check 1000000000000000000 10000000000000000000 = true := by decide +kernel

end Psi094.Final.Nodes
