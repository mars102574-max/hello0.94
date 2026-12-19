import Psi094.Final.Cover

/- Dyadic logarithmic endpoints with a margin of at least 64 grid steps.
All twelve real intervals are checked against the rounded exponential bounds. -/
namespace Psi094.Final.Nodes
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 131072
set_option Elab.async false

def left11 : Eval.Lattice := ⟨791162213589, 57237079226⟩

theorem left11_covers : left11.check 10000000000 52900000000 = true := by decide +kernel

def right11 : Eval.Lattice := ⟨848399292686, 21879142397⟩

theorem right11_covers : right11.check 52900000000 100000000000 = true := by decide +kernel

def left12 : Eval.Lattice := ⟨870278434954, 44012551926⟩

theorem left12_covers : left12.check 100000000000 360000000000 = true := by decide +kernel

def right12 : Eval.Lattice := ⟨914290986751, 35103669697⟩

theorem right12_covers : right12.check 360000000000 1000000000000 = true := by decide +kernel

def left13 : Eval.Lattice := ⟨949394656319, 62967019762⟩

theorem left13_covers : left13.check 1000000000000 6250000000000 = true := by decide +kernel

def right13 : Eval.Lattice := ⟨1012361675952, 16149201862⟩

theorem right13_covers : right13.check 6250000000000 10000000000000 = true := by decide +kernel

def row14 : Eval.Lattice := ⟨1028510877685, 79116221494⟩

theorem row14_covers : row14.check 10000000000000 100000000000000 = true := by decide +kernel

def row15 : Eval.Lattice := ⟨1107627099050, 79116221494⟩

theorem row15_covers : row15.check 100000000000000 1000000000000000 = true := by decide +kernel

def row16 : Eval.Lattice := ⟨1186743320415, 79116221495⟩

theorem row16_covers : row16.check 1000000000000000 10000000000000000 = true := by decide +kernel

def row17 : Eval.Lattice := ⟨1265859541781, 79116221494⟩

theorem row17_covers : row17.check 10000000000000000 100000000000000000 = true := by decide +kernel

def row18 : Eval.Lattice := ⟨1344975763146, 79116221494⟩

theorem row18_covers : row18.check 100000000000000000 1000000000000000000 = true := by decide +kernel

def row19 : Eval.Lattice := ⟨1424091984511, 79116221495⟩

theorem row19_covers : row19.check 1000000000000000000 10000000000000000000 = true := by decide +kernel

end Psi094.Final.Nodes
