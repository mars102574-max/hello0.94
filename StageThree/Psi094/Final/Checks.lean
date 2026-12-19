import Psi094.Final.Assemble
import Psi094.Final.Cells
import Psi094.Final.Nodes

namespace Psi094.Final
open Buthe
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

def Band.Cells (w : Band) (q : Eval.Lattice) (xs : List ZeroBox) : Prop :=
  0 < w.H → MeshGrid w.H xs (w.room xs) q.origin Eval.step q.cells

theorem Band.cells_sound {w : Band} {q : Eval.Lattice} {xs : List ZeroBox}
    (cover : q.check w.l w.u = true) (hp : 0 < w.H) (g : w.Cells q xs) :
    w.Tests xs := by
  obtain ⟨hn,h₁,h₂⟩ := Eval.Lattice.sound cover
  exact ⟨q.origin,Eval.step,q.cells,hn,by norm_num [Eval.step],le_rfl,h₁,h₂,g hp⟩

structure Checks (pre : List ZeroBox) (v : Direct300.Rows) : Prop where
  left11 : Final.left11.Cells Nodes.left11 (table pre v.p11)
  right11 : Final.right11.Cells Nodes.right11 (table pre v.p11)
  left12 : Final.left12.Cells Nodes.left12 (table pre v.p12)
  right12 : Final.right12.Cells Nodes.right12 (table pre v.p12)
  left13 : Final.left13.Cells Nodes.left13 (table pre v.p13)
  right13 : Final.right13.Cells Nodes.right13 (table pre v.p13)
  row14 : Final.row14.Cells Nodes.row14 (table pre v.p15)
  row15 : Final.row15.Cells Nodes.row15 (table pre v.p15)
  row16 : Final.row16.Cells Nodes.row16 (table pre v.p16)
  row17 : Final.row17.Cells Nodes.row17 (table pre v.p17)
  row18 : Final.row18.Cells Nodes.row18 (table pre v.p18)
  row19 : Final.row19.Cells Nodes.row19 (table pre v.p19)

variable {pre : List ZeroBox} {v : Direct300.Rows}

theorem Checks.sound (g : Checks pre v) : Samples pre v where
  left11 := Band.cells_sound (w:=Final.left11) Nodes.left11_covers (by decide) g.left11
  right11 := Band.cells_sound (w:=Final.right11) Nodes.right11_covers (by decide) g.right11
  left12 := Band.cells_sound (w:=Final.left12) Nodes.left12_covers (by decide) g.left12
  right12 := Band.cells_sound (w:=Final.right12) Nodes.right12_covers (by decide) g.right12
  left13 := Band.cells_sound (w:=Final.left13) Nodes.left13_covers (by decide) g.left13
  right13 := Band.cells_sound (w:=Final.right13) Nodes.right13_covers (by decide) g.right13
  row14 := Band.cells_sound (w:=Final.row14) Nodes.row14_covers (by decide) g.row14
  row15 := Band.cells_sound (w:=Final.row15) Nodes.row15_covers (by decide) g.row15
  row16 := Band.cells_sound (w:=Final.row16) Nodes.row16_covers (by decide) g.row16
  row17 := Band.cells_sound (w:=Final.row17) Nodes.row17_covers (by decide) g.row17
  row18 := Band.cells_sound (w:=Final.row18) Nodes.row18_covers (by decide) g.row18
  row19 := Band.cells_sound (w:=Final.row19) Nodes.row19_covers (by decide) g.row19

theorem from_checks (low : PsiBoundOn 11 10000000000) (seed : Initial pre)
    (z : Direct300.Results v) (g : Checks pre v) : PsiBoundOn 11 (10^19) :=
  assemble low seed z g.sound

#print axioms from_checks
end Psi094.Final
