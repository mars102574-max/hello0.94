import Psi094.Final.Interval
import Direct300.Assembly

namespace Psi094.Final
open Buthe Direct300
open Buthe.Opt.FullRHAnalytic (psiBoundOn_append psiBoundOn_mono)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

-- The first cutoff is the end of S0001. All eight cutoffs are slice boundaries.
def left11 : Band := ⟨10000000000, 52900000000, 5766770, 11683488, 100000, 230000⟩
def right11 : Band := ⟨52900000000, 100000000000, 5766770, 11683488, 230000, 316228⟩
def left12 : Band := ⟨100000000000, 360000000000, 16000000, 35014654, 316227, 600000⟩
def right12 : Band := ⟨360000000000, 1000000000000, 16000000, 35014654, 600000, 1000000⟩
def left13 : Band := ⟨1000000000000, 6250000000000, 27000000, 61335722, 1000000, 2500000⟩
def right13 : Band := ⟨6250000000000, 10000000000000, 27000000, 61335722, 2500000, 3162278⟩
def row14 : Band := ⟨10000000000000, 100000000000000, 250000000, 656478109, 3162277, 10000000⟩
def row15 : Band := ⟨100000000000000, 1000000000000000, 250000000, 656478109, 10000000, 31622777⟩
def row16 : Band := ⟨1000000000000000, 10000000000000000, 1600000000, 4674162293, 31622776, 100000000⟩
def row17 : Band := ⟨10000000000000000, 100000000000000000, 4500000000, 13886682231, 100000000, 316227767⟩
def row18 : Band := ⟨100000000000000000, 1000000000000000000, 15500000000, 50882877185, 316227766, 1000000000⟩
def row19 : Band := ⟨1000000000000000000, 10000000000000000000, 32200000000, 109451942696, 1000000000, 3162277661⟩

/-- Each test refers to exactly the prefix certified by the corresponding slices. -/
structure Samples (pre : List ZeroBox) (v : Direct300.Rows) : Prop where
  left11 : Final.left11.Tests (table pre v.p11)
  right11 : Final.right11.Tests (table pre v.p11)
  left12 : Final.left12.Tests (table pre v.p12)
  right12 : Final.right12.Tests (table pre v.p12)
  left13 : Final.left13.Tests (table pre v.p13)
  right13 : Final.right13.Tests (table pre v.p13)
  row14 : Final.row14.Tests (table pre v.p15)
  row15 : Final.row15.Tests (table pre v.p15)
  row16 : Final.row16.Tests (table pre v.p16)
  row17 : Final.row17.Tests (table pre v.p17)
  row18 : Final.row18.Tests (table pre v.p18)
  row19 : Final.row19.Tests (table pre v.p19)

variable {pre : List ZeroBox} {v : Direct300.Rows}

theorem high (seed : Initial pre) (z : Results v) (g : Samples pre v) :
    PsiBoundOn 10000000000 (10^19) := by
  have p11 := seed.extend z.p11
  have p12 := seed.extend z.p12
  have p13 := seed.extend z.p13
  have p15 := seed.extend z.p15
  have p16 := seed.extend z.p16
  have p17 := seed.extend z.p17
  have p18 := seed.extend z.p18
  have p19 := seed.extend z.p19
  have h_left11 := Band.sound (w:=left11) (by decide +kernel) p11 g.left11
  have h_right11 := Band.sound (w:=right11) (by decide +kernel) p11 g.right11
  have h_left12 := Band.sound (w:=left12) (by decide +kernel) p12 g.left12
  have h_right12 := Band.sound (w:=right12) (by decide +kernel) p12 g.right12
  have h_left13 := Band.sound (w:=left13) (by decide +kernel) p13 g.left13
  have h_right13 := Band.sound (w:=right13) (by decide +kernel) p13 g.right13
  have h_row14 := Band.sound (w:=row14) (by decide +kernel) p15 g.row14
  have h_row15 := Band.sound (w:=row15) (by decide +kernel) p15 g.row15
  have h_row16 := Band.sound (w:=row16) (by decide +kernel) p16 g.row16
  have h_row17 := Band.sound (w:=row17) (by decide +kernel) p17 g.row17
  have h_row18 := Band.sound (w:=row18) (by decide +kernel) p18 g.row18
  have h_row19 := Band.sound (w:=row19) (by decide +kernel) p19 g.row19
  have h11 := psiBoundOn_append h_left11 h_right11
  have h12 := psiBoundOn_append h_left12 h_right12
  have h13 := psiBoundOn_append h_left13 h_right13
  have h15 := psiBoundOn_append h_row14 h_row15
  have h17 := psiBoundOn_append h_row16 h_row17
  have h19 := psiBoundOn_append h_row18 h_row19
  exact psiBoundOn_append
    (psiBoundOn_append (psiBoundOn_append h11 h12) h13)
    (psiBoundOn_append h15 (psiBoundOn_append h17 h19))

theorem assemble (low : PsiBoundOn 11 10000000000) (seed : Initial pre)
    (z : Results v) (g : Samples pre v) : PsiBoundOn 11 (10^19) :=
  psiBoundOn_append low (high seed z g)

theorem restrict (h : PsiBoundOn 11 (10^19)) : PsiBoundOn (10^7) (10^19) :=
  psiBoundOn_mono (by decide) le_rfl h

#print axioms assemble
end Psi094.Final
