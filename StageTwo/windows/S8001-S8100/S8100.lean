import Direct300.Schedule

namespace Direct300.S8100

def slice : Slice := ⟨27929405351, 27932698652, 94303164520, 94314808471, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205832 := by decide +kernel

def plan : Schedule 27929405351 27932698652 94303164520 94314808471 :=
  .leaf slice bounds.1

end Direct300.S8100
