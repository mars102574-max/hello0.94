import Direct300.Schedule

namespace Direct300.S0074

def slice : Slice := ⟨319410932, 323465444, 851200807, 862655084, 11454277⟩

theorem bounds : slice.Valid ∧ slice.pages = 253407 := by decide +kernel

def plan : Schedule 319410932 323465444 851200807 862655084 :=
  .leaf slice bounds.1

end Direct300.S0074
