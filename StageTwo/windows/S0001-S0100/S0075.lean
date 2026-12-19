import Direct300.Schedule

namespace Direct300.S0075

def slice : Slice := ⟨323465444, 327517096, 862655084, 874109361, 11454277⟩

theorem bounds : slice.Valid ∧ slice.pages = 253229 := by decide +kernel

def plan : Schedule 323465444 327517096 862655084 874109361 :=
  .leaf slice bounds.1

end Direct300.S0075
