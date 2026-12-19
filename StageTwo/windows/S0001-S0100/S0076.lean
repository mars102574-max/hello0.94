import Direct300.Schedule

namespace Direct300.S0076

def slice : Slice := ⟨327517096, 331565929, 874109361, 885563637, 11454276⟩

theorem bounds : slice.Valid ∧ slice.pages = 253053 := by decide +kernel

def plan : Schedule 327517096 331565929 874109361 885563637 :=
  .leaf slice bounds.1

end Direct300.S0076
