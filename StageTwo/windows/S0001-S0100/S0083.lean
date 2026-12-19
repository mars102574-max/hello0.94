import Direct300.Schedule

namespace Direct300.S0083

def slice : Slice := ⟨355801908, 359832077, 954289295, 965743571, 11454276⟩

theorem bounds : slice.Valid ∧ slice.pages = 251886 := by decide +kernel

def plan : Schedule 355801908 359832077 954289295 965743571 :=
  .leaf slice bounds.1

end Direct300.S0083
