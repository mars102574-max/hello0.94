import Direct300.Schedule

namespace Direct300.S7835

def slice : Slice := ⟨27056057230, 27059355246, 91217517929, 91229161877, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206126 := by decide +kernel

def plan : Schedule 27056057230 27059355246 91217517929 91229161877 :=
  .leaf slice bounds.1

end Direct300.S7835
