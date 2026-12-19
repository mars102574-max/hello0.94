import Direct300.Schedule

namespace Direct300.S2132

def slice : Slice := ⟨7816988612, 7820482455, 24809701077, 24821346086, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 218366 := by decide +kernel

def plan : Schedule 7816988612 7820482455 24809701077 24821346086 :=
  .leaf slice bounds.1

end Direct300.S2132
