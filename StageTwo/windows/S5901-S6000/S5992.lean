import Direct300.Schedule

namespace Direct300.S5992

def slice : Slice := ⟨20944024677, 20947361203, 69757719175, 69769363123, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208533 := by decide +kernel

def plan : Schedule 20944024677 20947361203 69757719175 69769363123 :=
  .leaf slice bounds.1

end Direct300.S5992
