import Direct300.Schedule

namespace Direct300.S5874

def slice : Slice := ⟨20550143132, 20553482549, 68383733145, 68395377093, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208714 := by decide +kernel

def plan : Schedule 20550143132 20553482549 68383733145 68395377093 :=
  .leaf slice bounds.1

end Direct300.S5874
