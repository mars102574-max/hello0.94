import Direct300.Schedule

namespace Direct300.S5763

def slice : Slice := ⟨20179312742, 20182654938, 67091254758, 67102898709, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208888 := by decide +kernel

def plan : Schedule 20179312742 20182654938 67091254758 67102898709 :=
  .leaf slice bounds.1

end Direct300.S5763
