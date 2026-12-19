import Direct300.Schedule

namespace Direct300.S4929

def slice : Slice := ⟨17382617893, 17385983020, 57380200955, 57391844903, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210321 := by decide +kernel

def plan : Schedule 17382617893 17385983020 57380200955 57391844903 :=
  .leaf slice bounds.1

end Direct300.S4929
