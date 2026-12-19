import Direct300.Schedule

namespace Direct300.S5051

def slice : Slice := ⟨17792944259, 17796305779, 58800762783, 58812406730, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210095 := by decide +kernel

def plan : Schedule 17792944259 17796305779 58800762783 58812406730 :=
  .leaf slice bounds.1

end Direct300.S5051
