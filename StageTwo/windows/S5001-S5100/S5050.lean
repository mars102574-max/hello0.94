import Direct300.Schedule

namespace Direct300.S5050

def slice : Slice := ⟨17789582709, 17792944259, 58789118833, 58800762783, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 210097 := by decide +kernel

def plan : Schedule 17789582709 17792944259 58789118833 58800762783 :=
  .leaf slice bounds.1

end Direct300.S5050
