import Direct300.Schedule

namespace Direct300.S8816

def slice : Slice := ⟨30283070882, 30286352233, 102640232293, 102651876246, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 205085 := by decide +kernel

def plan : Schedule 30283070882 30286352233 102640232293 102651876246 :=
  .leaf slice bounds.1

end Direct300.S8816
