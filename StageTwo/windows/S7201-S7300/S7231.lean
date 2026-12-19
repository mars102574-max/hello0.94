import Direct300.Schedule

namespace Direct300.S7231

def slice : Slice := ⟨25060648050, 25063957495, 84184572487, 84196216434, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206841 := by decide +kernel

def plan : Schedule 25060648050 25063957495 84184572487 84196216434 :=
  .leaf slice bounds.1

end Direct300.S7231
