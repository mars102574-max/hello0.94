import Direct300.Schedule

namespace Direct300.S4938

def slice : Slice := ⟨17412902963, 17416267821, 57484996500, 57496640447, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 210304 := by decide +kernel

def plan : Schedule 17412902963 17416267821 57484996500 57496640447 :=
  .leaf slice bounds.1

end Direct300.S4938
