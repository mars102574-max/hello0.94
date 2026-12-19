import Direct300.Schedule

namespace Direct300.S4211

def slice : Slice := ⟨14958230979, 14961619824, 49019675679, 49031320687, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 211803 := by decide +kernel

def plan : Schedule 14958230979 14961619824 49019675679 49031320687 :=
  .leaf slice bounds.1

end Direct300.S4211
