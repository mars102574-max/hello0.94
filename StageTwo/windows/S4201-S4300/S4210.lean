import Direct300.Schedule

namespace Direct300.S4210

def slice : Slice := ⟨14954842098, 14958230979, 49008030667, 49019675679, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 211806 := by decide +kernel

def plan : Schedule 14954842098 14958230979 49008030667 49019675679 :=
  .leaf slice bounds.1

end Direct300.S4210
