import Direct300.Schedule

namespace Direct300.S1224

def slice : Slice := ⟨4607592639, 4611176924, 14236032517, 14247677525, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 224018 := by decide +kernel

def plan : Schedule 4607592639 4611176924 14236032517 14247677525 :=
  .leaf slice bounds.1

end Direct300.S1224
