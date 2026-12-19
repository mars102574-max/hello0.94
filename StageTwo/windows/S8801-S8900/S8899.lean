import Direct300.Schedule

namespace Direct300.S8899

def slice : Slice := ⟨30555368880, 30558648913, 103606680097, 103618324044, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205003 := by decide +kernel

def plan : Schedule 30555368880 30558648913 103606680097 103618324044 :=
  .leaf slice bounds.1

end Direct300.S8899
