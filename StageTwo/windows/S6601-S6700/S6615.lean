import Direct300.Schedule

namespace Direct300.S6615

def slice : Slice := ⟨23018151884, 23021474105, 77011899651, 77023543602, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207639 := by decide +kernel

def plan : Schedule 23018151884 23021474105 77011899651 77023543602 :=
  .leaf slice bounds.1

end Direct300.S6615
