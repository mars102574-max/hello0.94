import Direct300.Schedule

namespace Direct300.S8194

def slice : Slice := ⟨28238899514, 28242191181, 95397695766, 95409339713, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205730 := by decide +kernel

def plan : Schedule 28238899514 28242191181 95397695766 95409339713 :=
  .leaf slice bounds.1

end Direct300.S8194
