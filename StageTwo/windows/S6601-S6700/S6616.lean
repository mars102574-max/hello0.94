import Direct300.Schedule

namespace Direct300.S6616

def slice : Slice := ⟨23021474105, 23024796304, 77023543602, 77035187553, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207638 := by decide +kernel

def plan : Schedule 23021474105 23024796304 77023543602 77035187553 :=
  .leaf slice bounds.1

end Direct300.S6616
