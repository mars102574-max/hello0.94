import Direct300.Schedule

namespace Direct300.S8780

def slice : Slice := ⟨30164931634, 30168213559, 102221050118, 102232694065, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205121 := by decide +kernel

def plan : Schedule 30164931634 30168213559 102221050118 102232694065 :=
  .leaf slice bounds.1

end Direct300.S8780
