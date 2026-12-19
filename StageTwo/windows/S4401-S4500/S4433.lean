import Direct300.Schedule

namespace Direct300.S4433

def slice : Slice := ⟨15709679452, 15713060315, 51604802049, 51616446000, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 211304 := by decide +kernel

def plan : Schedule 15709679452 15713060315 51604802049 51616446000 :=
  .leaf slice bounds.1

end Direct300.S4433
