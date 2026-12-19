import Direct300.Schedule

namespace Direct300.S7201

def slice : Slice := ⟨24961355485, 24964665525, 83835254005, 83846897956, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206878 := by decide +kernel

def plan : Schedule 24961355485 24964665525 83835254005 83846897956 :=
  .leaf slice bounds.1

end Direct300.S7201
