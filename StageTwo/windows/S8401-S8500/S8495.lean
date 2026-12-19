import Direct300.Schedule

namespace Direct300.S8495

def slice : Slice := ⟨29228922240, 29232208813, 98902524534, 98914168485, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205411 := by decide +kernel

def plan : Schedule 29228922240 29232208813 98902524534 98914168485 :=
  .leaf slice bounds.1

end Direct300.S8495
