import Direct300.Schedule

namespace Direct300.S7450

def slice : Slice := ⟨25784949762, 25788254947, 86734597408, 86746241355, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206575 := by decide +kernel

def plan : Schedule 25784949762 25788254947 86734597408 86746241355 :=
  .leaf slice bounds.1

end Direct300.S7450
