import Direct300.Schedule

namespace Direct300.S8578

def slice : Slice := ⟨29501651479, 29504936681, 99868972337, 99880616285, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205326 := by decide +kernel

def plan : Schedule 29501651479 29504936681 99868972337 99880616285 :=
  .leaf slice bounds.1

end Direct300.S8578
