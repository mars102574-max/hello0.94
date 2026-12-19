import Direct300.Schedule

namespace Direct300.S8577

def slice : Slice := ⟨29498366261, 29501651479, 99857328389, 99868972337, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205327 := by decide +kernel

def plan : Schedule 29498366261 29501651479 99857328389 99868972337 :=
  .leaf slice bounds.1

end Direct300.S8577
