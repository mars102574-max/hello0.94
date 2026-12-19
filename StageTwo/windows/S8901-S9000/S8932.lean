import Direct300.Schedule

namespace Direct300.S8932

def slice : Slice := ⟨30663601663, 30666881177, 103990930426, 104002574377, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204970 := by decide +kernel

def plan : Schedule 30663601663 30666881177 103990930426 104002574377 :=
  .leaf slice bounds.1

end Direct300.S8932
