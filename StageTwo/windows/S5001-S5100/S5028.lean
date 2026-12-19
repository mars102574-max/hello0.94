import Direct300.Schedule

namespace Direct300.S5028

def slice : Slice := ⟨17715621220, 17718983413, 58532951946, 58544595895, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 210138 := by decide +kernel

def plan : Schedule 17715621220 17718983413 58532951946 58544595895 :=
  .leaf slice bounds.1

end Direct300.S5028
