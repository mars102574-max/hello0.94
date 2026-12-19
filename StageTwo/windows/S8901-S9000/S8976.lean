import Direct300.Schedule

namespace Direct300.S8976

def slice : Slice := ⟨30807885418, 30811164242, 104503264199, 104514908150, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204927 := by decide +kernel

def plan : Schedule 30807885418 30811164242 104503264199 104514908150 :=
  .leaf slice bounds.1

end Direct300.S8976
