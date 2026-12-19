import Direct300.Schedule

namespace Direct300.S7948

def slice : Slice := ⟨27428619026, 27431915011, 92533284210, 92544928161, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206000 := by decide +kernel

def plan : Schedule 27428619026 27431915011 92533284210 92544928161 :=
  .leaf slice bounds.1

end Direct300.S7948
